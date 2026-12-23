(* The values of the generic composites (notes/drafts/surface-normal-form-converse.md §4, Lemma 3).

   In an environment that fits two glued disks, the entries are the faces of two cells x
   and y that meet ([glued_fits]). The type of the generic composite has the boundary of
   x ∗_k y as value, its two ends differ generically, and so the generic composite has the
   value x ∗_k y ([generic_value], [composite_value]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Contract Core.Words Core.SortedWords.
From CaTTExp Require Surface.Words.
From CaTTExp Require Import Surface.Values Core.SurfaceValue Core.SurfaceSound.
Import ListNotations.
Local Abbreviation sphere := (@sphere atom).
Local Abbreviation cell := (@Values.cell atom).
Local Abbreviation cdim := (@Values.cdim atom).
Local Abbreviation face := (@Values.face atom).
Local Abbreviation join := (@Values.join atom).
Local Abbreviation right := W.right_variable.
Local Abbreviation id := (fun i : nat => i).
Local Abbreviation bit := (fun l : bool => if l then 1 else 0).
Local Abbreviation goods := (Forall good).

(* ** Faces *)
Lemma fst_face l i c : fst (face l i c) = firstn i (fst c). Proof. reflexivity. Qed.
Lemma firstn_cdim (c : cell) : firstn (cdim c) (fst c) = fst c. Proof. apply firstn_all. Qed.
Lemma face_top l i (c : cell) : cdim c <= i -> face l i c = c.
Proof. intros le. unfold face, Values.face. rewrite at_top, firstn_all2 by exact le. now destruct c. Qed.
Lemma face_face l l' i n (c : cell) : i < n -> n <= cdim c -> face l i (face l' n c) = face l i c.
Proof.
  intros lt le. unfold Values.face at 1 3. f_equal.
  - cbn [Values.face fst]. rewrite firstn_firstn. now replace (Nat.min i n) with i by lia.
  - rewrite at_face by exact le. now rewrite (proj2 (Nat.ltb_lt _ _) lt).
Qed.
Lemma firstn_at (c : cell) n : n < cdim c -> firstn (S n) (fst c) = firstn n (fst c) ++ [(at_ c false n, at_ c true n)].
Proof.
  unfold at_, Values.cdim. generalize (snd c) as v. generalize (fst c) as l. induction n as [|n IH]; intros [|x l] v lt; cbn in lt; try lia.
  - cbn. now destruct x.
  - cbn [firstn nth_error app]. f_equal. apply (IH l v). lia.
Qed.
Lemma meet_faces k (c d : cell) : k <= cdim c -> k <= cdim d -> meet k c d <-> face true k c = face false k d.
Proof.
  intros lc ld. split.
  - intros [low top]. apply cell_ext; [now rewrite !face_dim|]. rewrite face_dim by exact lc. intros l j le. rewrite !at_face by assumption. destruct (Nat.ltb_spec j k); auto.
  - intros e. split; [|now injection e].
    intros l j lt. pose proof (f_equal (fun c => at_ c l j) e) as h. cbn beta in h. rewrite !at_face in h by assumption. now rewrite (proj2 (Nat.ltb_lt _ _) lt) in h.
Qed.

(* ** The entries that are the faces of a cell *)
Definition named (r : env) (name : nat -> nat) (c : cell) : Prop :=
  (forall l i, i < cdim c -> entry r (name (2 * i + bit l)) = Some (face l i c)) /\ entry r (name (2 * cdim c)) = Some c.
Lemma entry_old r i (c d : cell) : entry r i = Some c -> entry (d :: r) i = Some c.
Proof. intros e. pose proof (entry_below r i c e). cbn. now rewrite (proj2 (Nat.eqb_neq _ _)) by lia. Qed.
Lemma named_old r name c d : named r name c -> named (d :: r) name c.
Proof. intros [a b]. split; [intros l i lt|]; apply entry_old; auto. Qed.
Lemma named_face r name c l n : n <= cdim c -> named r name c -> (n < cdim c -> name (2 * n) = name (2 * n + bit l)) -> named r name (face l n c).
Proof.
  intros le [a b] e. split; rewrite face_dim by exact le.
  - intros l' i lt. rewrite face_face by lia. apply a. lia.
  - destruct (Nat.eq_dec n (cdim c)) as [->|ne]; [now rewrite face_top|]. rewrite e by lia. apply a. lia.
Qed.

Section Generic.
Context {K : Type} (rule_name : K -> option bool) (m : nat).
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation tm_value := (tm_value rule_name). Local Abbreviation sub_value := (sub_value rule_name).
Local Abbreviation bind := (bind rule_name). Local Abbreviation generic_env := (generic_env rule_name). Local Abbreviation fits := (fits rule_name).
Local Abbreviation ty_home := (ty_home rule_name). Local Abbreviation tm_home := (tm_home rule_name). Local Abbreviation sub_home := (sub_home rule_name).
Local Abbreviation args_home := (args_home rule_name). Local Abbreviation ctx_home := (ctx_home rule_name).
Local Abbreviation globe := (globe (K := K) m). Local Abbreviation disk := (disk (K := K) m). Local Abbreviation glued_from := (glued_from (K := K) m). Local Abbreviation glued := (glued (K := K) m).

Lemma value_cell_ty j (A : Ty K) t u r : ty_value (cell_ty m j A t u) r = ty_value A r ++ [(tm_value t r (ty_value A r), tm_value u r (ty_value A r))].
Proof. unfold cell_ty. now destruct (m <=? j). Qed.
Lemma home_cell_ty j (A : Ty K) t u r : ty_home (cell_ty m j A t u) r <-> ty_home A r /\ (tm_home t r (ty_value A r) /\ tm_home u r (ty_value A r)).
Proof. unfold cell_ty. now destruct (m <=? j). Qed.
Lemma var_value i r (c : cell) p : entry r i = Some c -> fst c = p -> tm_value (var i) r p = snd c /\ tm_home (var i) r p.
Proof. intros e <-. cbn. rewrite e. split; [apply fit_same|]. now exists c. Qed.
Lemma globe_value name r c n : named r name c -> n <= cdim c -> ty_value (globe name n) r = firstn n (fst c) /\ ty_home (globe name n) r.
Proof.
  intros [a b]. induction n as [|n IH]; intros le; [now split|]. destruct IH as [v h]; [lia|]. cbn [SortedWords.globe].
  rewrite value_cell_ty, home_cell_ty, v, firstn_at by lia. pose proof (a false n ltac:(lia)) as x. pose proof (a true n ltac:(lia)) as y. rewrite Nat.add_0_r in x.
  destruct (var_value _ _ _ (firstn n (fst c)) x eq_refl) as [-> hx]. destruct (var_value _ _ _ (firstn n (fst c)) y eq_refl) as [-> hy]. now repeat split.
Qed.
(* One more dimension *)
Lemma named_up name r (c b d : cell) : named r name c -> name (2 * cdim c + 1) = length r -> name (2 * S (cdim c)) = S (length r) ->
  fst b = ty_value (globe name (cdim c)) r -> fst d = ty_value (globe name (S (cdim c))) (b :: r) -> cdim d = S (cdim c) /\ named (d :: b :: r) name d /\ face false (cdim c) d = c.
Proof.
  intros nc e1 e2 fb fd. destruct (globe_value name r c (cdim c) nc (le_n _)) as [v _]. rewrite v in fb. rewrite firstn_cdim in fb.
  pose proof (named_old _ _ _ b nc) as nc'. destruct (globe_value name (b :: r) c (cdim c) nc' (le_n _)) as [v' _]. rewrite firstn_cdim in v'.
  cbn [SortedWords.globe] in fd. rewrite value_cell_ty, v' in fd.
  assert (eb : entry (b :: r) (name (2 * cdim c + 1)) = Some b) by (rewrite e1; cbn; now rewrite Nat.eqb_refl).
  destruct (var_value _ _ _ (fst c) (proj2 nc') eq_refl) as [ec _]. destruct (var_value _ _ _ (fst c) eb fb) as [eb' _]. rewrite ec, eb' in fd.
  assert (dd : cdim d = S (cdim c)) by (unfold Values.cdim; rewrite fd, length_app; cbn; lia).
  assert (low : forall l j, j < cdim c -> at_ d l j = at_ c l j).
  { intros l j lt. unfold at_. rewrite fd, nth_error_app1 by exact lt. destruct (nth_error (fst c) j) eqn:h; [reflexivity|]. apply nth_error_None in h. unfold Values.cdim in lt. lia. }
  assert (here : forall l, at_ d l (cdim c) = if l then snd b else snd c).
  { intros l. unfold at_. rewrite fd, nth_error_app2, Nat.sub_diag by (unfold Values.cdim; lia). now destruct l. }
  assert (fc : face false (cdim c) d = c).
  { unfold Values.face. rewrite here, fd, firstn_app. unfold Values.cdim. rewrite Nat.sub_diag, firstn_all, app_nil_r. now destruct c. }
  assert (ft : face true (cdim c) d = b).
  { unfold Values.face. rewrite here, fd, firstn_app. unfold Values.cdim. rewrite Nat.sub_diag, firstn_all, app_nil_r, <- fb. now destruct b. }
  split; [exact dd|]. split; [|exact fc]. split; rewrite dd.
  - intros l i lt. apply entry_old. destruct (Nat.eq_dec i (cdim c)) as [->|ne].
    + destruct l; [now rewrite ft|]. rewrite fc, Nat.add_0_r. apply nc'.
    + rewrite <- (face_face l false i (cdim c) d), fc by lia. apply nc'. lia.
  - rewrite e2. change (S (length r)) with (length (b :: r)). cbn [entry]. now rewrite Nat.eqb_refl.
Qed.
Lemma len_disk n : len (disk n) = 2 * n + 1. Proof. induction n as [|n IH]; cbn [SortedWords.disk len]; [reflexivity|rewrite IH; lia]. Qed.
Lemma len_glued_from k p n : len (glued_from k p n) = 2 * p + 1 + 2 * n. Proof. induction n as [|n IH]; cbn [SortedWords.glued_from len]; [rewrite len_disk; lia|rewrite IH; lia]. Qed.
Lemma disk_fits n r : fits (disk n) r -> exists c, hd_error r = Some c /\ cdim c = n /\ named r id c.
Proof.
  revert r. induction n as [|n IH]; intros r f.
  - destruct r as [|c [|? ?]]; cbn in f; try easy. exists c. destruct f as (_ & e & _). split; [reflexivity|]. assert (cdim c = 0) as d by (unfold Values.cdim; now rewrite e).
    split; [exact d|]. split; rewrite d; [lia|reflexivity].
  - destruct r as [|d [|b r]]; cbn in f; try easy. destruct f as ((f & eb & _) & ed & _). destruct (IH r f) as (c & _ & dc & nc). exists d. split; [reflexivity|].
    pose proof (fits_len rule_name _ _ f) as size. rewrite len_disk in size. subst n. destruct (named_up id r c b d nc) as (a & h & _); auto; cbn; lia.
Qed.
Lemma right_low k p i : i < 2 * k -> right k p i = i. Proof. intros lt. unfold W.right_variable. now rewrite (proj2 (Nat.ltb_lt _ _) lt). Qed.
Lemma right_mid k p : right k p (2 * k) = 2 * k + 1. Proof. unfold W.right_variable. now rewrite Nat.ltb_irrefl, Nat.eqb_refl. Qed.
Lemma right_high k p i : 2 * k < i -> right k p i = 2 * p + (i - 2 * k).
Proof. intros lt. unfold W.right_variable. now rewrite (proj2 (Nat.ltb_ge _ _)), (proj2 (Nat.eqb_neq _ _)) by lia. Qed.
Lemma named_right k p r x : cdim x = p -> k < p -> named r id x -> named r (right k p) (face true k x).
Proof.
  intros d lt [a b]. split; rewrite face_dim by lia.
  - intros l i small. rewrite right_low by (destruct l; lia). rewrite face_face by lia. apply a. lia.
  - rewrite right_mid. apply (a true). lia.
Qed.
Lemma glued_from_fits k p n r : k < p -> fits (glued_from k p n) r -> exists x y, cdim x = p /\ cdim y = k + n /\ named r id x /\ named r (right k p) y /\ face true k x = face false k y /\ (0 < n -> hd_error r = Some y).
Proof.
  intros lt. revert r. induction n as [|n IH]; intros r f.
  - destruct (disk_fits p r f) as (x & _ & d & nx). exists x, (face true k x). rewrite face_dim, Nat.add_0_r by lia. repeat split; try assumption; try (now apply nx).
    + now apply (proj1 (named_right k p r x d lt nx)).
    + apply (proj2 (named_right k p r x d lt nx)).
    + symmetry. apply face_top. rewrite face_dim; lia.
    + lia.
  - destruct r as [|d [|b r]]; cbn in f; try easy. destruct f as ((f & eb & _) & ed & _). destruct (IH r f) as (x & c & dx & dc & nx & nc & e & _). exists x, d.
    pose proof (fits_len rule_name _ _ f) as size. rewrite len_glued_from in size. rewrite <- dc in eb, ed.
    destruct (named_up (right k p) r c b d nc) as (a & h & fc); auto; try (rewrite right_high; lia).
    split; [exact dx|]. split; [lia|]. split; [now apply named_old, named_old|]. split; [exact h|]. split; [|reflexivity]. rewrite e. destruct (Nat.eq_dec n 0) as [->|ne].
    + rewrite Nat.add_0_r in dc. rewrite dc in fc. rewrite <- fc at 1. apply face_top. rewrite face_dim; lia.
    + rewrite <- fc. apply face_face; lia.
Qed.
(* The converse: every cell is the last entry of an environment for the disk, and every two cells that meet are the tops of one for the glued disks *)
Lemma named_down name r (d : cell) n : cdim d = S n -> good d -> named r name (face false n d) -> name (2 * n + 1) = length r ->
  let b := face true n d in (fst b = ty_value (globe name n) r /\ good b) /\ (fst d = ty_value (globe name (S n)) (b :: r) /\ good d).
Proof.
  intros dd g nc e1 b. pose proof (face_dim false n d ltac:(lia)) as dc. destruct (globe_value name r _ n nc ltac:(lia)) as [v _].
  assert (low : firstn n (fst (face false n d)) = firstn n (fst d)) by (rewrite fst_face, firstn_firstn; now rewrite Nat.min_id).
  split; [split; [rewrite v, low; reflexivity|apply face_good; [lia|exact g]]|]. split; [|exact g].
  pose proof (named_old _ _ _ b nc) as nc'. destruct (globe_value name (b :: r) _ n nc' ltac:(lia)) as [v' _]. rewrite low in v'. cbn [SortedWords.globe]. rewrite value_cell_ty, v'.
  assert (eb : entry (b :: r) (name (2 * n + 1)) = Some b) by (rewrite e1; cbn; now rewrite Nat.eqb_refl).
  pose proof (proj2 nc') as ec. rewrite dc in ec. destruct (var_value _ _ _ (firstn n (fst d)) ec eq_refl) as [-> _]. destruct (var_value _ _ _ (firstn n (fst d)) eb eq_refl) as [-> _].
  rewrite <- (firstn_all (fst d)) at 1. unfold Values.cdim in dd. rewrite dd. apply firstn_at. unfold Values.cdim. lia.
Qed.
Lemma named_top name r (d : cell) n : cdim d = S n -> named r name (face false n d) -> name (2 * n + 1) = length r -> name (2 * S n) = S (length r) -> named (d :: face true n d :: r) name d.
Proof.
  intros dd nc e1 e2. pose proof (face_dim false n d ltac:(lia)) as dc. split; rewrite dd.
  - intros l i lt. apply entry_old. destruct (Nat.eq_dec i n) as [->|ne].
    + destruct l; [rewrite e1; cbn; now rewrite Nat.eqb_refl|]. apply entry_old. pose proof (proj2 nc) as h. rewrite dc in h. now rewrite Nat.add_0_r.
    + apply entry_old. rewrite <- (face_face l false i n d) by lia. apply nc. lia.
  - rewrite e2. change (S (length r)) with (length (face true n d :: r)). cbn [entry]. now rewrite Nat.eqb_refl.
Qed.
Lemma disk_exists n c : cdim c = n -> good c -> exists r, fits (disk n) r /\ named r id c.
Proof.
  revert c. induction n as [|n IH]; intros c d g.
  - exists [c]. split; [cbn; repeat split; try apply g; unfold Values.cdim in d; now apply length_zero_iff_nil|]. split; rewrite d; [lia|reflexivity].
  - destruct (IH (face false n c)) as (r & f & nc); [apply face_dim; lia|apply face_good; [lia|exact g]|]. pose proof (fits_len rule_name _ _ f) as size. rewrite len_disk in size.
    exists (c :: face true n c :: r). split; [|apply named_top; auto; cbn; lia]. destruct (named_down id r c n d g nc ltac:(cbn; lia)) as [a b]. cbn. repeat split; try exact f; apply a || apply b.
Qed.
Lemma glued_from_exists k p n x y : k < p -> cdim x = p -> cdim y = k + n -> good x -> good y -> face true k x = face false k y ->
  exists r, fits (glued_from k p n) r /\ named r id x /\ named r (right k p) y.
Proof.
  intros lt dx. revert y. induction n as [|n IH]; intros y dy gx gy e.
  - destruct (disk_exists p x dx gx) as (r & f & nx). exists r. split; [exact f|]. split; [exact nx|]. rewrite (face_top false k y) in e by lia. rewrite <- e. now apply named_right.
  - destruct (IH (face false (k + n) y)) as (r & f & nx & ny); auto; [apply face_dim; lia|apply face_good; [lia|exact gy]|..].
    { rewrite e. destruct (Nat.eq_dec n 0) as [->|ne]; [|symmetry; apply face_face; lia]. rewrite Nat.add_0_r. symmetry. apply face_top. rewrite face_dim; lia. }
    pose proof (fits_len rule_name _ _ f) as size. rewrite len_glued_from in size. assert (dy' : cdim y = S (k + n)) by lia.
    exists (y :: face true (k + n) y :: r). split; [|split; [now apply named_old, named_old|apply named_top; auto; rewrite right_high; lia]].
    destruct (named_down (right k p) r y (k + n) dy' gy ny ltac:(rewrite right_high; lia)) as [a b]. cbn. repeat split; try exact f; apply a || apply b.
Qed.
(* The two cells of an environment that fits two glued disks *)
Definition tops k p q (r : env) (x y : cell) : Prop := cdim x = p /\ cdim y = q /\ named r id x /\ named r (right k p) y /\ meet k x y /\ hd_error r = Some y /\ good x /\ good y.
Lemma glued_fits k p q r : k < p -> k < q -> fits (glued k p q) r -> exists x y, tops k p q r x y.
Proof.
  intros lt lt' f. destruct (glued_from_fits k p (q - k) r lt f) as (x & y & dx & dy & nx & ny & e & h). exists x, y.
  pose proof (fits_good rule_name _ _ f) as g. rewrite Forall_forall in g. repeat split; try assumption; try lia; try apply nx; try apply ny; try (now apply h; lia).
  - now apply (proj2 (meet_faces k x y ltac:(lia) ltac:(lia))).
  - now apply (proj2 (meet_faces k x y ltac:(lia) ltac:(lia))).
  - apply (g x), (entry_in r _ x (proj2 nx)).
  - apply (g x), (entry_in r _ x (proj2 nx)).
  - apply (g y), (entry_in r _ y (proj2 ny)).
  - apply (g y), (entry_in r _ y (proj2 ny)).
Qed.
Lemma glued_exists k x y : k < cdim x -> k < cdim y -> good x -> good y -> meet k x y -> exists r, fits (glued k (cdim x) (cdim y)) r /\ tops k (cdim x) (cdim y) r x y.
Proof.
  intros lt lt' gx gy me. destruct (glued_from_exists k (cdim x) (cdim y - k) x y) as (r & f & nx & ny); auto; [lia|apply meet_faces; auto; lia|]. exists r. split; [exact f|].
  destruct (glued_from_fits k _ _ r lt f) as (x' & y' & _ & dy & _ & ny' & _ & h). repeat split; try assumption; try apply nx; try apply ny; try apply me; try apply gx; try apply gy.
  rewrite h by lia. pose proof (proj2 ny) as a. pose proof (proj2 ny') as b. rewrite dy in b. replace (k + (cdim y - k)) with (cdim y) in b by lia. congruence.
Qed.
End Generic.

(* ** The composite of values, one dimension up *)
Lemma build_up N (f g : bool -> nat -> @NF.value atom) : (forall l j, j < N -> f l j = g l j) -> fst (build (S N) f) = fst (build N g) ++ [(f false N, f true N)].
Proof.
  intros e. unfold build. cbn [fst]. rewrite seq_S, map_app. cbn [map Nat.add]. f_equal. apply map_ext_in. intros j h. apply in_seq in h. now rewrite !e by lia.
Qed.
Lemma build_low n f (c : cell) : n <= cdim c -> (forall l j, j < n -> f l j = at_ c l j) -> fst (build n f) = firstn n (fst c).
Proof.
  intros le low. induction n as [|n IH]; [reflexivity|]. rewrite (build_up n f f) by auto. rewrite IH, firstn_at by (auto; lia). now rewrite !low by lia.
Qed.
Lemma join_up_right k (x y : cell) N : k < cdim x -> cdim x <= N -> k < N -> cdim y = S N -> cdim x = S k -> forall l,
  fst (join k x y) = fst (join k x (face l N y)) ++ [(snd (join k x (face false N y)), snd (join k x (face true N y)))].
Proof.
  intros lx small lt dy dx l. assert (df : forall l, cdim (face l N y) = N) by (intros; apply face_dim; lia).
  assert (on : forall l, composable k x (face l N y)) by (intros l'; unfold composable; rewrite df; lia).
  rewrite !join_top by apply on. unfold Values.join. rewrite dy, df. replace (Nat.max (cdim x) (S N)) with (S N) by lia. replace (Nat.max (cdim x) N) with N by lia.
  rewrite (build_up N _ (fun l0 j => if j <? k then at_ x l0 j else if j =? k then if l0 then at_ (face l N y) true k else at_ x false k else NF.cmp (at_ x l0 j) (at_ (face l N y) l0 j))).
  - f_equal. rewrite !(proj2 (Nat.ltb_ge N k)), !(proj2 (Nat.eqb_neq N k)) by lia. now rewrite !(at_top x) by lia.
  - intros l' j h. rewrite !at_face by lia. now rewrite (proj2 (Nat.ltb_lt j N) h), (proj2 (Nat.ltb_lt k N) lt).
Qed.
Lemma join_up_left k (x y : cell) N : cdim y <= N -> k < N -> cdim x = S N -> cdim y = S k -> forall l,
  fst (join k x y) = fst (join k (face l N x) y) ++ [(snd (join k (face false N x) y), snd (join k (face true N x) y))].
Proof.
  intros small lt dx dy l. assert (df : forall l, cdim (face l N x) = N) by (intros; apply face_dim; lia).
  assert (on : forall l, composable k (face l N x) y) by (intros l'; unfold composable; rewrite df; lia).
  rewrite !join_top by apply on. unfold Values.join. rewrite dx, df. replace (Nat.max (S N) (cdim y)) with (S N) by lia. replace (Nat.max N (cdim y)) with N by lia.
  rewrite (build_up N _ (fun l0 j => if j <? k then at_ (face l N x) l0 j else if j =? k then if l0 then at_ y true k else at_ (face l N x) false k else NF.cmp (at_ (face l N x) l0 j) (at_ y l0 j))).
  - f_equal. rewrite !(proj2 (Nat.ltb_ge N k)), !(proj2 (Nat.eqb_neq N k)) by lia. now rewrite !(at_top y) by lia.
  - intros l' j h. rewrite !at_face by lia. now rewrite (proj2 (Nat.ltb_lt j N) h), (proj2 (Nat.ltb_lt k N) lt).
Qed.
(* Composites of atoms are different when an atom is *)
Lemma leaf_inj a b : leaf a = leaf b -> a = b.
Proof. unfold leaf, NF.leaf. destruct (adim a), (adim b); congruence. Qed.
Lemma cmp_leaf_right a b c : 1 <= adim a -> 1 <= adim b -> adim b = adim c -> NF.cmp (leaf a) (leaf b) = NF.cmp (leaf a) (leaf c) -> b = c.
Proof.
  unfold leaf, NF.leaf. intros da db e. rewrite <- e. destruct (adim a) as [|p]; [lia|]. destruct (adim b) as [|q]; [lia|]. cbn. unfold NF.join, NF.join_left, NF.join_right.
  destruct (S p =? S q); [cbn; congruence|]. destruct (S p <? S q); [destruct (S p =? 1)|destruct (S q =? 1)]; cbn; congruence.
Qed.
Lemma cmp_leaf_left a b c : 1 <= adim a -> 1 <= adim b -> adim b = adim c -> NF.cmp (leaf b) (leaf a) = NF.cmp (leaf c) (leaf a) -> b = c.
Proof.
  unfold leaf, NF.leaf. intros da db e. rewrite <- e. destruct (adim a) as [|p]; [lia|]. destruct (adim b) as [|q]; [lia|]. cbn. unfold NF.join, NF.join_left, NF.join_right.
  destruct (S q =? S p); [cbn; congruence|]. destruct (S q <? S p); [destruct (S q =? 1)|destruct (S p =? 1)]; cbn; congruence.
Qed.

(* ** The shape of the glued disks *)
Lemma last_any (l : list nat) c a b : last (c :: l) a = last (c :: l) b.
Proof. revert c. induction l as [|d l IH]; intros c; [reflexivity|]. exact (IH d). Qed.
Fixpoint steps a (l : list nat) : Prop := match l with [] => True | b :: l => a <= b /\ steps b l end.
Lemma descent_steps l i a rest : steps a l -> descent i a (l ++ rest) = descent (i + length l) (last l a) rest.
Proof.
  revert i a. induction l as [|b l IH]; intros i a; cbn [steps app descent length]; [now rewrite Nat.add_0_r|]. intros [le s]. rewrite (proj2 (Nat.ltb_ge _ _)) by lia. rewrite IH by exact s.
  f_equal; [lia|]. destruct l as [|n l]; [reflexivity|]. exact (last_any l n b a).
Qed.

Lemma descents_steps l i a rest : steps a l -> descents i a (l ++ rest) = descents (i + length l) (last l a) rest.
Proof.
  revert i a. induction l as [|b l IH]; intros i a; cbn [steps app descents length]; [now rewrite Nat.add_0_r|]. intros [le s]. rewrite (proj2 (Nat.ltb_ge _ _)) by lia. rewrite IH by exact s.
  f_equal; [lia|]. destruct l as [|n l]; [reflexivity|]. exact (last_any l n b a).
Qed.

Section Shapes.
Context {K : Type} (m : nat).
Lemma dim_globe name n : dim (globe (K := K) m name n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [globe]. unfold cell_ty. destruct (m <=? S n); cbn; now rewrite IH. Qed.
Lemma last_snoc (l : list nat) a d : last (l ++ [a]) d = a. Proof. apply last_last. Qed.
Lemma steps_snoc a l b : steps a l -> last l a <= b -> steps a (l ++ [b]).
Proof.
  revert a. induction l as [|c l IH]; intros a; cbn [steps app]; [now split|]. intros [le s] h. split; [exact le|]. apply IH; [exact s|].
  destruct l; [exact h|]. now rewrite (last_any l n c a).
Qed.
Lemma dims_disk n : exists l, dims (disk (K := K) m n) = 0 :: l /\ steps 0 l /\ last l 0 = n /\ length l = 2 * n.
Proof.
  induction n as [|n (l & e & s & t & size)]; [now exists []|]. exists (l ++ [n; S n]). cbn [disk dims]. rewrite e, !dim_globe. repeat split.
  - cbn [app]. now rewrite <- !app_assoc.
  - change (l ++ [n; S n]) with (l ++ [n] ++ [S n]). rewrite app_assoc. apply steps_snoc; [apply steps_snoc; [exact s|lia]|]. rewrite last_snoc. lia.
  - change (l ++ [n; S n]) with (l ++ [n] ++ [S n]). rewrite app_assoc. apply last_snoc.
  - rewrite length_app. cbn. lia.
Qed.
Lemma dims_glued k p n : exists l, dims (glued_from (K := K) m k p (S n)) = dims (disk (K := K) m p) ++ k :: l /\ steps k l /\ last l k = k + S n /\ length l = 2 * n + 1.
Proof.
  induction n as [|n (l & e & s & t & size)].
  - exists [S k]. cbn [glued_from dims]. rewrite !dim_globe, Nat.add_0_r, <- app_assoc. cbn. repeat split; lia.
  - exists (l ++ [k + S n; S (k + S n)]). change (glued_from (K := K) m k p (S (S n))) with (extend (extend (glued_from (K := K) m k p (S n)) (globe m (right k p) (k + S n))) (globe m (right k p) (S (k + S n)))).
    cbn [dims]. rewrite e, !dim_globe, <- !app_assoc. split; [reflexivity|]. change (l ++ [k + S n; S (k + S n)]) with (l ++ [k + S n] ++ [S (k + S n)]). rewrite app_assoc. repeat split.
    + apply steps_snoc; [apply steps_snoc; [exact s|lia]|]. rewrite last_snoc. lia.
    + rewrite last_snoc. lia.
    + rewrite !length_app. cbn. lia.
Qed.
Lemma shape_disk n : shape (dims (disk (K := K) m n)) = None.
Proof. destruct (dims_disk n) as (l & e & s & _). rewrite e. cbn [shape]. rewrite <- (app_nil_r l), descent_steps by exact s. reflexivity. Qed.
Lemma shape_glued k p q : k < p -> k < q -> shape (dims (glued (K := K) m k p q)) = Some (2 * p, k).
Proof.
  intros lt lt'. unfold glued. destruct (q - k) as [|n] eqn:d; [lia|]. destruct (dims_glued k p n) as (l' & e & _). rewrite e. destruct (dims_disk p) as (l & e' & s & t & size). rewrite e'. cbn [app shape].
  rewrite descent_steps, t, size by exact s. cbn [descent]. now rewrite (proj2 (Nat.ltb_lt _ _) lt).
Qed.
Lemma tree_disk n : tree_of (dims (disk (K := K) m n)) = Leaf (2 * n).
Proof.
  destruct (dims_disk n) as (l & e & s & _ & size). rewrite e. cbn [tree_of]. rewrite <- (app_nil_r l), descents_steps by exact s. cbn. now rewrite app_nil_r, size.
Qed.
Lemma tree_glued k p q : k < p -> k < q -> tree_of (dims (glued (K := K) m k p q)) = Join k (Leaf (2 * p)) (Leaf (2 * p + (2 * q - 2 * k))).
Proof.
  intros lt lt'. unfold glued. destruct (q - k) as [|n] eqn:d; [lia|]. destruct (dims_glued k p n) as (l' & e & s' & _ & size'). rewrite e. destruct (dims_disk p) as (l & e' & s & t & size). rewrite e'. cbn [app tree_of].
  rewrite descents_steps, t, size by exact s. cbn [descents]. rewrite (proj2 (Nat.ltb_lt _ _) lt). rewrite <- (app_nil_r l'), descents_steps by exact s'. rewrite app_nil_r. cbn. f_equal. f_equal. rewrite length_app. cbn. lia.
Qed.
Lemma composite_tops k p q r x y : k < p -> k < q -> p = S k \/ q = S k -> tops k p q r x y -> composite (dims (glued (K := K) m k p q)) r = Some (join k x y).
Proof.
  intros lt lt' thin (dx & dy & nx & ny & me & h & gx & gy). unfold composite. rewrite tree_glued by assumption. cbn [eval].
  pose proof (proj2 nx) as e. rewrite dx in e. rewrite e. pose proof (proj2 ny) as e'. rewrite dy, right_high in e' by lia. rewrite e'.
  rewrite (proj2 (composableb_iff k x y)), (proj2 (meetb_iff k x y) me); [reflexivity|]. unfold composable. rewrite dx, dy. auto.
Qed.
End Shapes.

(* ** Arguments that are variables *)
Section Arguments.
Context {K : Type} (rule_name : K -> option bool).
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation tm_value := (tm_value rule_name). Local Abbreviation sub_value := (sub_value rule_name).
Local Abbreviation bind := (bind rule_name). Local Abbreviation generic_env := (generic_env rule_name). Local Abbreviation fits := (fits rule_name).
Local Abbreviation sub_home := (sub_home rule_name). Local Abbreviation args_home := (args_home rule_name).
Lemma vars_snoc l a : vars (K := K) (l ++ [a]) = sub_extend (vars l) (var a).
Proof. unfold vars, arguments. now rewrite map_app, fold_left_app. Qed.
Lemma bind_vars D l e r : fits D e -> length l = len D -> (forall i, i < len D -> entry r (nth i l 0) = entry e i) ->
  bind D (sub_value (vars l) r) = e /\ args_home D (sub_value (vars l) r) (sub_home (vars l) r).
Proof.
  revert l e. induction D as [|D IH A]; intros l e f size same.
  - destruct l; [|discriminate]. destruct e; [|easy]. now split.
  - destruct e as [|c e]; [easy|]. destruct f as (f & ec & gc). destruct l as [|a l _] using rev_ind; [discriminate|]. rewrite length_app in size. cbn in size. assert (size' : length l = len D) by lia.
    pose proof (fits_len rule_name _ _ f) as se. destruct (IH l e f size') as [b h].
    { intros i lt. specialize (same i ltac:(cbn; lia)). rewrite app_nth1 in same by lia. rewrite same. cbn. now rewrite (proj2 (Nat.eqb_neq _ _)) by lia. }
    assert (here : entry r a = Some c).
    { specialize (same (len D) ltac:(cbn; lia)). rewrite app_nth2, size', Nat.sub_diag in same by lia. cbn in same. rewrite se, Nat.eqb_refl in same. exact same. }
    rewrite vars_snoc, bind_cons, args_cons, b. cbv zeta. destruct (var_value rule_name a r c (ty_value A e) here ec) as [-> hv]. split; [|now split]. rewrite <- ec. now destruct c.
Qed.
Lemma generic_entry D i c : entry (generic_env D) i = Some c -> snd c = leaf (generic i (cdim c)).
Proof.
  induction D as [|D IH A]; [discriminate|]. cbn. pose proof (fits_len rule_name _ _ (generic_fits rule_name D)) as size. destruct (Nat.eqb_spec i (length (generic_env D))) as [->|ne]; [|exact IH]. now intros [= <-].
Qed.
(* The names of a cell, or of a face of dimension one lower, read along another naming *)
Lemma same_names (name name' : nat -> nat) r e (c c' : cell) l top : named r name c -> named e name' c' ->
  (c' = c /\ top = 2 * cdim c) \/ (cdim c = S (cdim c') /\ c' = face l (cdim c') c /\ top = 2 * cdim c' + bit l) ->
  forall i, i <= 2 * cdim c' -> entry r (name (nth i (seq 0 (2 * cdim c') ++ [top]) 0)) = entry e (name' i).
Proof.
  intros [a b] [a' b'] how i le. destruct (Nat.eq_dec i (2 * cdim c')) as [->|ne].
  - rewrite app_nth2, length_seq, Nat.sub_diag by (rewrite length_seq; lia). cbn [nth]. rewrite b'. destruct how as [[-> ->]|(d & e' & ->)]; [exact b|]. rewrite e' at 2. apply a. lia.
  - rewrite app_nth1, seq_nth by (rewrite ?length_seq; lia). cbn [Nat.add]. pose proof (Nat.div_mod i 2 ltac:(lia)) as dm. pose proof (Nat.mod_upper_bound i 2 ltac:(lia)) as mb.
    assert (split_ : exists j l', i = 2 * j + bit l') by (exists (i / 2); destruct (i mod 2) as [|[|?]]; [exists false|exists true|]; cbv iota; lia). clear dm mb. destruct split_ as (j & l' & ->).
    assert (lt : j < cdim c') by (destruct l'; lia). rewrite a' by exact lt. destruct how as [[-> _]|(d & e' & _)]; [now apply a|]. rewrite a by lia. f_equal. rewrite e'. symmetry. apply face_face; lia.
Qed.
End Arguments.

(* ** Lemma 3 *)
Section Value.
Context {K : Type} (rule : coh_name -> K) (rule_name : K -> option bool) (m : nat).
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation tm_value := (tm_value rule_name). Local Abbreviation sub_value := (sub_value rule_name).
Local Abbreviation bind := (bind rule_name). Local Abbreviation generic_env := (generic_env rule_name). Local Abbreviation fits := (fits rule_name).
Local Abbreviation ty_home := (ty_home rule_name). Local Abbreviation tm_home := (tm_home rule_name). Local Abbreviation sub_home := (sub_home rule_name).
Local Abbreviation args_home := (args_home rule_name). Local Abbreviation ctx_home := (ctx_home rule_name).
Local Abbreviation glued := (glued (K := K) m). Local Abbreviation the_head := (SortedWords.head rule m).
(* The generic composite is a term of the coherence rule, of the first form *)
Hypothesis is_head : forall k p q A s, k < p -> k < q -> head rule_name (the_head k p q A s) = Some (true, glued k p q, A, s).

Lemma disk_home n : ctx_home (disk m n).
Proof.
  induction n as [|n IH]; [cbn; now repeat split|]. split; [split; [exact IH|]|].
  - intros a f. destruct (disk_fits rule_name m n a f) as (c & _ & d & nc). apply (globe_value rule_name m _ a c n nc). lia.
  - intros [|b a] f; cbn in f; [easy|]. destruct f as (f & eb & _). destruct (disk_fits rule_name m n a f) as (c & _ & d & nc). subst n. change (ty_home (cell_ty m (S (cdim c)) (globe m id (cdim c)) (var (2 * cdim c)) (var (2 * cdim c + 1))) (b :: a)).
    pose proof (named_old _ _ _ b nc) as nc'. rewrite home_cell_ty. destruct (globe_value rule_name m id _ c _ nc' (le_n _)) as [v h]. split; [exact h|]. rewrite v, firstn_cdim.
    destruct (globe_value rule_name m id _ c _ nc (le_n _)) as [v' _]. rewrite v', firstn_cdim in eb. split.
    + now apply (var_value rule_name _ _ _ _ (proj2 nc')).
    + apply (var_value rule_name _ _ b); [|exact eb]. pose proof (fits_len rule_name _ _ f) as size. rewrite len_disk in size. cbn. now rewrite (proj2 (Nat.eqb_eq _ _)) by (cbn in *; lia).
Qed.
Lemma glued_home k p q : k < p -> ctx_home (glued k p q).
Proof.
  intros lt. unfold SortedWords.glued. induction (q - k) as [|n IH]; [apply disk_home|]. split; [split; [exact IH|]|].
  - intros a f. destruct (glued_from_fits rule_name m k p n a lt f) as (_ & c & _ & d & _ & nc & _). apply (globe_value rule_name m _ a c _ nc). lia.
  - intros [|b a] f; cbn in f; [easy|]. destruct f as (f & eb & _). destruct (glued_from_fits rule_name m k p n a lt f) as (_ & c & _ & d & _ & nc & _).
    pose proof (named_old _ _ _ b nc) as nc'. rewrite <- d in *. change (ty_home (cell_ty m (S (cdim c)) (globe m (right k p) (cdim c)) (var (right k p (2 * cdim c))) (var (right k p (2 * cdim c + 1)))) (b :: a)). rewrite home_cell_ty. destruct (globe_value rule_name m _ _ c _ nc' (le_n _)) as [v h]. split; [exact h|]. rewrite v, firstn_cdim.
    destruct (globe_value rule_name m _ _ c _ nc (le_n _)) as [v' _]. rewrite v', firstn_cdim in eb. split.
    + now apply (var_value rule_name _ _ _ _ (proj2 nc')).
    + apply (var_value rule_name _ _ b); [|exact eb]. pose proof (fits_len rule_name _ _ f) as size. rewrite len_glued_from in size. rewrite right_high by lia. cbn [entry]. now rewrite (proj2 (Nat.eqb_eq _ _)) by lia.
Qed.

(* The arguments of an end of the generic composite *)
Lemma face_args k p q l r x y : k < p -> k < q -> p = S k \/ q = S k -> p <> q -> tops k p q r x y ->
  let p' := W.first_face p q in let q' := W.second_face p q in
  let x' := if p <? q then x else face l p' x in let y' := if q <? p then y else face l q' y in
  exists e, fits (glued k p' q') e /\ tops k p' q' e x' y' /\ bind (glued k p' q') (sub_value (face_sub k p q (bit l)) r) = e /\
    args_home (glued k p' q') (sub_value (face_sub k p q (bit l)) r) (sub_home (face_sub k p q (bit l)) r).
Proof.
  intros lt lt' thin ne (dx & dy & nx & ny & me & h & gx & gy) p' q' x' y'. unfold W.first_face, W.second_face in *.
  assert (dx' : cdim x' = p') by (subst x' p'; destruct (Nat.ltb_spec p q); [exact dx|apply face_dim; lia]).
  assert (dy' : cdim y' = q') by (subst y' q'; destruct (Nat.ltb_spec q p); [exact dy|apply face_dim; lia]).
  assert (kp : k < p') by (subst p'; destruct (Nat.ltb_spec p q); lia). assert (kq : k < q') by (subst q'; destruct (Nat.ltb_spec q p); lia).
  assert (gx' : good x') by (subst x' p'; destruct (Nat.ltb_spec p q); [exact gx|apply face_good; [lia|exact gx]]).
  assert (gy' : good y') by (subst y' q'; destruct (Nat.ltb_spec q p); [exact gy|apply face_good; [lia|exact gy]]).
  assert (me' : meet k x' y').
  { apply meet_faces; [lia|lia|]. apply meet_faces in me; [|lia|lia]. subst x' y' p' q'. destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); try lia; rewrite face_face by lia; exact me. }
  destruct (glued_exists rule_name m k x' y') as (e & f & t); auto; try lia. rewrite dx', dy' in f, t. exists e. split; [exact f|]. split; [exact t|].
  destruct t as (_ & _ & nx' & ny' & _). unfold face_sub. fold p' q'. unfold W.first_face, W.second_face. fold p' q'.
  set (top := if p <? q then 2 * p else 2 * p' + bit l). set (top' := if q <? p then 2 * q else 2 * q' + bit l).
  assert (size : len (glued k p' q') = 2 * p' + 1 + 2 * (q' - k)) by (unfold SortedWords.glued; apply len_glued_from).
  apply bind_vars; [exact f| |].
  - rewrite !length_app, length_skipn, length_map, length_app, !length_seq, size. cbn [length]. lia.
  - intros i small. rewrite size in small. destruct (Nat.le_gt_cases i (2 * p')) as [le|gt].
    + rewrite app_assoc, app_nth1 by (rewrite length_app, length_seq; cbn; lia). rewrite <- dx'. apply (same_names id id r e x x' l); auto; [|lia].
      subst x' top p'. destruct (Nat.ltb_spec p q); [left; split; congruence|right]. rewrite face_dim by lia. repeat split; lia.
    + rewrite app_assoc, app_nth2, length_app, length_seq by (rewrite length_app, length_seq; cbn; lia). cbn [length]. rewrite nth_skipn. set (i' := 2 * k + 1 + (i - (2 * p' + 1))).
      assert (e1 : right k p' i' = i) by (rewrite right_high; lia). rewrite <- e1.
      rewrite (nth_indep _ 0 (right k p 0)) by (rewrite length_map, length_app, length_seq; cbn; lia). rewrite map_nth. rewrite <- dy'. apply (same_names (right k p) (right k p') r e y y' l); auto; [|lia].
      subst y' top' q'. destruct (Nat.ltb_spec q p); [left; split; congruence|right]. rewrite face_dim by lia. repeat split; lia.
Qed.

(* What a type has to say for its term over the glued disks to have the composite as value *)
Definition says_composite k p q (A : Ty K) : Prop := is_arrow A /\ agree (ty_value A (generic_env (glued k p q))) = false /\
  (forall r, fits (glued k p q) r -> ty_home A r) /\ (forall r x y, fits (glued k p q) r -> tops k p q r x y -> ty_value A r = fst (join k x y)).
Lemma head_composite k p q A s r e x y : k < p -> k < q -> p = S k \/ q = S k -> says_composite k p q A ->
  bind (glued k p q) (sub_value s r) = e -> args_home (glued k p q) (sub_value s r) (sub_home s r) -> fits (glued k p q) e -> tops k p q e x y ->
  tm_value (the_head k p q A s) r (fst (join k x y)) = snd (join k x y) /\ tm_home (the_head k p q A s) r (fst (join k x y)).
Proof.
  intros lt lt' thin (ar & no & hA & vA) eb ha f t. pose proof (is_head k p q A s lt lt') as h. pose proof (vA e x y f t) as v. split.
  - rewrite (value_head rule_name _ _ _ _ _ _ _ h), eb. unfold head_value. rewrite v. unfold coherence_value. rewrite no, (composite_tops m k p q e x y lt lt' thin t). now rewrite !fit_same.
  - apply (home_head rule_name _ _ _ _ _ _ _ h). split; [now apply glued_home|]. rewrite eb. repeat split; auto.
Qed.
Lemma agree_snoc (p : sphere) v w : agree (p ++ [(v, w)]) = same_value v w.
Proof. unfold agree. now rewrite ends_snoc. Qed.
Theorem generic_value fuel k p q : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> says_composite k p q (composite_type rule m fuel k p q).
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q lt lt' thin enough; [lia|]. cbn [composite_type]. destruct ((p =? S k) && (q =? S k)) eqn:both.
  - apply andb_true_iff in both as [ep eq]. apply Nat.eqb_eq in ep, eq. subst p q.
    assert (main : forall r x y, tops k (S k) (S k) r x y -> let A := cell_ty m (S k) (globe m id k) (var (2 * k)) (var (right k (S k) (2 * k + 1))) in
      ty_value A r = firstn k (fst x) ++ [(at_ x false k, at_ y true k)] /\ ty_home A r).
    { intros r x y (dx & dy & nx & ny & me & _) A. subst A. rewrite value_cell_ty, home_cell_ty. destruct (globe_value rule_name m id r x k nx ltac:(lia)) as [-> hg].
      destruct (var_value rule_name (2 * k) r (face false k x) (firstn k (fst x))) as [-> h1]; [|reflexivity|].
      { pose proof (proj1 nx false k ltac:(lia)) as h. cbn beta iota in h. now rewrite Nat.add_0_r in h. }
      destruct (var_value rule_name (right k (S k) (2 * k + 1)) r (face true k y) (firstn k (fst x))) as [-> h2]; [exact (proj1 ny true k ltac:(lia))| |].
      { rewrite fst_face. apply meet_faces in me; [|lia|lia]. now injection me. }
      now repeat split. }
    split; [unfold cell_ty; now destruct (m <=? S k)|]. split; [|split].
    + destruct (glued_fits rule_name m k (S k) (S k) _ lt lt' (generic_fits rule_name _)) as (x & y & t). destruct (main _ x y t) as [-> _]. rewrite agree_snoc.
      destruct t as (dx & dy & nx & ny & _). pose proof (proj1 nx false k ltac:(lia)) as a. pose proof (proj1 ny true k ltac:(lia)) as b. apply generic_entry in a, b. cbn [snd Values.face] in a, b. rewrite a, b.
      unfold same_value. destruct eq_value as [h|]; [exfalso|reflexivity]. apply leaf_inj in h. injection h. rewrite right_high by lia. lia.
    + intros r f. destruct (glued_fits rule_name m k (S k) (S k) r lt lt' f) as (x & y & t). now apply (main r x y).
    + intros r x y f t. destruct (main r x y t) as [-> _]. destruct t as (dx & dy & _). unfold Values.join. rewrite dx, dy, Nat.max_id. rewrite (build_up k _ (fun l j => at_ x l j)).
      * rewrite Nat.ltb_irrefl, Nat.eqb_refl. f_equal. symmetry. apply build_low; [lia|auto].
      * intros l j h. now rewrite (proj2 (Nat.ltb_lt j k) h).
  - assert (ne : p <> q) by (intros <-; destruct thin as [e|e]; rewrite e, Nat.eqb_refl in both; discriminate).
    set (p' := W.first_face p q). set (q' := W.second_face p q). set (A := composite_type rule m fuel k p' q').
    assert (kp : k < p') by (subst p'; unfold W.first_face; destruct (Nat.ltb_spec p q); lia). assert (kq : k < q') by (subst q'; unfold W.second_face; destruct (Nat.ltb_spec q p); lia).
    assert (thin' : p' = S k \/ q' = S k) by (subst p' q'; unfold W.first_face, W.second_face; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia).
    assert (sA : says_composite k p' q' A) by (apply IH; auto; subst p' q'; unfold W.first_face, W.second_face; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia).
    set (x' := fun l x => if p <? q then x else face l p' x). set (y' := fun l y => if q <? p then y else face l q' y).
    assert (up : forall r x y, tops k p q r x y -> forall l, fst (join k x y) = fst (join k (x' l x) (y' l y)) ++ [(snd (join k (x' false x) (y' false y)), snd (join k (x' true x) (y' true y)))]).
    { intros r x y (dx & dy & _) l. subst x' y' p' q'. unfold W.first_face, W.second_face in *. destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); try lia; [apply join_up_right|apply join_up_left]; lia. }
    match goal with |- says_composite _ _ _ ?B => set (C := B) end.
    assert (main : forall r x y, tops k p q r x y -> goods r -> ty_value C r = fst (join k x y) /\ ty_home C r).
    { intros r x y t g. subst C. rewrite value_cell_ty, home_cell_ty. pose proof (up r x y t) as u.
      destruct (face_args k p q false r x y lt lt' thin ne t) as (e0 & f0 & t0 & b0 & a0). destruct (face_args k p q true r x y lt lt' thin ne t) as (e1 & f1 & t1 & b1 & a1).
      cbv zeta in *. fold p' q' in f0, t0, b0, a0, f1, t1, b1, a1. change (tops k p' q' e0 (x' false x) (y' false y)) in t0. change (tops k p' q' e1 (x' true x) (y' true y)) in t1.
      destruct (head_composite k p' q' A _ r e0 _ _ kp kq thin' sA b0 a0 f0 t0) as [v0 h0]. destruct (head_composite k p' q' A _ r e1 _ _ kp kq thin' sA b1 a1 f1 t1) as [v1 h1].
      assert (same : fst (join k (x' true x) (y' true y)) = fst (join k (x' false x) (y' false y))) by (eapply app_inv_tail; rewrite <- (u true), <- (u false); reflexivity). rewrite same in v1, h1.
      assert (size : sub_len (face_sub (K := K) k p q 0) = len (glued k p' q')) by (pose proof (args_len _ _ _ _ a0) as [z _]; rewrite sub_value_len in z; exact z).
      destruct sA as (_ & _ & hA & vA). destruct (proj1 (subst_value rule_name _ (face_sub k p q 0) r size) A) as [e o]; [rewrite b0; now apply hA|].
      cbv iota in b0. rewrite b0 in e. rewrite (vA e0 _ _ f0 t0) in e. rewrite e. cbv iota in v0, v1, h0, h1. rewrite v0, v1. split; [symmetry; apply (u false)|]. split; [exact (o a0)|now split]. }
    split; [subst C; unfold cell_ty; now destruct (m <=? _)|]. split; [|split].
    + pose proof (generic_fits rule_name (glued k p q)) as f. destruct (glued_fits rule_name m k p q _ lt lt' f) as (x & y & t). destruct (main _ x y t (fits_good rule_name _ _ f)) as [-> _]. rewrite (up _ x y t false), agree_snoc.
      destruct t as (dx & dy & nx & ny & _). pose proof (proj2 nx) as tx. pose proof (proj2 ny) as ty. apply generic_entry in tx, ty.
      unfold same_value. destruct eq_value as [h|]; [exfalso|reflexivity]. subst x' y'. cbv beta in h. subst p' q'. unfold W.first_face, W.second_face in *. destruct (Nat.ltb_spec p q) as [pq|pq], (Nat.ltb_spec q p) as [qp|qp]; try lia.
      * rewrite !join_top in h by (unfold composable; rewrite face_dim; lia).
        pose proof (proj1 ny false (q - 1) ltac:(lia)) as a. pose proof (proj1 ny true (q - 1) ltac:(lia)) as b. apply generic_entry in a, b. rewrite a, b, tx in h. rewrite !face_dim in h by lia.
        apply cmp_leaf_right in h; cbn [adim]; try lia. injection h. rewrite !right_high by lia. lia.
      * rewrite !join_top in h by (unfold composable; rewrite face_dim; lia).
        pose proof (proj1 nx false (p - 1) ltac:(lia)) as a. pose proof (proj1 nx true (p - 1) ltac:(lia)) as b. apply generic_entry in a, b. rewrite a, b, ty in h. rewrite !face_dim in h by lia.
        apply cmp_leaf_left in h; cbn [adim]; try lia. injection h. lia.
    + intros r f. destruct (glued_fits rule_name m k p q r lt lt' f) as (x & y & t). apply (main r x y t). now apply (fits_good rule_name _ _ f).
    + intros r x y f t. apply (main r x y t). now apply (fits_good rule_name _ _ f).
Qed.
(* The generic composite at any arguments *)
Theorem composite_value k p q s r x y : k < p -> k < q -> p = S k \/ q = S k -> args_home (glued k p q) (sub_value s r) (sub_home s r) -> goods r -> tops k p q (bind (glued k p q) (sub_value s r)) x y ->
  ty_value (subst_ty (SortedWords.glued_type rule m k p q) s) r = fst (join k x y) /\ ty_home (subst_ty (SortedWords.glued_type rule m k p q) s) r /\
  tm_value (SortedWords.composite rule m k p q s) r (fst (join k x y)) = snd (join k x y) /\ tm_home (SortedWords.composite rule m k p q s) r (fst (join k x y)).
Proof.
  intros lt lt' thin a g t. pose proof (generic_value (p + q) k p q lt lt' thin (le_n _)) as sA. pose proof (args_fits rule_name _ s r g a) as f. pose proof (args_len _ _ _ _ a) as [size _]. rewrite sub_value_len in size.
  destruct (head_composite k p q _ s r _ x y lt lt' thin sA eq_refl a f t) as [v h]. destruct sA as (_ & _ & hA & vA).
  destruct (proj1 (subst_value rule_name _ s r size) _ (hA _ f)) as [e o]. fold (SortedWords.glued_type rule m k p q) in *. rewrite e, (vA _ _ _ f t). repeat split; auto.
Qed.
End Value.
