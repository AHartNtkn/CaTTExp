From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp Require Import Syntax Pasting Weakening Subst GrayBasis GraySupport GraySupportFacts StrictCell StrictComplex
  StrictInterpret StrictSubstitution StrictFaces StrictReach StrictHomIndex StrictTensorRows StrictIntervals Surface.Words Surface.Composites OneCellCases StrictModel.
Import ListNotations.

(* The generic composites of Words.v satisfy the Gray side condition, in every dimension.

   The proof computes supports. For every composite, the closed support of the source
   is the source boundary of the glued disks, and likewise for the target. *)
Section Side.
Context {K : Type}.
Local Abbreviation Ty := (Ty K). Local Abbreviation Tm := (Tm K).
Local Abbreviation Sub := (Sub K). Local Abbreviation Ctx := (Ctx K).
Local Abbreviation id := (fun i : nat => i).
Local Abbreviation glued := (@glued K).

(* ** Homs of a pasting context, by lookup *)
Lemma cell_iff (G : Ctx) c : In c (cells G) <-> exists A x y h, lookup G (level c) = Some A /\
  endpoints A = Some (x, var y) /\ position y (objects G) = Some h /\
  c = {| level := level c; hom_index := h; hom_dim := dim K A - 1;
         cell_src := fst (cell_boundary A); cell_tgt := snd (cell_boundary A) |}.
Proof.
  unfold cells. rewrite in_flat_map. split.
  - intros ([v A] & here & built). apply entries_lookup in here. unfold entry_cell in built.
    destruct (endpoints A) as [[x [y| | |]]|] eqn:ends; try contradiction.
    destruct (position y (objects G)) as [h|] eqn:pos; [|contradiction].
    destruct (cell_boundary A) as [a b] eqn:bound. destruct built as [<-|[]]. cbn [level].
    exists A, x, y, h. now rewrite bound.
  - intros (A & x & y & h & here & ends & pos & ->). cbn [level] in *. exists (level c, A).
    split; [now apply entries_lookup|]. unfold entry_cell. rewrite ends, pos. destruct (cell_boundary A). now left.
Qed.

(* v is a cell of dimension n between two objects, the second being object h *)
Definition cell_at (G : Ctx) h v n (a b : nat) := exists A x y, lookup G v = Some A /\ endpoints A = Some (x, var y) /\
  position y (objects G) = Some h /\ dim K A = S n /\ cell_boundary A = (a, b).
Lemma cell_at_iff G h v n a b : cell_at G h v n a b <->
  In {| level := v; hom_index := h; hom_dim := n; cell_src := a; cell_tgt := b |} (cells G).
Proof.
  rewrite cell_iff. cbn [level]. split.
  - intros (A & x & y & here & ends & pos & d & bound). exists A, x, y, h. rewrite bound, d. cbn [fst snd]. rewrite Nat.sub_succ, Nat.sub_0_r. auto.
  - intros (A & x & y & h' & here & ends & pos & eq). injection eq as -> -> -> ->.
    exists A, x, y. repeat split; auto; [destruct A; [discriminate|cbn; lia]|now destruct (cell_boundary A)].
Qed.

Lemma height_at G h n : (forall v i a b, cell_at G h v i a b -> i <= n) -> (exists v a b, cell_at G h v n a b) ->
  hom_height (hom_at G h) = n.
Proof.
  intros bound (v & a & b & top). apply cell_at_iff in top.
  assert (all : forall c, In c (hom_cells (hom_at G h)) -> hom_dim c <= n).
  { intros c here. apply hom_cells_in in here as [here same]. apply (bound (level c) _ (cell_src c) (cell_tgt c)).
    apply cell_at_iff. rewrite <- same. now destruct c. }
  assert (max : hom_height (hom_at G h) = fold_right (fun c => Nat.max (hom_dim c)) 0 (hom_cells (hom_at G h))) by reflexivity.
  assert (top' : In {| level := v; hom_index := h; hom_dim := n; cell_src := a; cell_tgt := b |} (hom_cells (hom_at G h)))
    by (apply hom_cells_in; now split).
  rewrite max. clear max top bound. revert all top'. generalize (hom_cells (hom_at G h)) as cs. intros cs all here. apply Nat.le_antisymm.
  - clear here. induction cs as [|c cs IH]; cbn [fold_right]; [lia|].
    pose proof (all c (or_introl eq_refl)). pose proof (IH (fun c here => all c (or_intror here))). lia.
  - clear all. induction cs as [|c cs IH]; cbn [fold_right]; [contradiction|]. destruct here as [->|here]; [cbn [hom_dim]; lia|].
    pose proof (IH here). lia.
Qed.

Lemma piece_iff G h v n s : In v (piece (hom_at G h) n s) <->
  (exists a b, cell_at G h v n a b) /\ (forall v' a b, cell_at G h v' (S n) a b -> (if s then a else b) <> v).
Proof.
  assert (cell_of : forall c, In c (cells G) /\ hom_index c = h -> cell_at G h (level c) (hom_dim c) (cell_src c) (cell_tgt c)).
  { intros [v' h' n' a b] [here same]. cbn in *. subst h'. now apply cell_at_iff. }
  assert (le : forall v' a b i, cell_at G h v' i a b -> i <= hom_height (hom_at G h)).
  { intros v' a b i here. apply cell_at_iff in here.
    assert (inside : In {| level := v'; hom_index := h; hom_dim := i; cell_src := a; cell_tgt := b |} (hom_cells (hom_at G h)))
      by (apply hom_cells_in; now split).
    change (hom_height (hom_at G h)) with (fold_right (fun c => Nat.max (hom_dim c)) 0 (hom_cells (hom_at G h))).
    revert inside. generalize (hom_cells (hom_at G h)) as cs. induction cs as [|c cs IH]; [contradiction|].
    cbn [fold_right]. intros [->|inside]; [cbn [hom_dim]; lia|]. pose proof (IH inside). lia. }
  unfold piece. destruct (Nat.eqb_spec n (hom_height (hom_at G h))) as [eq|ne]; [|destruct (Nat.ltb_spec n (hom_height (hom_at G h))) as [lt|gt]].
  - rewrite in_map_iff. split.
    + intros (c & <- & here). apply filter_In in here as [here d]. apply Nat.eqb_eq in d. apply hom_cells_in, cell_of in here.
      rewrite d in here. split; [eauto|]. intros v' a b higher. apply le in higher. lia.
    + intros [(a & b & here) _]. apply cell_at_iff in here. eexists. split; [|apply filter_In; split; [apply hom_cells_in; split; [exact here|reflexivity]|]]; cbn; auto using Nat.eqb_refl.
  - rewrite in_map_iff. split.
    + intros (c & <- & here). apply filter_In in here as [here d]. apply andb_true_iff in d as [d free]. apply Nat.eqb_eq in d.
      apply hom_cells_in, cell_of in here. rewrite d in here. split; [eauto|]. intros v' a b higher bad.
      apply negb_true_iff in free. rewrite <- not_true_iff_false in free. apply free, existsb_exists. apply cell_at_iff in higher.
      eexists. split; [apply hom_cells_in; split; [exact higher|reflexivity]|]. unfold hits_face. cbn. rewrite Nat.eqb_refl. now apply Nat.eqb_eq.
    + intros [(a & b & here) free]. apply cell_at_iff in here. eexists. split; [|apply filter_In; split; [apply hom_cells_in; split; [exact here|reflexivity]|]]; [reflexivity|].
      cbn [hom_dim]. rewrite Nat.eqb_refl. apply negb_true_iff, not_true_iff_false. intros bad. apply existsb_exists in bad as (c & inside & hit).
      unfold hits_face in hit. apply andb_true_iff in hit as [d hit]. apply Nat.eqb_eq in d, hit. apply hom_cells_in, cell_of in inside.
      rewrite d in inside. exact (free _ _ _ inside hit).
  - split; [contradiction|]. intros [(a & b & here) _]. apply le in here. lia.
Qed.

(* ** Chains of one and of two homs *)
Lemma chain_nil s n w : In w (chain s n []) <-> n = 0 /\ w = [].
Proof. cbn [chain]. destruct (Nat.eqb_spec n 0) as [->|ne]; cbn; [intuition congruence|intuition]. Qed.
Lemma chain_cons s n h hs w : In w (chain s n (h :: hs)) <->
  exists i v w', i <= n /\ w = v :: w' /\ In v (piece h i s) /\ In w' (chain (if Nat.odd i then negb s else s) (n - i) hs).
Proof.
  cbn [chain]. rewrite in_flat_map. split.
  - intros (i & small & here). apply in_seq in small. unfold product_cell in here. apply in_flat_map in here as (v & one & here).
    apply in_map_iff in here as (w' & <- & rest). exists i, v, w'. repeat split; auto; lia.
  - intros (i & v & w' & small & -> & one & rest). exists i. split; [apply in_seq; lia|]. unfold product_cell. apply in_flat_map.
    exists v. split; [exact one|]. now apply in_map.
Qed.
Lemma chain_one s n h w : In w (chain s n [h]) <-> exists v, w = [v] /\ In v (piece h n s).
Proof.
  rewrite chain_cons. split.
  - intros (i & v & w' & small & -> & here & rest). apply chain_nil in rest as [d ->]. exists v. replace n with i by lia. auto.
  - intros (v & -> & here). exists n, v, []. rewrite Nat.sub_diag. repeat split; auto. apply chain_nil. auto.
Qed.
Lemma lower_iff n hs w : In w (lower_chains n hs) <-> exists i s, i < n /\ In w (chain s i hs).
Proof.
  induction n as [|n IH]; cbn [lower_chains]; [split; [contradiction|intros (i & s & bad & _); lia]|].
  rewrite !in_app_iff, IH. split.
  - intros [(i & s & lt & here)|[here|here]]; [exists i, s|exists n, false|exists n, true]; split; auto; lia.
  - intros (i & s & lt & here). destruct (Nat.eq_dec i n) as [->|]; [destruct s; auto|]. left. exists i, s. split; [lia|exact here].
Qed.

(* ** Total ends *)
Lemma conclude (G : Ctx) (B : Ty) t u d : tensor_dim (homs G) = d -> dim K B = d -> ends_ok G B = true ->
  (forall w, In w (term_support t B) <-> In w (GrayBasis.boundary false (homs G))) ->
  (forall w, In w (term_support u B) <-> In w (GrayBasis.boundary true (homs G))) ->
  total_case G B (term_support t B) (term_support u B) = true.
Proof.
  intros height dB ends src tgt. unfold total_case. rewrite ends, dB, height, Nat.eqb_refl. cbn [andb].
  apply andb_true_iff. split; now apply support_eqb_spec, down_congr.
Qed.

(* ** Renaming *)
Lemma image_rename (f : Sub) name w N : (forall i, i < N -> sub_lookup K f i = var (name i)) -> N <= sub_len K f ->
  Forall (fun i => i < N) w -> image_tuple (sub_tops f) w = [map name w].
Proof.
  intros vals le. induction 1 as [|i w small all IH]; [reflexivity|]. cbn [image_tuple map].
  rewrite sub_tops_lookup by lia. rewrite vals, IH by exact small. reflexivity.
Qed.
Lemma image_rename_in (f : Sub) name X N w : (forall i, i < N -> sub_lookup K f i = var (name i)) -> N <= sub_len K f ->
  (forall x, In x X -> Forall (fun i => i < N) x) -> In w (image_support (sub_tops f) X) <-> exists x, In x X /\ w = map name x.
Proof.
  intros vals le all. unfold image_support. rewrite in_flat_map. split; intros (x & here & eq); exists x; (split; [exact here|]).
  - rewrite (image_rename f name x N) in eq by auto. destruct eq as [<-|[]]. reflexivity.
  - rewrite (image_rename f name x N) by auto. now left.
Qed.
Lemma type_support_subst_in A (f : Sub) w : scoped_ty (sub_len K f) A ->
  In w (type_support (subst_ty A f)) <-> In w (image_support (sub_tops f) (type_support A)).
Proof.
  unfold image_support. induction A as [|B IH t u]; intros ok; [reflexivity|]. destruct ok as (okB & okt & oku).
  destruct B as [|C a b]; [reflexivity|]. specialize (IH okB).
  change (type_support (subst_ty (arr (arr C a b) t u) f)) with
    (type_support (subst_ty (arr C a b) f) ++ top_support (subst_tm K t f) ++ top_support (subst_tm K u f)).
  change (type_support (arr (arr C a b) t u)) with (type_support (arr C a b) ++ top_support t ++ top_support u).
  rewrite !flat_map_app, !in_app_iff, IH.
  assert (tops : forall v, scoped_tm (sub_len K f) v -> In w (top_support (subst_tm K v f)) <-> In w (image_support (sub_tops f) (top_support v)))
    by (intros v okv; split; apply Permutation_in; [|symmetry]; now apply top_substitution).
  now rewrite (tops t okt), (tops u oku).
Qed.

(* ** The variables of two glued disks *)
Definition within n p e := n < p /\ e < 2 \/ n = p /\ e = 0.
Lemma right_spec k p i : i < 2 * k /\ right_variable k p i = i \/ i = 2 * k /\ right_variable k p i = 2 * k + 1 \/
  2 * k < i /\ right_variable k p i = 2 * p + (i - 2 * k).
Proof.
  destruct (Nat.lt_trichotomy i (2 * k)) as [lt|[->|gt]]; [left|right; left|right; right]; split; auto.
  - now apply name_low. - apply name_mid. - now apply name_high.
Qed.
Lemma lookup_first k p q n e : within n p e -> lookup (glued k p q) (2 * n + e) = Some (globe id n).
Proof.
  intros [[lt two]|[-> ->]]; apply glued_first; [now apply disk_lookup|]. rewrite Nat.add_0_r. apply disk_lookup_top.
Qed.
Lemma lookup_second k p q n e : k < p -> k <= q -> within n q e ->
  lookup (glued k p q) (right_variable k p (2 * n + e)) = Some (globe (right_variable k p) n).
Proof. intros lt le w. apply glued_second; [exact lt|]. unfold within in w. replace (k + (q - k)) with q by lia. exact w. Qed.
Lemma variable_cases k p q v : k < p -> k <= q -> v < len (glued k p q) ->
  exists n e, within n p e /\ v = 2 * n + e \/ within n q e /\ v = right_variable k p (2 * n + e).
Proof.
  intros lt le small. unfold Words.glued in small. rewrite glued_len in small. unfold within.
  destruct (Nat.le_gt_cases v (2 * p)).
  - exists (v / 2), (v mod 2). pose proof (Nat.div_mod_eq v 2). pose proof (Nat.mod_upper_bound v 2 ltac:(lia)). lia.
  - set (x := v - 2 * p + 2 * k). exists (x / 2), (x mod 2). pose proof (Nat.div_mod_eq x 2). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)).
    right. rewrite <- H0. destruct (right_spec k p x); lia.
Qed.
Lemma globe_endpoints name n : endpoints (globe (K := K) name (S n)) = Some (var (name 0), var (name 1)).
Proof. induction n as [|n IH]; [reflexivity|exact IH]. Qed.
Definition low_boundary (name : nat -> nat) n := match n with 0 => (0, 0) | S n => (name (2 * S n), name (2 * S n + 1)) end.
Lemma globe_boundary name n : cell_boundary (globe (K := K) name (S n)) = low_boundary name n.
Proof. destruct n; reflexivity. Qed.
Lemma globe_succ name n A : globe (K := K) name n = A -> n <> 0 -> exists m, n = S m.
Proof. destruct n; [congruence|eauto]. Qed.

Lemma glued_objects k p q : k < p -> objects (glued k p q) = if Nat.eqb k 0 then (if Nat.eqb q 0 then [0; 1] else [0; 1; 2 * p + 1]) else [0; 1].
Proof.
  intros lt. assert (first : objects (Words.disk (K := K) p) = [0; 1]).
  { destruct p as [|p]; [lia|]. clear lt. induction p as [|p IH]; [reflexivity|]. 
    change (objects (extend (extend (Words.disk (S p)) (globe (K := K) id (S p))) (globe id (S (S p)))) = [0; 1]).
    rewrite !objects_extend. exact IH. }
  unfold Words.glued. destruct (Nat.eqb_spec k 0) as [->|ne].
  - rewrite Nat.sub_0_r. destruct (Nat.eqb_spec q 0) as [->|nq]; [exact first|]. destruct q as [|q]; [lia|]. clear nq.
    induction q as [|q IH].
    + cbn [glued_from]. rewrite !objects_extend. cbn [Nat.add Words.globe]. now rewrite first, disk_len.
    + set (G := glued_from 0 p (S q)) in *. change (glued_from 0 p (S (S q))) with
        (extend (extend G (globe (K := K) (right_variable 0 p) (S q))) (globe (right_variable 0 p) (S (S q)))).
      rewrite !objects_extend. exact IH.
  - induction (q - k) as [|n IH]; [exact first|]. set (G := glued_from k p n) in *. change (glued_from k p (S n)) with
      (extend (extend G (globe (K := K) (right_variable k p) (k + n))) (globe (right_variable k p) (S (k + n)))).
    rewrite !objects_extend. destruct (k + n) eqn:pos; [lia|exact IH].
Qed.

Lemma glued_invariant k p q : k < p -> pasting_invariant (glued k p q).
Proof. intros lt. apply pasting_context_invariant. now apply glued_pasting. Qed.

(* The cells of the glued disks *)
Lemma glued_cells k p q h v n a b : k < p -> k < q -> cell_at (glued k p q) h v n a b <->
  exists e, h = 1 /\ within (S n) p e /\ v = 2 * S n + e /\ (a, b) = low_boundary id n \/
    h = (if Nat.eqb k 0 then 2 else 1) /\ within (S n) q e /\ v = right_variable k p (2 * S n + e) /\ (a, b) = low_boundary (right_variable k p) n.
Proof.
  intros lt lt'. assert (one : position 1 (objects (glued k p q)) = Some 1).
  { rewrite glued_objects by exact lt. destruct (Nat.eqb k 0); [destruct (Nat.eqb q 0)|]; reflexivity. }
  assert (two : position (right_variable k p 1) (objects (glued k p q)) = Some (if Nat.eqb k 0 then 2 else 1)).
  { rewrite glued_objects by exact lt. destruct (Nat.eqb_spec k 0) as [->|ne].
    - rewrite (proj2 (Nat.eqb_neq q 0)) by lia. rewrite name_high by lia. cbn [position].
      replace (2 * p + (1 - 2 * 0)) with (2 * p + 1) by lia. rewrite !(proj2 (Nat.eqb_neq _ _)) by lia. now rewrite Nat.eqb_refl.
    - rewrite name_low by lia. reflexivity. }
  split.
  - intros (A & x & y & here & ends & pos & d & bound).
    destruct (variable_cases k p q v lt ltac:(lia) (lookup_bound _ _ _ here)) as (j & e & [[w ->]|[w ->]]).
    + rewrite lookup_first in here by exact w. injection here as <-. rewrite dim_globe in d. subst j.
      rewrite globe_endpoints in ends. injection ends as <- <-. rewrite one in pos. injection pos as <-.
      rewrite globe_boundary in bound. exists e. left. auto.
    + rewrite lookup_second in here by (lia || exact w). injection here as <-. rewrite dim_globe in d. subst j.
      rewrite globe_endpoints in ends. injection ends as <- <-. rewrite two in pos. injection pos as <-.
      rewrite globe_boundary in bound. exists e. right. auto.
  - intros (e & [(-> & w & -> & eq)|(-> & w & -> & eq)]).
    + exists (globe id (S n)), (var 0), 1. rewrite lookup_first, globe_endpoints, dim_globe, globe_boundary by exact w. auto.
    + exists (globe (right_variable k p) (S n)), (var (right_variable k p 0)), (right_variable k p 1).
      rewrite lookup_second, globe_endpoints, dim_globe, globe_boundary by (lia || exact w). auto.
Qed.
(* The variables that survive in a boundary: those that are not on the opposite face *)
Lemma glued_piece k p q h v n s : k < p -> k < q -> In v (piece (hom_at (glued k p q) h) n s) <->
  let opposite := if s then 0 else 1 in
  (exists e, h = 1 /\ within (S n) p e /\ v = 2 * S n + e \/ h = (if Nat.eqb k 0 then 2 else 1) /\ within (S n) q e /\ v = right_variable k p (2 * S n + e)) /\
  ~ (h = 1 /\ S n < p /\ v = 2 * S n + opposite) /\ ~ (h = (if Nat.eqb k 0 then 2 else 1) /\ S n < q /\ v = right_variable k p (2 * S n + opposite)).
Proof.
  intros lt lt'. cbn zeta. rewrite piece_iff. split.
  - intros [(a & b & here) free]. split; [|split].
    + apply glued_cells in here as (e & here); auto. exists e. tauto.
    + intros (-> & less & ->). apply (free (2 * S (S n)) (2 * S n) (2 * S n + 1)); [|destruct s; lia].
      apply glued_cells; auto. exists 0. left. unfold within, low_boundary. repeat split; lia.
    + intros (-> & less & ->). apply (free (right_variable k p (2 * S (S n) + 0)) (right_variable k p (2 * S n)) (right_variable k p (2 * S n + 1)));
        [|destruct s; f_equal; lia].
      apply glued_cells; auto. exists 0. right. unfold within, low_boundary. repeat split; lia.
  - intros ((e & here) & one & two). split.
    + destruct here as [(-> & w & ->)|(-> & w & ->)].
      * exists (fst (low_boundary id n)), (snd (low_boundary id n)). apply glued_cells; auto. exists e. left. now destruct (low_boundary id n).
      * exists (fst (low_boundary (right_variable k p) n)), (snd (low_boundary (right_variable k p) n)). apply glued_cells; auto. exists e. right.
        now destruct (low_boundary (right_variable k p) n).
    + intros v' a b higher bad. apply glued_cells in higher as (e' & [(-> & w & _ & eq)|(-> & w & _ & eq)]); auto; injection eq as -> ->; unfold within in w.
      * apply one. repeat split; [lia|]. rewrite <- bad. destruct s; lia.
      * apply two. repeat split; [lia|]. rewrite <- bad. destruct s; f_equal; lia.
Qed.

(* ** Boundaries of the glued disks

   One of the two disks has dimension k + 1. For k = 0 a cell of the tensor product is
   a pair, and one entry is constant. *)
Definition surviving (last : bool) k p q j v := let opposite := if last then 0 else 1 in
  (exists e, within j p e /\ v = 2 * j + e \/ within j q e /\ v = right_variable k p (2 * j + e)) /\
  ~ (j < p /\ v = 2 * j + opposite) /\ ~ (j < q /\ v = right_variable k p (2 * j + opposite)).
Definition pair p q i (w : tuple) := q = 1 /\ w = [i; 2 * p + 2] \/ p = 1 /\ w = [2; 2 * p + i].
Definition low k p q b (w : tuple) := exists j e, 1 <= j /\ j < b /\
  if Nat.eqb k 0 then e < 2 /\ pair p q (2 * j + e) w
  else exists v, w = [v] /\ v <> 2 * k + 1 /\ (within j p e /\ v = 2 * j + e \/ within j q e /\ v = right_variable k p (2 * j + e)).
Definition surface (last : bool) k p q (w : tuple) := let j := Nat.max p q - 1 in
  if Nat.eqb k 0 then pair p q (2 * j + if last then 1 else 0) w else exists v, w = [v] /\ surviving last k p q j v.
Definition top_cells k p q (w : tuple) := let j := Nat.max p q in
  if Nat.eqb k 0 then pair p q (2 * j) w else exists v, w = [v] /\ surviving true k p q j v.

Ltac name_one k p i := let r := fresh "r" in let n := fresh "name" in
  pose proof (right_spec k p i) as n; set (r := right_variable k p i) in *; clearbody r.
Ltac names := unfold within, pair in *; repeat match goal with
  | |- context [right_variable ?k ?p ?i] => name_one k p i
  | H : context [right_variable ?k ?p ?i] |- _ => name_one k p i end.

Lemma glued_homs k p q : k < p -> k < q ->
  homs (glued k p q) = if Nat.eqb k 0 then [hom_at (glued k p q) 1; hom_at (glued k p q) 2] else [hom_at (glued k p q) 1].
Proof.
  intros lt lt'. rewrite homs_by_index, glued_objects by exact lt. rewrite (proj2 (Nat.eqb_neq q 0)) by lia.
  now destruct (Nat.eqb k 0).
Qed.
Lemma height_first k p q : k < p -> k < q -> (k = 0 \/ q <= p) -> hom_height (hom_at (glued k p q) 1) = p - 1.
Proof.
  intros lt lt' which. apply height_at.
  - intros v i a b here. apply glued_cells in here as (e & here); auto. unfold within in here.
    destruct (Nat.eqb_spec k 0); lia.
  - exists (2 * p), (fst (low_boundary id (p - 1))), (snd (low_boundary id (p - 1))). apply glued_cells; auto. exists 0. left.
    unfold within. repeat split; try lia. now destruct (low_boundary id (p - 1)).
Qed.
Lemma height_second k p q : k < p -> k < q -> (k = 0 \/ p <= q) -> hom_height (hom_at (glued k p q) (if Nat.eqb k 0 then 2 else 1)) = q - 1.
Proof.
  intros lt lt' which. apply height_at.
  - intros v i a b here. apply glued_cells in here as (e & here); auto. unfold within in here.
    destruct (Nat.eqb_spec k 0); lia.
  - exists (right_variable k p (2 * q)), (fst (low_boundary (right_variable k p) (q - 1))), (snd (low_boundary (right_variable k p) (q - 1))).
    apply glued_cells; auto. exists 0. right. unfold within. repeat split; try lia; [f_equal; lia|].
    now destruct (low_boundary (right_variable k p) (q - 1)).
Qed.
Lemma glued_tensor k p q : k < p -> k < q -> p = S k \/ q = S k -> tensor_dim (homs (glued k p q)) = Nat.max p q - 1.
Proof.
  intros lt lt' thin. rewrite glued_homs by assumption. pose proof (height_first k p q lt lt') as one. pose proof (height_second k p q lt lt') as two.
  destruct (Nat.eqb_spec k 0) as [->|ne]; unfold tensor_dim; cbn [fold_right].
  - rewrite one, two by auto. lia.
  - destruct (Nat.le_ge_cases q p); [rewrite one by auto|rewrite two by auto]; lia.
Qed.

Lemma piece_one k p q v n s : 0 < k -> k < p -> k < q -> In v (piece (hom_at (glued k p q) 1) n s) <-> surviving s k p q (S n) v.
Proof.
  intros pos lt lt'. rewrite glued_piece by assumption. cbn zeta. unfold surviving. rewrite (proj2 (Nat.eqb_neq k 0)) by lia.
  split; intros ((e & here) & a & b); (split; [exists e; tauto|]); split; tauto.
Qed.
Lemma piece_left p q v n s : 0 < p -> 0 < q -> In v (piece (hom_at (glued 0 p q) 1) n s) <->
  (exists e, within (S n) p e /\ v = 2 * S n + e) /\ ~ (S n < p /\ v = 2 * S n + if s then 0 else 1).
Proof.
  intros lt lt'. rewrite glued_piece by assumption. cbn [Nat.eqb]. split.
  - intros ((e & [here|[bad _]]) & a & _); [|lia]. split; [exists e|]; tauto.
  - intros ((e & here) & a). split; [exists e; tauto|]. split; [tauto|lia].
Qed.
Lemma piece_right p q v n s : 0 < p -> 0 < q -> In v (piece (hom_at (glued 0 p q) 2) n s) <->
  (exists e, within (S n) q e /\ v = 2 * p + (2 * S n + e)) /\ ~ (S n < q /\ v = 2 * p + (2 * S n + if s then 0 else 1)).
Proof.
  intros lt lt'. rewrite glued_piece by assumption. cbn [Nat.eqb]. split.
  - intros ((e & [[bad _]|here]) & _ & a); [lia|]. rewrite !name_high in * by lia. split; [exists e|]; try tauto; lia.
  - intros ((e & here) & a). split; [exists e; right; rewrite name_high by lia; repeat split; try tauto; lia|]. split; [lia|]. rewrite name_high by lia. lia.
Qed.

Lemma chain_at k p q n s w : k < p -> k < q -> p = S k \/ q = S k -> In w (chain s n (homs (glued k p q))) <->
  if Nat.eqb k 0 then
    S n <= Nat.max p q /\ exists e, within (S n) (Nat.max p q) e /\ pair p q (2 * S n + e) w /\ (S n < Nat.max p q -> e = if s then 1 else 0)
  else exists v, w = [v] /\ surviving s k p q (S n) v.
Proof.
  intros lt lt' thin. rewrite glued_homs by assumption. destruct (Nat.eqb_spec k 0) as [->|ne].
  - rewrite chain_cons. split.
    + intros (i & v & w' & small & -> & one & rest). apply chain_one in rest as (v' & -> & two).
      apply piece_left in one as ((e & w & ->) & free); [|lia|lia]. apply piece_right in two as ((e' & w' & ->) & free'); [|lia|lia].
      unfold within, pair in *. destruct (Nat.eq_dec q 1) as [->|nq].
      * assert (n - i = 0 /\ e' = 0) as [ni ->] by lia. assert (i = n) by lia. subst i. split; [lia|]. exists e. split; [lia|].
        split; [left; split; [reflexivity|repeat f_equal; lia]|]. destruct s; lia.
      * assert (p = 1) by lia. subst p. assert (i = 0 /\ e = 0) as [-> ->] by lia. rewrite Nat.sub_0_r in *. split; [lia|]. exists e'. split; [lia|].
        split; [right; split; [reflexivity|repeat f_equal; lia]|]. cbn [Nat.odd] in free'. destruct s; cbn in free'; lia.
    + intros (small & e & w' & [[-> ->]|[-> ->]] & side); unfold within in w'.
      * exists n, (2 * S n + e), [2 * p + 2]. split; [lia|]. split; [reflexivity|]. split.
        -- apply piece_left; [lia|lia|]. split; [exists e; unfold within; lia|]. destruct s; lia.
        -- apply chain_one. exists (2 * p + 2). split; [reflexivity|]. rewrite Nat.sub_diag. apply piece_right; [lia|lia|].
           split; [exists 0; unfold within; lia|lia].
      * exists 0, 2, [2 * 1 + (2 * S n + e)]. split; [lia|]. split; [reflexivity|]. split.
        -- apply piece_left; [lia|lia|]. split; [exists 0; unfold within; lia|lia].
        -- apply chain_one. eexists. split; [reflexivity|]. rewrite Nat.sub_0_r. apply piece_right; [lia|lia|].
           split; [exists e; unfold within; lia|]. cbn. destruct s; cbn; lia.
  - rewrite chain_one. split; intros (v & -> & here); exists v; (split; [reflexivity|]); apply piece_one in here || apply piece_one; auto; lia.
Qed.

(* Every cell below the top one or two dimensions is in a boundary, except the k-cell along which the disks meet *)
Lemma low_chains k p q b w : k < p -> k < q -> p = S k \/ q = S k -> b < Nat.max p q ->
  In w (lower_chains b (homs (glued k p q))) <-> low k p q (S b) w.
Proof.
  intros lt lt' thin small. rewrite lower_iff. unfold low. split.
  - intros (i & s & less & here). apply chain_at in here; auto. destruct (Nat.eqb_spec k 0) as [->|ne].
    + destruct here as (_ & e & w' & pr & _). exists (S i), e. repeat split; try lia; [unfold within in w'; lia|exact pr].
    + destruct here as (v & -> & (e & here) & a & b'). exists (S i), e. repeat split; try lia. exists v. split; [reflexivity|]. split; [|exact here].
      destruct s; intros ->; names; lia.
  - intros (j & e & pos & less & here). destruct j as [|j]; [lia|]. destruct (Nat.eqb_spec k 0) as [->|ne].
    + destruct here as (two & pr). exists j, (Nat.eqb e 1). split; [lia|]. apply chain_at; auto. cbn [Nat.eqb]. split; [lia|].
      exists e. split; [unfold within; lia|]. split; [exact pr|]. intros _. destruct (Nat.eqb_spec e 1); lia.
    + destruct here as (v & -> & away & here).
      assert (which : surviving true k p q (S j) v \/ surviving false k p q (S j) v).
      { unfold surviving. destruct (Nat.eq_dec e 0) as [->|]; [right|left]; (split; [exists e || exists 0; exact here|]); names; lia. }
      destruct which as [which|which]; [exists j, true|exists j, false]; (split; [lia|]); apply chain_at; auto;
        rewrite (proj2 (Nat.eqb_neq k 0)) by lia; eauto.
Qed.
Lemma boundary_at k p q s w : k < p -> k < q -> p = S k \/ q = S k -> 2 <= Nat.max p q ->
  In w (GrayBasis.boundary s (homs (glued k p q))) <-> low k p q (Nat.max p q - 1) w \/ surface s k p q w.
Proof.
  intros lt lt' thin big. unfold GrayBasis.boundary. rewrite in_app_iff, glued_tensor by assumption.
  rewrite low_chains, chain_at by (auto; lia). replace (S (Nat.max p q - 1 - 1)) with (Nat.max p q - 1) by lia. unfold surface.
  destruct (Nat.eqb_spec k 0) as [->|ne]; [|tauto]. split; (intros [here|here]; [now left|right]).
  - destruct here as (_ & e & w' & pr & side). now rewrite <- side by lia.
  - split; [lia|]. eexists. split; [|split; [exact here|auto]]. unfold within. destruct s; lia.
Qed.
Lemma top_at k p q w : k < p -> k < q -> p = S k \/ q = S k -> In w (top_chain (homs (glued k p q))) <-> top_cells k p q w.
Proof.
  intros lt lt' thin. rewrite top_chain_correct, glued_tensor, chain_at by assumption. replace (S (Nat.max p q - 1)) with (Nat.max p q) by lia.
  unfold top_cells. destruct (Nat.eqb_spec k 0) as [->|ne]; [|reflexivity]. split.
  - intros (_ & e & w' & pr & _). unfold within in w'. replace e with 0 in pr by lia. now rewrite Nat.add_0_r in pr.
  - intros pr. split; [lia|]. exists 0. rewrite Nat.add_0_r. split; [unfold within; lia|]. split; [exact pr|lia].
Qed.

(* All cells below dimension max p q, in terms of the next dimension down *)
Lemma low_step k p q w : k < p -> k < q -> p = S k \/ q = S k -> 2 <= Nat.max p q ->
  low k p q (Nat.max p q) w <-> low k p q (Nat.max p q - 1) w \/ surface false k p q w \/ surface true k p q w.
Proof.
  intros lt lt' thin big. unfold surface. set (m := Nat.max p q) in *. split.
  - intros (j & e & pos & less & here). destruct (Nat.eq_dec j (m - 1)) as [->|]; [right|left; exists j, e; repeat split; auto; lia].
    destruct (Nat.eqb_spec k 0) as [->|ne].
    + destruct here as [two pr]. destruct (Nat.eq_dec e 0) as [->|]; [now left|right]. now replace e with 1 in pr by lia.
    + destruct here as (v & -> & away & here). assert (which : surviving false k p q (m - 1) v \/ surviving true k p q (m - 1) v).
      { unfold surviving. destruct (Nat.eq_dec e 0) as [->|]; [left|right]; (split; [exists e || exists 0; exact here|]); names; lia. }
      destruct which; eauto.
  - intros [(j & e & pos & less & here)|here]; [exists j, e; repeat split; auto; lia|].
    assert (side : exists s : bool, if Nat.eqb k 0 then pair p q (2 * (m - 1) + if s then 1 else 0) w else exists v, w = [v] /\ surviving s k p q (m - 1) v)
      by (destruct here as [here|here]; [exists false|exists true]; exact here). clear here. destruct side as (s & here). unfold low. destruct (Nat.eqb_spec k 0) as [->|ne].
    + exists (m - 1), (if s then 1 else 0). repeat split; try lia; [destruct s; lia|exact here].
    + destruct here as (v & -> & (e & here) & a & b). exists (m - 1), e. repeat split; try lia. exists v. repeat split; auto.
      unfold m in *. destruct s; intros ->; names; lia.
Qed.

(* ** The renaming of a face *)
Definition face_name k p q s i := let p' := first_face p q in if Nat.ltb i (2 * p') then i
  else if Nat.eqb i (2 * p') then (if Nat.ltb p q then 2 * p else 2 * p' + s)
  else 2 * p + (i - 2 * p') + (if Nat.eqb (i - 2 * p') (2 * (second_face p q - k)) then (if Nat.ltb q p then 0 else s) else 0).
Lemma face_cases k p q : k < first_face p q -> k < second_face p q -> p = S k \/ q = S k ->
  p < q /\ p = S k /\ first_face p q = p /\ second_face p q = q - 1 /\ S k < q \/
  q < p /\ q = S k /\ first_face p q = p - 1 /\ second_face p q = q /\ S k < p.
Proof. unfold first_face, second_face. destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia. Qed.
Lemma face_values k p q s i : k < first_face p q -> k < second_face p q -> s < 2 -> p = S k \/ q = S k ->
  i < 2 * first_face p q + 1 + 2 * (second_face p q - k) -> sub_lookup K (face_sub k p q s) i = var (face_name k p q s i).
Proof.
  intros lt lt' two thin small. pose proof (first_face_below p q). pose proof (second_face_below p q).
  unfold face_name. cbn zeta. set (p' := first_face p q) in *. set (q' := second_face p q) in *.
  assert (one : length (disk_names (K := K) p' (if Nat.ltb p q then 2 * p else 2 * p' + s)) = 2 * p' + 1)
    by (unfold disk_names; rewrite length_map, length_app, length_seq; reflexivity).
  unfold face_sub. fold p' q'. unfold glue_sub.
  set (first := disk_names (K := K) p' (if Nat.ltb p q then 2 * p else 2 * p' + s)) in *.
  set (second := map (fun i0 => var (right_variable k p i0)) (seq 0 (2 * q') ++ [if Nat.ltb q p then 2 * q else 2 * q' + s])).
  assert (lens : length second = 2 * q' + 1) by (unfold second; rewrite length_map, length_app, length_seq; reflexivity).
  rewrite of_list_at with (z := var (right_variable k p 0)) by (rewrite length_app, length_skipn; lia).
  destruct (Nat.ltb_spec i (2 * p')); [|destruct (Nat.eqb_spec i (2 * p')) as [->|ne]].
  - rewrite app_nth1 by lia. unfold first, disk_names. rewrite nth_indep with (d' := var (K := K) 0) by (rewrite length_map, length_app, length_seq; cbn; lia).
    rewrite (map_nth var). rewrite app_nth1 by (rewrite length_seq; lia). now rewrite seq_nth.
  - rewrite app_nth1 by lia. unfold first, disk_names. rewrite nth_indep with (d' := var (K := K) 0) by (rewrite length_map, length_app, length_seq; cbn; lia).
    rewrite (map_nth var). rewrite app_nth2 by (rewrite length_seq; lia). now rewrite length_seq, Nat.sub_diag.
  - rewrite app_nth2, one, nth_skipn by lia. unfold second. rewrite (map_nth (fun i0 => var (right_variable k p i0))). f_equal.
    replace (2 * k + 1 + (i - (2 * p' + 1))) with (2 * k + (i - 2 * p')) by lia.
    destruct (Nat.eqb_spec (i - 2 * p') (2 * (q' - k))) as [eq|ne'].
    + rewrite app_nth2 by (rewrite length_seq; lia). rewrite length_seq. replace (2 * k + (i - 2 * p') - 2 * q') with 0 by lia. cbn [nth].
      destruct (face_cases k p q lt lt' thin) as [c|c]; fold p' q' in c; destruct (Nat.ltb_spec q p); try lia; rewrite name_high; lia.
    + rewrite app_nth1 by (rewrite length_seq; lia). rewrite seq_nth by lia. rewrite name_high; lia.
Qed.

Lemma face_spec k p q s i : k < first_face p q -> k < second_face p q -> let n := face_name k p q s i in let p' := first_face p q in let q' := second_face p q in
  i < 2 * p' /\ n = i \/ i = 2 * p' /\ (p < q /\ n = 2 * p \/ q <= p /\ n = 2 * p' + s) \/
  2 * p' < i /\ i - 2 * p' <> 2 * (q' - k) /\ n = 2 * p + (i - 2 * p') \/
  2 * p' < i /\ i - 2 * p' = 2 * (q' - k) /\ (q < p /\ n = 2 * p + (i - 2 * p') \/ p <= q /\ n = 2 * p + (i - 2 * p') + s).
Proof.
  intros lt lt'. cbn zeta. unfold face_name. cbn zeta. destruct (Nat.ltb_spec i (2 * first_face p q)); [lia|].
  destruct (Nat.eqb_spec i (2 * first_face p q)); [destruct (Nat.ltb_spec p q); lia|].
  destruct (Nat.eqb_spec (i - 2 * first_face p q) (2 * (second_face p q - k))); [destruct (Nat.ltb_spec q p)|]; lia.
Qed.
Lemma low_bounded k p q b x : k < p -> k < q -> b <= Nat.max p q -> low k p q b x -> Forall (fun i => i < 2 * p + 1 + 2 * (q - k)) x.
Proof.
  intros lt lt' le (j & e & pos & less & here). destruct (Nat.eqb_spec k 0) as [->|ne].
  - destruct here as (two & [[-> ->]|[-> ->]]); repeat (apply Forall_cons || apply Forall_nil); lia.
  - destruct here as (v & -> & _ & here). repeat (apply Forall_cons || apply Forall_nil). names; lia.
Qed.
Lemma top_bounded k p q x : k < p -> k < q -> top_cells k p q x -> Forall (fun i => i < 2 * p + 1 + 2 * (q - k)) x.
Proof.
  intros lt lt' here. unfold top_cells in here. destruct (Nat.eqb_spec k 0) as [->|ne].
  - destruct here as [[-> ->]|[-> ->]]; repeat (apply Forall_cons || apply Forall_nil); lia.
  - destruct here as (v & -> & (e & here) & _). repeat (apply Forall_cons || apply Forall_nil). names; lia.
Qed.
Ltac faces := repeat match goal with
  | |- context [face_name ?k ?p ?q ?s ?i] => let r := fresh "r" in let n := fresh "face" in
      pose proof (face_spec k p q s i ltac:(lia) ltac:(lia)) as n; cbn zeta in n; set (r := face_name k p q s i) in *; clearbody r end.

(* The top cells of the generic composite one step down give the two faces *)
Lemma top_image k p q (last : bool) w : k < first_face p q -> k < second_face p q -> p = S k \/ q = S k ->
  (exists x, top_cells k (first_face p q) (second_face p q) x /\ w = map (face_name k p q (if last then 1 else 0)) x) <-> surface last k p q w.
Proof.
  intros lt lt' thin. pose proof (face_cases k p q lt lt' thin) as cases. unfold top_cells, surface.
  destruct (Nat.eqb_spec k 0) as [->|ne].
  - split.
    + intros (x & [[one ->]|[one ->]] & ->); cbn [map]; destruct cases as [(c1 & c2 & c3 & c4 & c5)|(c1 & c2 & c3 & c4 & c5)]; try lia; [right|left|right|left]; (split; [assumption|]);
        faces; f_equal; [|f_equal| |f_equal| |f_equal| |f_equal]; destruct last; lia.
    + intros here. destruct cases as [(c1 & c2 & c3 & c4 & c5)|(c1 & c2 & c3 & c4 & c5)].
      * exists [2; 2 * first_face p q + 2 * Nat.max (first_face p q) (second_face p q)]. split; [right; split; [lia|reflexivity]|].
        destruct here as [[bad _]|[_ ->]]; [lia|]. cbn [map]. faces. f_equal; [|f_equal]; destruct last; lia.
      * exists [2 * Nat.max (first_face p q) (second_face p q); 2 * first_face p q + 2]. split; [left; split; [lia|reflexivity]|].
        destruct here as [[_ ->]|[bad _]]; [|lia]. cbn [map]. faces. f_equal; [|f_equal]; destruct last; lia.
  - split.
    + intros (x & (v & -> & (e & here) & _) & ->). cbn [map]. eexists. split; [reflexivity|]. unfold surviving, within in *.
      destruct cases as [(c1 & c2 & c3 & c4 & c5)|(c1 & c2 & c3 & c4 & c5)]; rewrite c3, c4 in *.
      * replace (Nat.max p (q - 1)) with (q - 1) in here by lia. replace (Nat.max p q - 1) with (q - 1) by lia. clear thin.
        assert (value : face_name k p q (if last then 1 else 0) v = 2 * p /\ q - 1 = p \/
          face_name k p q (if last then 1 else 0) v = right_variable k p (2 * (q - 1) + (if last then 1 else 0))).
        { destruct here as [[w ->]|[w ->]]; [left|right; rewrite !name_high by lia]; faces; destruct last; lia. }
        clear here. destruct value as [[-> eq]| ->]; [split; [exists 0; left; lia|]|split; [exists (if last then 1 else 0); right; split; [destruct last; lia|reflexivity]|]];
          rewrite !name_high by (destruct last; lia); destruct last; lia.
      * replace (Nat.max (p - 1) q) with (p - 1) in here by lia. replace (Nat.max p q - 1) with (p - 1) by lia. clear thin.
        assert (value : face_name k p q (if last then 1 else 0) v = 2 * (p - 1) + (if last then 1 else 0) \/
          face_name k p q (if last then 1 else 0) v = right_variable k p (2 * q) /\ p - 1 = q).
        { destruct here as [[w ->]|[w ->]]; [left|right; rewrite !name_high by lia]; faces; destruct last; lia. }
        clear here. destruct value as [->|[-> eq]]; [split; [exists (if last then 1 else 0); left; destruct last; lia|]|split; [exists 0; right; split; [lia|f_equal; lia]|]];
          rewrite !name_high by (destruct last; lia); destruct last; lia.
    + intros (v & -> & (e & here) & a & b). unfold surviving, within in *.
      destruct cases as [(c1 & c2 & c3 & c4 & c5)|(c1 & c2 & c3 & c4 & c5)]; rewrite c3, c4 in *.
      * replace (Nat.max p q - 1) with (q - 1) in * by lia. replace (Nat.max p (q - 1)) with (q - 1) by lia. clear thin.
        destruct here as [[w ->]|[w ->]].
        -- exists [2 * p]. split; [|cbn [map]; f_equal; faces; destruct last; lia]. eexists. split; [reflexivity|].
           split; [exists 0; left; lia|lia].
        -- exists [right_variable k p (2 * (q - 1))]. rewrite !name_high in * by lia. split; [|cbn [map]; f_equal; faces; destruct last; lia].
           eexists. split; [reflexivity|]. rewrite ?name_high by lia. split; [exists 0; right; rewrite name_high by lia; lia|lia].
      * replace (Nat.max p q - 1) with (p - 1) in * by lia. replace (Nat.max (p - 1) q) with (p - 1) by lia. clear thin.
        destruct here as [[w ->]|[w ->]].
        -- exists [2 * (p - 1)]. split; [|cbn [map]; f_equal; faces; destruct last; lia]. eexists. split; [reflexivity|].
           rewrite ?name_high by lia. split; [exists 0; left; lia|lia].
        -- exists [right_variable k (p - 1) (2 * q)]. rewrite !name_high in * by lia. split; [|cbn [map]; f_equal; faces; destruct last; lia].
           eexists. split; [reflexivity|]. rewrite ?name_high by lia. split; [exists 0; right; rewrite name_high by lia; lia|lia].
Qed.
(* The cells below the top are carried to themselves *)
Lemma face_first k p q s i : k < first_face p q -> k < second_face p q -> i < 2 * first_face p q \/ p < q /\ i = 2 * p -> face_name k p q s i = i.
Proof.
  intros lt lt' small. assert (p < q -> first_face p q = p) by (intros l; unfold first_face; now rewrite (proj2 (Nat.ltb_lt _ _) l)). faces. lia.
Qed.
Lemma face_second k p q s i : k < first_face p q -> k < second_face p q -> p = S k \/ q = S k -> i < 2 * second_face p q \/ q < p /\ i = 2 * q ->
  face_name k p q s (right_variable k (first_face p q) i) = right_variable k p i.
Proof.
  intros lt lt' thin small. pose proof (face_cases k p q lt lt' thin) as cases.
  destruct (Nat.lt_trichotomy i (2 * k)) as [less|[->|more]].
  - rewrite !name_low by lia. apply face_first; auto. lia.
  - rewrite !name_mid. apply face_first; auto. lia.
  - rewrite !name_high by lia. faces. lia.
Qed.
Lemma low_image k p q s w : k < first_face p q -> k < second_face p q -> p = S k \/ q = S k ->
  (exists x, low k (first_face p q) (second_face p q) (Nat.max p q - 1) x /\ w = map (face_name k p q s) x) <-> low k p q (Nat.max p q - 1) w.
Proof.
  intros lt lt' thin. pose proof (face_cases k p q lt lt' thin) as cases. unfold low. destruct (Nat.eqb_spec k 0) as [->|ne]; split.
  - intros (x & (j & e & pos & less & two & pr) & ->). exists j, e. repeat split; auto.
    assert (top : face_name 0 p q s (2 * first_face p q + 2) = 2 * p + 2 \/ p < q).
    { destruct cases as [c|c]; [now right|left]. faces. lia. }
    destruct pr as [[one ->]|[one ->]]; cbn [map]; [left|right]; (split; [lia|]).
    + rewrite face_first by (auto; lia). f_equal; f_equal; lia.
    + rewrite face_first by (auto; lia). f_equal. f_equal. replace (2 * first_face p q + (2 * j + e)) with (right_variable 0 (first_face p q) (2 * j + e)) by (rewrite name_high; lia).
      rewrite face_second by (auto; lia). rewrite name_high; lia.
  - intros (j & e & pos & less & two & pr).
    destruct pr as [[one ->]|[one ->]].
    + exists [2 * j + e; right_variable 0 (first_face p q) (2 * 1)]. split.
      * exists j, e. repeat split; auto. left. split; [lia|]. rewrite name_high by lia. do 2 f_equal; lia.
      * cbn [map]. rewrite face_first by (auto; lia). rewrite face_second by (auto; lia). rewrite name_high by lia. do 2 f_equal; lia.
    + exists [2; right_variable 0 (first_face p q) (2 * j + e)]. split.
      * exists j, e. repeat split; auto. right. split; [lia|]. rewrite name_high by lia. do 2 f_equal; lia.
      * cbn [map]. rewrite face_first by (auto; lia). rewrite face_second by (auto; lia). rewrite name_high by lia. do 2 f_equal; lia.
  - intros (x & (j & e & pos & less & v & -> & away & here) & ->). exists j, e. repeat split; auto. cbn [map]. eexists. split; [reflexivity|]. unfold within in *.
    destruct here as [[w ->]|[w ->]].
    + rewrite face_first by (auto; lia). split; [exact away|]. left. split; [lia|reflexivity].
    + rewrite face_second by (auto; lia). split; [|right; split; [lia|reflexivity]].
      destruct (Nat.lt_trichotomy (2 * j + e) (2 * k)) as [l|[m|h]]; [rewrite name_low; lia|rewrite m, name_mid in away; lia|rewrite name_high; lia].
  - intros (j & e & pos & less & v & -> & away & here). unfold within in *. destruct here as [[w ->]|[w ->]].
    + exists [2 * j + e]. split; [|cbn [map]; now rewrite face_first by (auto; lia)]. exists j, e. repeat split; auto. eexists. split; [reflexivity|]. split; [exact away|]. left. lia.
    + exists [right_variable k (first_face p q) (2 * j + e)]. split; [|cbn [map]; now rewrite face_second by (auto; lia)].
      exists j, e. repeat split; auto. eexists. split; [reflexivity|]. split; [|right; split; [lia|reflexivity]].
      destruct (Nat.lt_trichotomy (2 * j + e) (2 * k)) as [l|[m|h]]; [rewrite name_low; lia|rewrite m, name_mid in away; lia|rewrite name_high; lia].
Qed.

(* ** Degrees *)
Lemma globe_endpoints_at (G : Ctx) name n v : lookup G v = Some (globe (K := K) name (S n)) -> variable_endpoints G v = Some (name 0, name 1) /\ hom_degree G v = n.
Proof.
  intros here. unfold variable_endpoints, hom_degree. rewrite here, globe_endpoints, dim_globe. split; [reflexivity|lia].
Qed.
Definition shape k p q j e (w : tuple) := if Nat.eqb k 0 then within j (Nat.max p q) e /\ pair p q (2 * j + e) w
  else exists v, w = [v] /\ (within j p e /\ v = 2 * j + e \/ within j q e /\ v = right_variable k p (2 * j + e)).
Lemma shape_graded k p q j e w : k < p -> k < q -> p = S k \/ q = S k -> 1 <= j -> shape k p q j e w ->
  StrictComplex.composable (glued k p q) 0 (right_variable k p 1) w /\ degree (glued k p q) w = j - 1.
Proof.
  intros lt lt' thin pos here. destruct j as [|n]; [lia|]. clear pos. unfold shape in here.
  assert (first : forall m e, within (S m) p e -> variable_endpoints (glued k p q) (2 * S m + e) = Some (0, 1) /\ hom_degree (glued k p q) (2 * S m + e) = m).
  { intros m e' w'. apply (globe_endpoints_at (glued k p q) id m). now apply lookup_first. }
  assert (second : forall m e, within (S m) q e -> variable_endpoints (glued k p q) (right_variable k p (2 * S m + e)) = Some (right_variable k p 0, right_variable k p 1) /\
    hom_degree (glued k p q) (right_variable k p (2 * S m + e)) = m).
  { intros m e' w'. apply (globe_endpoints_at (glued k p q) (right_variable k p) m). apply lookup_second; [exact lt|lia|exact w']. }
  destruct (Nat.eqb_spec k 0) as [->|ne].
  - destruct here as (w' & [[one ->]|[one ->]]).
    + destruct (first n e) as [f d]; [unfold within in *; lia|]. destruct (second 0 0) as [f' d']; [unfold within; lia|].
      rewrite name_high in f', d' by lia. replace (2 * p + (2 * 1 + 0 - 2 * 0)) with (2 * p + 2) in * by lia.
      split; [|cbn [degree]; rewrite d, d'; lia]. exists 1. split; [exact f|]. exists (right_variable 0 p 1). split; [exact f'|reflexivity].
    + destruct (first 0 0) as [f d]; [unfold within; lia|]. destruct (second n e) as [f' d']; [unfold within in *; lia|].
      rewrite name_high in f', d' by lia. replace (2 * p + (2 * S n + e - 2 * 0)) with (2 * p + (2 * S n + e)) in * by lia.
      change (2 * 1 + 0) with 2 in *.
      split; [|cbn [degree]; rewrite d, d'; lia]. exists 1. split; [exact f|]. exists (right_variable 0 p 1). split; [exact f'|reflexivity].
  - rewrite name_low in second by lia. rewrite (name_low k p 1) in * by lia. destruct here as (v & -> & [[w' ->]|[w' ->]]).
    + destruct (first n e w') as [f d]. split; [exists 1; split; [exact f|reflexivity]|cbn [degree]; lia].
    + destruct (second n e w') as [f d]. split; [exists 1; split; [exact f|reflexivity]|cbn [degree]; lia].
Qed.
Lemma low_shape k p q b w : k < p -> k < q -> b <= Nat.max p q -> low k p q b w -> exists j e, 1 <= j /\ j < b /\ shape k p q j e w.
Proof.
  intros lt lt' le (j & e & pos & less & here). exists j, e. repeat split; auto. unfold shape. destruct (Nat.eqb k 0).
  - destruct here. split; [unfold within; lia|assumption].
  - destruct here as (v & -> & _ & here). eauto.
Qed.
Lemma surface_shape last k p q w : k < p -> k < q -> 2 <= Nat.max p q -> surface last k p q w -> exists e, shape k p q (Nat.max p q - 1) e w.
Proof.
  intros lt lt' big here. unfold surface in here. unfold shape. destruct (Nat.eqb k 0).
  - exists (if last then 1 else 0). split; [unfold within; destruct last; lia|exact here].
  - destruct here as (v & -> & (e & here) & _). eauto.
Qed.
(* A cell of the source that is not in the target *)
Lemma source_only k p q : k < p -> k < q -> p = S k \/ q = S k -> 2 <= Nat.max p q ->
  exists w, surface false k p q w /\ ~ surface true k p q w /\ ~ low k p q (Nat.max p q - 1) w.
Proof.
  intros lt lt' thin big. unfold surface, low, surviving, within. destruct (Nat.eqb_spec k 0) as [->|ne].
  - destruct (Nat.eq_dec q 1) as [->|nq].
    + exists [2 * (Nat.max p 1 - 1) + 0; 2 * p + 2]. split; [left; auto|]. split.
      * intros [[_ eq]|[bad _]]; [injection eq; lia|lia].
      * intros (j & e & pos & less & two & [[_ eq]|[bad _]]); [injection eq; lia|lia].
    + exists [2; 2 * p + (2 * (Nat.max p q - 1) + 0)]. split; [right; split; [lia|reflexivity]|]. split.
      * intros [[bad _]|[_ eq]]; [lia|injection eq; lia].
      * intros (j & e & pos & less & two & [[bad _]|[_ eq]]); [lia|injection eq; lia].
  - destruct (Nat.le_gt_cases q p) as [le|gt].
    + replace (Nat.max p q) with p in * by lia. exists [2 * (p - 1)]. split; [eexists; split; [reflexivity|]|split].
      * split; [exists 0; left; lia|]. split; [lia|]. rewrite name_high by lia. lia.
      * intros (v & eq & _ & a & _). injection eq as <-. lia.
      * intros (j & e & pos & less & v & eq & _ & here). injection eq as <-. destruct here as [|[w here]]; [lia|]. names; lia.
    + replace (Nat.max p q) with q in * by lia. exists [right_variable k p (2 * (q - 1))]. split; [eexists; split; [reflexivity|]|split].
      * split; [exists 0; right; split; [lia|f_equal; lia]|]. rewrite !name_high by lia. lia.
      * intros (v & eq & _ & _ & b). injection eq as <-. apply b. split; [lia|f_equal; lia].
      * intros (j & e & pos & less & v & eq & _ & here). injection eq as <-. rewrite name_high in here by lia. destruct here as [|[w here]]; [lia|]. names; lia.
Qed.

(* ** The induction *)
Lemma endpoints_subst (A : Ty) f a b : endpoints A = Some (a, b) -> endpoints (subst_ty A f) = Some (subst_tm K a f, subst_tm K b f).
Proof.
  induction A as [|B IH t u]; [discriminate|]. destruct B as [|C c d]; [intros eq; injection eq as <- <-; reflexivity|]. intros eq. exact (IH eq).
Qed.
Lemma composite_ends fuel k p q : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel ->
  endpoints (composite_type (K := K) fuel k p q) = Some (var 0, var (right_variable k p 1)).
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q lt lt' thin enough; [lia|].
  destruct (composite_type_step (K := K) fuel k p q lt lt') as [(-> & -> & ->)|(low1 & low2 & ->)].
  - unfold stacked_type. destruct k as [|k]; [reflexivity|]. rewrite (name_low _ _ 1) by lia. exact (globe_endpoints id k).
  - pose proof (face_cases k p q low1 low2 thin) as cases. specialize (IH _ _ low1 low2 ltac:(lia) ltac:(lia)).
    unfold faces_type. set (A := composite_type (K := K) fuel k (first_face p q) (second_face p q)) in *.
    destruct A as [|B t u] eqn:shapeA; [discriminate|]. rewrite <- shapeA in *. clear shapeA.
    assert (sub : endpoints (subst_ty A (face_sub k p q 0)) = Some (var 0, var (right_variable k p 1))).
    { rewrite (endpoints_subst _ _ _ _ IH). cbn [subst_tm].
      assert (1 < 2 * second_face p q) by lia. assert (right_variable k (first_face p q) 1 < 2 * first_face p q + 1 + 2 * (second_face p q - k)) by (names; lia).
      rewrite !face_values by (auto; lia). rewrite face_second by (auto; lia). now rewrite face_first by (auto; lia). }
    destruct (subst_ty A (face_sub k p q 0)) eqn:shape'; [discriminate|exact sub].
Qed.
Lemma composite_sided fuel k p q A t u : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> 2 <= Nat.max p q ->
  composite_type fuel k p q = arr A t u ->
  (forall w, In w (type_support A) <-> low k p q (Nat.max p q - 1) w) ->
  (forall w, In w (top_support t) <-> surface false k p q w) -> (forall w, In w (top_support u) <-> surface true k p q w) ->
  total_case (glued k p q) A (term_support t A) (term_support u A) = true.
Proof.
  intros lt lt' thin enough big eq sa st su. pose proof (dim_composite (K := K) fuel k p q lt lt' enough) as dA. rewrite eq in dA. cbn [dim] in dA.
  pose proof (composite_ends fuel k p q lt lt' thin enough) as ends. rewrite eq in ends.
  assert (all : forall s w, (surface s k p q w \/ low k p q (Nat.max p q - 1) w) <-> In w (GrayBasis.boundary s (homs (glued k p q))))
    by (intros s w; rewrite boundary_at by assumption; tauto).
  apply (conclude (glued k p q) A t u (Nat.max p q - 1)).
  - rewrite glued_tensor by assumption. lia.
  - lia.
  - destruct A as [|C a b]; [cbn in dA; lia|]. unfold ends_ok. change (endpoints (arr C a b)) with (endpoints (arr (arr C a b) t u)). rewrite ends. cbn zeta. rewrite glued_objects by exact lt.
    destruct (Nat.eqb_spec k 0) as [->|ne]; [rewrite (proj2 (Nat.eqb_neq q 0)) by lia|]; cbn [hd last var_at Nat.eqb andb].
    + rewrite name_high by lia. apply Nat.eqb_eq. lia.
    + rewrite name_low by lia. reflexivity.
  - intros w. unfold term_support. rewrite in_app_iff, st, sa. apply all.
  - intros w. unfold term_support. rewrite in_app_iff, su, sa. apply all.
Qed.

Lemma globe_support n w : In w (type_support (globe (K := K) id n)) <-> exists j e, 1 <= j /\ j < n /\ e < 2 /\ w = [2 * j + e].
Proof.
  induction n as [|n IH]; [split; [contradiction|intros (j & e & pos & bad & _); lia]|].
  destruct n as [|n]; [split; [contradiction|intros (j & e & pos & bad & _); lia]|].
  assert (step : type_support (globe (K := K) id (S (S n))) = type_support (globe (K := K) id (S n)) ++ [[2 * S n]] ++ [[2 * S n + 1]]) by reflexivity.
  rewrite step, !in_app_iff, IH. cbn [In]. split.
  - intros [(j & e & pos & less & two & ->)|[[<-|[]]|[<-|[]]]]; [exists j, e|exists (S n), 0|exists (S n), 1]; repeat split; try lia. now rewrite Nat.add_0_r.
  - intros (j & e & pos & less & two & ->). destruct (Nat.eq_dec j (S n)) as [->|]; [|left; exists j, e; repeat split; auto; lia].
    right. destruct e as [|[|e]]; [left; left; now rewrite Nat.add_0_r|right; left; reflexivity|lia].
Qed.
(* The composites with fuel below [fuel] pass the side condition *)
Definition sides_below fuel k := forall fuel' p q (A : Ty) (t u : Tm), fuel' < fuel -> k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel' ->
  composite_type fuel' k p q = arr A t u -> gray_side (glued k p q) A t u = true.
Lemma composite_cells fuel k p q (A : Ty) (t u : Tm) : sides_below fuel k -> k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel ->
  composite_type fuel k p q = arr A t u -> cell_term (glued k p q) t A /\ cell_term (glued k p q) u A.
Proof.
  intros below lt lt' thin enough eq.
  pose proof (generic_typed_below gray_side pasting is_type is_term is_map (fun G p => p) model_arr model_var model_coh (fun G _ => model_nil G) model_snoc fuel k p q below lt lt' thin enough) as h.
  rewrite eq in h. destruct h as [(_ & _ & ct) (_ & _ & cu)]. now split.
Qed.
Lemma composite_one fuel k p q (A : Ty) (t u : Tm) : sides_below fuel k -> k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> composite_type fuel k p q = arr A t u ->
  (2 <= Nat.max p q -> total_case (glued k p q) A (term_support t A) (term_support u A) = true) ->
  exists c, only_cell (glued k p q) A t u (top_support t) (top_support u) = Some c /\ bag_eq c (top_chain (homs (glued k p q))).
Proof.
  intros below lt lt' thin enough eq total. destruct (composite_cells fuel k p q A t u below lt lt' thin enough eq) as [ct cu].
  apply total_only; [now apply glued_pasting|exact ct|exact cu|]. pose proof (dim_composite (K := K) fuel k p q lt lt' enough) as d. rewrite eq in d. cbn [dim] in d.
  destruct A as [|C a b]; [|apply total; cbn [dim] in d; lia].
  assert (k = 0 /\ p = 1 /\ q = 1) as (-> & -> & ->) by (cbn [dim] in d; lia). destruct fuel as [|fuel]; [lia|]. injection eq as <- <-. repeat split; reflexivity.
Qed.
Lemma composite_supports fuel k p q (A : Ty) (t u : Tm) : sides_below fuel k -> k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> 2 <= Nat.max p q ->
  composite_type fuel k p q = arr A t u ->
  (forall w, In w (type_support A) <-> low k p q (Nat.max p q - 1) w) /\
  (forall w, In w (top_support t) <-> surface false k p q w) /\ (forall w, In w (top_support u) <-> surface true k p q w).
Proof.
  revert p q A t u. induction fuel as [|fuel IH]; intros p q A t u sides lt lt' thin enough big eq; [lia|].
  assert (sides' : sides_below fuel k) by (intros fuel' p' q' A' t' u' less; now apply sides, Nat.lt_lt_succ_r).
  destruct (composite_type_step (K := K) fuel k p q lt lt') as [(-> & -> & step)|(low1 & low2 & step)]; rewrite step in eq; clear step.
  - unfold stacked_type in eq. injection eq as <- <- <-. rewrite Nat.max_id. replace (S k - 1) with k by lia.
    unfold low, surface, surviving. rewrite Nat.max_id. replace (S k - 1) with k by lia. rewrite (proj2 (Nat.eqb_neq k 0)) by lia.
    rewrite !(name_high k (S k) (2 * k + 1)) by lia. unfold within. split; [|split]; intros w.
    + rewrite globe_support. split.
      * intros (j & e & pos & less & two & ->). exists j, e. repeat split; auto. eexists. split; [reflexivity|]. split; [lia|]. left. lia.
      * intros (j & e & pos & less & v & -> & away & [[w' ->]|[w' ->]]); exists j, e; repeat split; try lia. now rewrite name_low by lia.
    + split.
      * intros here. assert (w = [2 * k]) as -> by (destruct here as [<-|[]]; reflexivity).
        eexists. split; [reflexivity|]. split; [exists 0; left; lia|]. lia.
      * intros (v & -> & (e & here) & a & b). left. cut (v = 2 * k); [intros ->; reflexivity|]. destruct here as [[w ->]|[w ->]]; [lia|]. destruct e as [|[|e]]; [|rewrite name_high in * by lia; lia|lia].
        rewrite (Nat.add_0_r (2 * k)), name_mid in *. lia.
    + split.
      * intros here. assert (w = [right_variable k (S k) (2 * k + 1)]) as -> by (destruct here as [<-|[]]; reflexivity).
        eexists. split; [reflexivity|]. rewrite (Nat.add_0_r (2 * k)), name_mid. split; [exists 1; right; split; [lia|reflexivity]|]. rewrite name_high by lia. lia.
      * intros (v & -> & (e & here) & a & b). left. cut (v = right_variable k (S k) (2 * k + 1)); [intros ->; reflexivity|]. rewrite (Nat.add_0_r (2 * k)), name_mid in *. destruct here as [[w ->]|[w ->]]; [lia|].
        destruct e as [|[|e]]; [rewrite (Nat.add_0_r (2 * k)), name_mid in *; lia|rewrite name_high by lia; lia|lia].
  - pose proof (face_cases k p q low1 low2 thin) as cases. unfold faces_type in eq.
    pose proof (composite_scoped (K := K) fuel k _ _ low1 low2) as scoped.
    pose proof (dim_composite (K := K) fuel k _ _ low1 low2 ltac:(lia)) as dA.
    destruct (composite_type (K := K) fuel k (first_face p q) (second_face p q)) as [|B t' u'] eqn:inner; [cbn in dA; lia|].
    assert (less : Nat.max (first_face p q) (second_face p q) = Nat.max p q - 1) by lia.
    assert (thin' : first_face p q = S k \/ second_face p q = S k) by lia.
    assert (tops : (forall w, In w (type_support (arr B t' u')) <-> low k (first_face p q) (second_face p q) (Nat.max p q - 1) w) /\
      forall s w, In w (top_support (coh (glued k (first_face p q) (second_face p q)) (arr B t' u') s)) <->
        In w (image_support (sub_tops s) (top_chain (homs (glued k (first_face p q) (second_face p q)))))).
    { assert (parts : (forall w, In w (type_support (arr B t' u')) <-> low k (first_face p q) (second_face p q) (Nat.max p q - 1) w) /\
        (2 <= Nat.max (first_face p q) (second_face p q) -> total_case (glued k (first_face p q) (second_face p q)) B (term_support t' B) (term_support u' B) = true)).
      { destruct B as [|C a b].
        - cbn [dim] in dA. split; [|lia]. intros w. split; [contradiction|]. intros (j & e & pos & bad & _). lia.
        - cbn [dim] in dA. destruct (IH _ _ _ _ _ sides' low1 low2 thin' ltac:(lia) ltac:(lia) inner) as (sa & st & su). split.
          + intros w. change (type_support (arr (arr C a b) t' u')) with (type_support (arr C a b) ++ top_support t' ++ top_support u').
            rewrite !in_app_iff, sa, st, su, <- less. symmetry. apply low_step; auto; lia.
          + intros _. exact (composite_sided fuel k _ _ _ _ _ low1 low2 thin' ltac:(lia) ltac:(lia) inner sa st su). }
      destruct parts as [types total]. split; [exact types|]. destruct (composite_one fuel k _ _ _ _ _ sides' low1 low2 thin' ltac:(lia) inner total) as (c & e & h).
      intros s w. rewrite (coh_value _ _ _ _ s c e). unfold image_support. rewrite !in_flat_map. split; intros (x & here & i); exists x; (split; [|exact i]); [exact (Permutation_in _ h here)|exact (Permutation_in _ (Permutation_sym h) here)]. }
    destruct tops as [types tops]. injection eq as <- <- <-.
    assert (faces : forall (last : bool) w, In w (top_support (coh (glued k (first_face p q) (second_face p q)) (arr B t' u') (face_sub k p q (if last then 1 else 0)))) <-> surface last k p q w).
    { intros last w. rewrite tops. rewrite (image_rename_in _ (face_name k p q (if last then 1 else 0)) _ (2 * first_face p q + 1 + 2 * (second_face p q - k))).
      - rewrite <- top_image by assumption. split; intros (x & here & ->); exists x; (split; [|reflexivity]); now apply (top_at).
      - intros i small. apply face_values; auto. destruct last; lia.
      - rewrite face_sub_len by (assumption || lia). lia.
      - intros x here. apply (top_at) in here; auto. now apply top_bounded in here. }
    split; [|split; [exact (faces false)|exact (faces true)]].
    intros w. change (arr (subst_ty B (face_sub k p q 0)) (subst_tm K t' (face_sub k p q 0)) (subst_tm K u' (face_sub k p q 0))) with (subst_ty (arr B t' u') (face_sub k p q 0)).
    rewrite type_support_subst_in by (rewrite face_sub_len by (assumption || lia); exact scoped).
    rewrite (image_rename_in _ (face_name k p q 0) _ (2 * first_face p q + 1 + 2 * (second_face p q - k))).
    + rewrite <- (low_image k p q 0) by assumption. split; intros (x & here & ->); exists x; (split; [|reflexivity]); now apply types.
    + intros i small. apply face_values; auto; lia.
    + rewrite face_sub_len by (assumption || lia). lia.
    + intros x here. apply types, low_bounded in here; auto. lia.
Qed.

Lemma composite_total fuel k p q A t u : sides_below fuel k -> k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> composite_type fuel k p q = arr A t u -> 2 <= Nat.max p q ->
  total_case (glued k p q) A (term_support t A) (term_support u A) = true.
Proof.
  intros below lt lt' thin enough eq big. destruct (composite_supports fuel k p q A t u below lt lt' thin enough big eq) as (sa & st & su).
  exact (composite_sided fuel k p q A t u lt lt' thin enough big eq sa st su).
Qed.
Lemma sides_all fuel k : sides_below fuel k.
Proof.
  induction fuel as [|fuel IH]; intros fuel' p q A t u less lt lt' thin enough eq; [lia|].
  assert (below : sides_below fuel' k) by (intros f p' q' A' t' u' h; apply IH; lia).
  destruct (composite_one fuel' k p q A t u below lt lt' thin enough eq (composite_total fuel' k p q A t u below lt lt' thin enough eq)) as (c & e & _).
  unfold gray_side, gray_operation. now rewrite e.
Qed.
Theorem composite_side fuel k p q A t u : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel ->
  composite_type fuel k p q = arr A t u -> gray_side (glued k p q) A t u = true.
Proof. exact (sides_all (S fuel) k fuel p q A t u (Nat.lt_succ_diag_r fuel)). Qed.
(* The cell is the total one *)
Theorem composite_value fuel k p q (A : Ty) (t u : Tm) : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> composite_type fuel k p q = arr A t u ->
  exists c, only_cell (glued k p q) A t u (top_support t) (top_support u) = Some c /\ bag_eq c (top_chain (homs (glued k p q))).
Proof.
  intros lt lt' thin enough eq. pose proof (sides_all fuel k) as below. exact (composite_one fuel k p q A t u below lt lt' thin enough eq (composite_total fuel k p q A t u below lt lt' thin enough eq)).
Qed.
End Side.
