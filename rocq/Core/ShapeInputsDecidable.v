(* The rows of shapes with inputs beside them (Core/ShapeInputs.v) fall in the rank of
   Core/RuleDecidable.v.

   A row at k writes the disk ⟦Dᵏ⟧ and its generic cells, whose rank grows with the length
   and the dimension of the globe of dimension k ([disk_low]); restrictions and moves, which
   nest one coherence for each level below k ([tree_low], [levels_low]); and the heads of
   the same shape before it: the lift, then its cells in their order, then (unit), then
   (unit-β). So a head counts k and its place in this order ([sh_weight]), and nothing of
   its index beyond what every head counts. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs Core.CheckerComplete Core.RuleDecidable Core.MultimapDecidable Core.StructuresDecidable.
Import ListNotations.

Definition disk_bound (cap k : nat) : nat := 2 * cap + 30 * k + 60.
Definition sh_bonus (b : sh_name) : nat := match b with sh_unit_beta _ _ _ => 1 | _ => 0 end.
Definition sh_weight (cap : nat) (b : sh_name) : nat := match b with
  | sh_lift k _ _ => disk_bound cap k | sh_cell k _ _ e => disk_bound cap k + 1 + e
  | sh_unit k _ _ | sh_unit_beta k _ _ => disk_bound cap k + 2 * k + 3 end.

Section Shape.
Context {K : Type} (st : st_name -> K) (mm : mm_name -> K) (cell : coh_name -> K) (sh : sh_name -> K).
Context (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Hypothesis some_cap : 1 <= cap.
Hypothesis plain_low : bonus (cell plain_name) = 0.
Hypothesis con_flat : bonus (cell (con_name false)) = 0.
Hypothesis light : forall c ix a b, weight (cell c) ix a b = 0.
Hypothesis flat : forall n, bonus (mm (mm_list n)) = 0.
Hypothesis flat_nil : bonus (mm mm_nil) = 0.
Hypothesis light_mm : forall m ix a b, weight (mm m) ix a b = 0.
Hypothesis st_bon : forall b, bonus (st b) = st_bonus b.
Hypothesis st_wei : forall b ix x y, weight (st b) ix x y = st_weight cap b ix x y.
Hypothesis sh_bon : forall b, bonus (sh b) = sh_bonus b.
Hypothesis sh_wei : forall b ix x y, weight (sh b) ix x y = sh_weight cap b.
Local Abbreviation tm := (h_tm bonus cap weight). Local Abbreviation ty := (h_ty bonus cap weight).
Local Abbreviation cx_ := (h_ctx bonus cap weight). Local Abbreviation su := (h_sub bonus cap weight).
Local Abbreviation rk := (rank bonus cap weight).
Local Notation below n := (Forall (fun t => tm t <= n)).
Local Notation low := (low_list bonus cap weight).

(* Bounds of Core/StructuresDecidable.v, at these heads *)
Let sub_fold := sub_fold cell bonus cap weight plain_low con_flat.
Let cx_low := cx_low cell bonus cap weight plain_low con_flat.
Let cx_dims := cx_dims cell bonus plain_low con_flat.
Let in_pairs {X} := @in_pairs K cell bonus plain_low con_flat X.
Let pairs_len {X} := @pairs_len K cell bonus plain_low con_flat X.
Let cx_len := cx_len cell bonus plain_low con_flat.
Let below_vars := below_vars bonus cap weight. Let below_app := below_app bonus cap weight. Let below_nth := below_nth bonus cap weight.
Let subst_ty_low := subst_ty_low cell bonus cap weight plain_low con_flat.

Lemma arrg_h A t u g : ty (arrg A t u g) = Nat.max (ty A) (Nat.max (tm t) (tm u)). Proof. reflexivity. Qed.
Lemma eqv_h A t u : ty (eqv A t u) = Nat.max (ty A) (Nat.max (tm t) (tm u)). Proof. reflexivity. Qed.
Lemma var_h i : tm (var i) = 0. Proof. reflexivity. Qed.
Lemma former_h k ix s : tm (former k ix s) = Nat.max (rk k ix) (su s). Proof. reflexivity. Qed.
Lemma d_ctx_h D l d : h_data bonus cap weight (d_ctx D l d) = Nat.max (cx_ D) (h_data bonus cap weight d). Proof. reflexivity. Qed.
Lemma d_ty_h C : h_data bonus cap weight (d_ty C d_nil) = Nat.max (ty C) 0. Proof. reflexivity. Qed.
Lemma ext_h G A : cx_ (extend G A) = Nat.max (cx_ G) (ty A). Proof. reflexivity. Qed.
Lemma subx_h s t : su (sub_extend s t) = Nat.max (su s) (tm t). Proof. reflexivity. Qed.
Lemma sl_low n ts : below n ts -> su (sl ts) <= n.
Proof. intros a. apply sub_fold; [apply Nat.le_0_l|exact a]. Qed.
Lemma coh_low D A s n : calm_ctx bonus cap weight D -> cx_ D <= n -> ty A <= n -> cap + dims D <= n -> tm (coh_ cell D A s) <= Nat.max (S n) (su s).
Proof.
  intros q a b d. apply (h_coherence cell bonus cap weight plain_low light); auto.
  intros B u qB l1 l2 l3. pose proof (refl_height cell bonus cap weight plain_low light B u qB). lia.
Qed.

(* A type that stays calm with one more cell in the gap g over it *)
Definition still (g : nat) (A : Ty K) : Prop := calm bonus cap weight A /\ match g with S (S _) => Forall low (mid_srcs_at true A) | _ => True end.
Lemma still_arr g A t u : A <> star -> still g A -> still g (arrg A t u g).
Proof. intros n [a b]. destruct A as [|B x y g0|B x y]; [contradiction|..]; destruct g as [|[|g]]; split; auto; exact b. Qed.
Lemma hom_h vs z : ty (hom mm vs z) <= 1.
Proof. exact (h_hom mm bonus cap weight flat flat_nil light_mm vs z). Qed.
Lemma hom_still g vs z : (forall g', g = S (S g') -> 2 <= length vs) -> still g (hom mm vs z).
Proof.
  intros wide. split; [constructor|]. destruct g as [|[|g]]; auto. specialize (wide g eq_refl). constructor; [|constructor].
  destruct vs as [|v [|w vs]]; cbn [length] in wide; [lia|lia|]. unfold objlist, low_list, rank. rewrite flat, light_mm. cbn. lia.
Qed.
Lemma calm_cx (As : list (Ty K)) : Forall (calm bonus cap weight) As -> calm_ctx bonus cap weight (cx As).
Proof.
  unfold cx. enough (e : forall G, calm_ctx bonus cap weight G -> Forall (calm bonus cap weight) As -> calm_ctx bonus cap weight (fold_left extend As G)) by (apply e; intros x A; discriminate).
  induction As as [|A As IH]; intros G l a; [exact l|]. inversion a; subst. apply IH; [|assumption]. now apply calm_extend.
Qed.

(* What an entry of a context here satisfies: height, dimension, calm *)
Definition fits n m (A : Ty K) : Prop := ty A <= n /\ dim A <= m /\ calm bonus cap weight A.
Lemma fits_more n m n' m' A : n <= n' -> m <= m' -> fits n m A -> fits n' m' A.
Proof. intros a b (x & y & z). repeat split; [lia|lia|exact z]. Qed.
Lemma fits_cx n m (As : list (Ty K)) : Forall (fits n m) As -> cx_ (cx As) <= n /\ dims (cx As) <= m /\ calm_ctx bonus cap weight (cx As).
Proof.
  intros a. split; [|split]; [apply cx_low|apply cx_dims|apply calm_cx]; revert a; apply Forall_impl; now intros A (? & ? & ?).
Qed.
Lemma stars_fit n m j : Forall (fits n m) (repeat (@star K) j).
Proof. apply Forall_forall. intros A i. apply repeat_spec in i as ->. repeat split; [apply Nat.le_0_l|apply Nat.le_0_l|constructor]. Qed.

(* Globes *)
Lemma gty_low P g b i : P <> star -> still g P -> gty P g b i <> star /\ still g (gty P g b i) /\ ty (gty P g b i) = ty P /\ dim (gty P g b i) = i + dim P.
Proof.
  intros n s. induction i as [|i (a & q & h & d)]; [auto|]. cbn [gty]. split; [discriminate|]. split; [now apply still_arr|].
  split; [rewrite arrg_h, !var_h, h; lia|cbn [dim]; lia].
Qed.
Lemma globe_low P g b l : P <> star -> still g P -> Forall (fits (ty P) (l + dim P)) (globe P g b l).
Proof.
  intros n s. unfold globe. apply Forall_app.
  assert (one : forall i, i <= l -> fits (ty P) (l + dim P) (gty P g b i)).
  { intros i le. destruct (gty_low P g b i n s) as (_ & q & h & d). repeat split; [lia|lia|exact (proj1 q)]. }
  split; [apply in_pairs; intros j lt; apply one; lia|constructor; [apply one; lia|constructor]].
Qed.
Lemma globe_len (P : Ty K) g b l : length (globe P g b l) = S (2 * l).
Proof. unfold globe. rewrite length_app, pairs_len. cbn [length]. lia. Qed.

(* The disks and their generic cells *)
Lemma disk_sig_low k : cx_ (disk_sig mm k) <= 1 /\ dims (disk_sig mm k) <= S k /\ len (disk_sig mm k) = 2 * k + 2.
Proof.
  unfold disk_sig. assert (a : Forall (fits 1 (S k)) ([star] ++ globe (hom mm [] 0) 0 1 k)).
  { apply Forall_app. split; [exact (stars_fit 1 (S k) 1)|]. pose proof (globe_low (hom mm [] 0) 0 1 k ltac:(discriminate) ltac:(now apply hom_still)) as g.
    revert g. apply Forall_impl. intros A. apply fits_more; [apply hom_h|cbn [hom dim]; lia]. }
  apply fits_cx in a as (x & y & _). split; [exact x|]. split; [exact y|]. rewrite cx_len, length_app, globe_len. cbn [length]. lia.
Qed.
Lemma disk_low k kind j : (kind = s_form /\ j = 0 \/ kind = s_gen /\ j <= 2 * k + 1) -> tm (former (st (mk_st kind true 0 j)) (d_ctx (disk_sig mm k) [] d_nil) sub_empty) <= disk_bound cap k.
Proof.
  intros c. rewrite former_h. destruct (disk_sig_low k) as (a & b & l).
  rewrite (head_rank st cell bonus cap weight plain_low con_flat st_bon st_wei) by (destruct c as [[-> _]|[-> _]]; reflexivity). unfold top. rewrite d_ctx_h. change (su sub_empty) with 0. change (h_data bonus cap weight d_nil) with 0. cbn [spread tallest].
  unfold disk_bound. destruct c as [[-> ->]|[-> lt]]; cbn [st_position s_kind s_i]; lia.
Qed.
Lemma disk_h k : tm (disk st mm k) <= disk_bound cap k. Proof. apply disk_low. auto. Qed.
Lemma dgen_h k j : j <= 2 * k + 1 -> tm (dgen st mm k j) <= disk_bound cap k. Proof. intros l. apply disk_low. auto. Qed.

(* Restrictions *)
Lemma tree_ctx_low a c l : cx_ (tree_ctx mm a c l) <= 1 /\ dims (tree_ctx mm a c l) <= S l /\ calm_ctx bonus cap weight (tree_ctx mm a c l).
Proof.
  unfold tree_ctx. apply fits_cx, Forall_app. split; [apply stars_fit|]. apply Forall_app. split.
  - constructor; [|constructor]. split; [apply hom_h|]. split; [cbn [hom dim]; lia|constructor].
  - pose proof (globe_low (hom mm [] a) 0 (a + c + 3) l ltac:(discriminate) ltac:(now apply hom_still)) as g.
    revert g. apply Forall_impl. intros A. apply fits_more; [apply hom_h|cbn [hom dim]; lia].
Qed.
Lemma tree_low a c l : ty (tree_ty mm cell a c l) <= cap + S l.
Proof.
  induction l as [|l IH]; [cbn [tree_ty]; pose proof (hom_h (t_objs a c) (a + c + 1)); unfold restr_ty; lia|]. cbn [tree_ty].
  destruct (tree_ctx_low a c l) as (x & y & z).
  assert (args : forall side, su (sl (map (@var K) (seq 0 (a + c + 3) ++ sub_globe (a + c + 3) l side))) <= 0) by (intros side; apply sl_low, below_vars).
  assert (one : forall side, tm (coh_ cell (tree_ctx mm a c l) (tree_ty mm cell a c l) (sl (map var (seq 0 (a + c + 3) ++ sub_globe (a + c + 3) l side)))) <= cap + S (S l)).
  { intros side. specialize (args side). eapply Nat.le_trans; [apply (coh_low _ _ _ (cap + S l)); [exact z|lia|exact IH|lia]|]. lia. }
  rewrite arrg_h. repeat apply Nat.max_lub; [|apply one|apply one]. apply subst_ty_low; [lia|]. specialize (args false). lia.
Qed.
Lemma lvl_le k e : lvl k e <= k. Proof. unfold lvl. lia. Qed.
Lemma outer_low a c D n : tm D <= n -> below n (outer_objs a c D).
Proof. intros l. unfold outer_objs. repeat apply below_app; [apply below_vars|now repeat constructor|apply below_vars]. Qed.
Lemma restr_low a c k f e n : disk_bound cap k <= n -> e <= 2 * k -> tm f <= n -> tm (restr st mm cell a c k f e) <= n.
Proof.
  intros big le lf. unfold restr. pose proof (lvl_le k e) as lv. destruct (tree_ctx_low a c (lvl k e)) as (x & y & z). pose proof (tree_low a c (lvl k e)) as t. pose proof (disk_h k) as dk.
  eapply Nat.le_trans; [apply (coh_low _ _ _ (cap + S (lvl k e))); [exact z|lia|exact t|lia]|]. apply Nat.max_lub; [unfold disk_bound in big; lia|].
  apply sl_low, below_app; [apply outer_low; lia|]. apply below_app; [repeat constructor; [apply Nat.le_0_l|exact lf]|].
  unfold gens_at. apply Forall_map, Forall_forall. intros j i. eapply Nat.le_trans; [apply dgen_h|exact big].
  apply in_app_or in i as [i|[<-|[]]]; [apply in_seq in i|]; lia.
Qed.

(* Moves. [levels] at l has the types of the levels below l; level l is over the first two
   types of level l - 1. *)
Section Move.
Context (n g : nat).
Hypothesis wide : forall g', g = S (S g') -> 2 <= n.
Definition ends_ok (l : nat) (L : list (Ty K)) : Prop := match l with 0 => True | S l' =>
  forall i, i <= 1 -> let A := nth (6 * l' + i) L star in A <> star /\ still g A /\ dim A = l end.
Definition built (l : nat) (L : list (Ty K)) : Prop := length L = 6 * l /\ Forall (fits (cap + S l) (S l)) L /\ ends_ok l L.
Lemma base_low : base_ty mm n <> star /\ still g (base_ty mm n) /\ ty (base_ty mm n) <= 1 /\ dim (base_ty mm n) = 1.
Proof. split; [discriminate|]. split; [apply hom_still; intros g' e; rewrite length_seq; eauto|]. split; [apply hom_h|reflexivity]. Qed.
Lemma ty_at_nth (L : list (Ty K)) l i : ty_at n L (S n + 6 * l + i) = nth (6 * l + i) L star.
Proof. unfold ty_at. f_equal. lia. Qed.
(* The type of a cell of level l between two entries of the level below *)
Lemma over_low L l i t u : built (S l) L -> i <= 1 -> let A := arrg (nth (6 * l + i) L star) (var t) (var u) g in
  A <> star /\ still g A /\ ty A <= cap + S (S l) /\ dim A = S (S l).
Proof.
  intros (_ & all & ends) le. destruct (ends i le) as (a & b & c). split; [discriminate|]. split; [now apply still_arr|].
  split; [|cbn [dim]; lia]. rewrite arrg_h, !var_h.
  destruct (nth_in_or_default (6 * l + i) L star) as [h | ->]; [|apply Nat.le_0_l]. rewrite Forall_forall in all. pose proof (proj1 (all _ h)). lia.
Qed.
Lemma mv_low L l s m : built (S l) L -> su s <= m -> cap + S (S (S l)) <= m -> tm (coh_ cell (mv_ctx n g L (S l)) (mv_ty n g L (S l)) s) <= m.
Proof.
  intros b hs big. pose proof b as (_ & all & _).
  unfold mv_ctx, mv_ty. replace (S l - 1) with l by lia.
  pose proof (ty_at_nth L l 0) as e0. pose proof (ty_at_nth L l 1) as e1. rewrite Nat.add_0_r in e0. rewrite e0, e1.
  destruct (over_low L l 0 (S n + 6 * l) (S n + 6 * l + 3) b ltac:(lia)) as (_ & q0 & h0 & d0).
  destruct (over_low L l 1 (S n + 6 * l + 1) (S n + 6 * l + 4) b ltac:(lia)) as (_ & _ & h1 & _).
  assert (f : Forall (fits (cap + S (S l)) (S (S l))) (repeat star (S n) ++ L ++ [arrg (nth (6 * l + 0) L star) (var (S n + 6 * l)) (var (S n + 6 * l + 3)) g])).
  { apply Forall_app. split; [apply stars_fit|]. apply Forall_app. split; [exact all|]. constructor; [|constructor]. split; [exact h0|]. split; [lia|exact (proj1 q0)]. }
  apply fits_cx in f as (x & y & z).
  eapply Nat.le_trans; [apply (coh_low _ _ _ (cap + S (S l))); [exact z|exact x|exact h1|lia]|]. lia.
Qed.
Lemma eqv_fits N m A t u : still g A -> ty A <= N -> dim A < m -> tm t <= N -> tm u <= N -> fits N m (eqv A t u).
Proof. intros [q _] a b c d. split; [rewrite eqv_h; lia|]. split; [cbn [dim]; lia|exact q]. Qed.
Lemma levels_low l : built l (levels mm cell n g l).
Proof.
  induction l as [|l IH]; [repeat constructor|]. cbn [levels]. set (L := levels mm cell n g l) in *.
  (* the six new types, given the two types T and T' and the moved ends *)
  assert (six : forall T T' u v x y z w, T <> star -> T' <> star -> still g T -> still g T' -> ty T <= cap + S (S l) -> ty T' <= cap + S (S l) -> dim T = S l -> dim T' = S l ->
    tm u <= cap + S (S l) -> tm v <= cap + S (S l) -> tm x <= cap + S (S l) -> tm y <= cap + S (S l) -> z = eqv T' u v -> w = eqv T' x y -> built (S l) (L ++ [T; T'; z; T; T'; w])).
  { intros T T' u v x y z w s1 s2 q1 q2 h1 h2 d1 d2 k1 k2 k3 k4 -> ->. destruct IH as (len_ & all & _). split; [rewrite length_app, len_; cbn [length]; lia|]. split.
    - apply Forall_app. split; [revert all; apply Forall_impl; intros A; apply fits_more; lia|].
      assert (f1 : fits (cap + S (S l)) (S (S l)) T) by (split; [exact h1|split; [lia|exact (proj1 q1)]]).
      assert (f2 : fits (cap + S (S l)) (S (S l)) T') by (split; [exact h2|split; [lia|exact (proj1 q2)]]).
      repeat (apply Forall_cons; [first [exact f1|exact f2|apply eqv_fits; auto; lia]|]); apply Forall_nil.
    - intros i le. cbn zeta. rewrite app_nth2 by lia. replace (6 * l + i - length L) with i by lia. destruct i as [|[|i]]; [cbn; auto|cbn; auto|lia]. }
  destruct l as [|l]; cbn [level].
  - destruct base_low as (a & b & c & d). eapply six; try exact a; try exact b; try reflexivity; try exact d; try (rewrite var_h); lia.
  - replace (S l - 1) with l by lia.
    pose proof (ty_at_nth L l 0) as e0. pose proof (ty_at_nth L l 1) as e1. rewrite Nat.add_0_r in e0. rewrite e0, e1.
    destruct (over_low L l 0 (S n + 6 * l) (S n + 6 * l + 3) IH ltac:(lia)) as (a0 & q0 & h0 & d0).
    destruct (over_low L l 1 (S n + 6 * l + 1) (S n + 6 * l + 4) IH ltac:(lia)) as (a1 & q1 & h1 & d1).
    assert (mv : forall t, tm t = 0 -> tm (coh_ cell (mv_ctx n g L (S l)) (mv_ty n g L (S l)) (sl (map var (seq 0 (S n + 6 * S l)) ++ [t]))) <= cap + S (S (S l))).
    { intros t e. apply mv_low; [exact IH| |lia]. apply sl_low, below_app; [apply below_vars|]. repeat constructor. lia. }
    eapply six; try exact a0; try exact a1; try assumption; try reflexivity; try (now apply mv); try (rewrite var_h); lia.
Qed.
Lemma move_low l args t m : 1 <= l -> cap + S (S l) <= m -> below m args -> tm t <= m -> tm (move_at mm cell n g l args t) <= m.
Proof.
  intros pos big a b. destruct l as [|l]; [lia|]. unfold move_at. apply mv_low; [apply levels_low| |exact big].
  apply sl_low, below_app; [exact a|now repeat constructor].
Qed.
End Move.

(* The rows *)
Lemma gap_wide a c g : gap_after (a + c) c = S (S g) -> 2 <= a + c.
Proof. unfold gap_after. destruct (Nat.eqb_spec c 0); [discriminate|]. destruct (Nat.eqb_spec c (a + c)); [discriminate|]. lia. Qed.
Lemma mty_low a c i : ty (gty (mty mm a c) (gap_after (a + c) c) (S (a + c)) i) <= 1.
Proof.
  change (mty mm a c) with (hom mm (seq 0 (a + c)) (a + c)).
  destruct (gty_low (hom mm (seq 0 (a + c)) (a + c)) (gap_after (a + c) c) (S (a + c)) i ltac:(discriminate)) as (_ & _ & -> & _); [|apply hom_h].
  apply hom_still. intros g e. rewrite length_seq. exact (gap_wide a c g e).
Qed.
Lemma mty_globe k a c n : 1 <= n -> Forall (fun A => ty A <= n) (globe (mty mm a c) (gap_after (a + c) c) (S (a + c)) k).
Proof.
  intros pos. unfold globe. apply Forall_app. split; [apply in_pairs; intros|constructor; [|constructor]];
    (eapply Nat.le_trans; [apply mty_low|exact pos]).
Qed.
Lemma stars_h n j : Forall (fun A => ty A <= n) (repeat (@star K) j).
Proof. apply Forall_forall. intros A i. apply repeat_spec in i as ->. apply Nat.le_0_l. Qed.
Lemma alpha_low k a c : cx_ (alpha_ctx mm k a c) <= 1.
Proof. unfold alpha_ctx. apply cx_low, Forall_app. split; [apply stars_h|now apply mty_globe]. Qed.
Lemma fmap_low k a c : ty (fmap st mm k a c) <= disk_bound cap k.
Proof.
  unfold fmap. rewrite arrg_h, var_h. change (ty star) with 0. enough (tm (XDY st mm a c k) <= disk_bound cap k) by lia.
  unfold XDY. assert (o : below (disk_bound cap k) (outer_objs a c (disk st mm k))) by (apply outer_low, disk_h).
  revert o. generalize (outer_objs a c (disk st mm k)). intros ts o. unfold lst.
  assert (one : 1 <= disk_bound cap k) by (unfold disk_bound; lia).
  destruct ts as [|t [|u ts]].
  - rewrite former_h. unfold rank. rewrite flat_nil, light_mm. cbn. lia.
  - now inversion o.
  - rewrite former_h. unfold rank. rewrite flat, light_mm. apply sl_low in o. cbn [h_data size]. lia.
Qed.
Lemma kappa_low k a c f e ks n : disk_bound cap k <= n -> e <= 2 * k -> tm f <= n -> below n ks -> ty (kappa_ty st mm cell k a c f e ks) <= n.
Proof.
  intros big le lf lk. assert (big' := big). unfold disk_bound in big'. unfold kappa_ty. pose proof (lvl_le k e) as lv.
  pose proof (mty_low a c (lvl k e)) as t. pose proof (restr_low a c k f e n big le lf) as r.
  destruct (lvl k e) as [|j] eqn:ej; [rewrite eqv_h, var_h; lia|].
  assert (rest : below n (flat_map (fun i => [restr st mm cell a c k f (2 * i); var (S (a + c) + 2 * i); nth (2 * i) ks (var 0);
    restr st mm cell a c k f (2 * i + 1); var (S (a + c) + 2 * i + 1); nth (2 * i + 1) ks (var 0)]) (seq 0 (S j)))).
  { apply Forall_flat_map, Forall_forall. intros i h. apply in_seq in h.
    repeat constructor; try (rewrite var_h; apply Nat.le_0_l); try (now apply below_nth); apply restr_low; auto; lia. }
  rewrite eqv_h, var_h. enough (mv : tm ((if Nat.eqb c 0 then move_at mm cell 1 0 (S j) ([XY mm a c; var (a + c)] ++ flat_map (fun i => [restr st mm cell a c k f (2 * i); var (S (a + c) + 2 * i); nth (2 * i) ks (var 0);
    restr st mm cell a c k f (2 * i + 1); var (S (a + c) + 2 * i + 1); nth (2 * i + 1) ks (var 0)]) (seq 0 (S j)))
    else move_at mm cell (a + c) (gap_after (a + c) c) (S j) (map var (seq 0 (S (a + c))) ++ flat_map (fun i => [restr st mm cell a c k f (2 * i); var (S (a + c) + 2 * i); nth (2 * i) ks (var 0);
    restr st mm cell a c k f (2 * i + 1); var (S (a + c) + 2 * i + 1); nth (2 * i + 1) ks (var 0)]) (seq 0 (S j)))) (restr st mm cell a c k f e)) <= n) by lia.
  destruct (Nat.eqb c 0); apply move_low; try exact r; try lia.
  - apply below_app; [|exact rest]. pose proof (h_objlist mm bonus cap weight flat flat_nil light_mm (seq 0 (a + c))). repeat constructor; [unfold XY; lia|apply Nat.le_0_l].
  - intros g. apply gap_wide.
  - apply below_app; [apply below_vars|exact rest].
Qed.

(* The ranks: the lift, its cells in their order, (unit), (unit-β) *)
Lemma sh_rank b ix : rk (sh b) ix = sh_bonus b + S (Nat.max (Nat.max (h_data bonus cap weight ix) (size cap ix)) (sh_weight cap b)).
Proof. unfold rank. now rewrite sh_bon, sh_wei. Qed.
Lemma lift_h k a c : tm (lift_tm mm sh k a c) <= S (disk_bound cap k).
Proof. unfold lift_tm. rewrite former_h, sh_rank, h_ids. cbn [h_data size sh_bonus sh_weight]. lia. Qed.
Lemma lcell_h k a c e : tm (lcell mm sh k a c e) <= disk_bound cap k + 2 + e.
Proof. unfold lcell. rewrite former_h, sh_rank, h_ids. cbn [h_data size sh_bonus sh_weight]. lia. Qed.
Lemma lcells_low k a c e n : disk_bound cap k + 1 + e <= n -> below n (map (lcell mm sh k a c) (seq 0 e)).
Proof. intros l. apply Forall_map, Forall_forall. intros i h. apply in_seq in h. pose proof (lcell_h k a c i). lia. Qed.
Lemma lift_sub_low k a c : su (lift_sub mm sh k a c) <= disk_bound cap k + 2 * k + 2.
Proof.
  unfold lift_sub. apply sl_low. repeat apply below_app; [apply below_vars|repeat constructor; pose proof (lift_h k a c); lia|apply lcells_low; unfold n_cells; lia].
Qed.
Lemma unit_ctx_low k a c : cx_ (unit_ctx st mm cell k a c) <= disk_bound cap k.
Proof.
  assert (one : 1 <= disk_bound cap k) by (unfold disk_bound; lia).
  unfold unit_ctx. apply cx_low. apply Forall_app. split; [apply stars_h|]. apply Forall_app. split; [now apply mty_globe|]. apply Forall_app. split; [constructor; [apply fmap_low|constructor]|].
  apply Forall_map, Forall_forall. intros e h. apply in_seq in h. unfold n_cells in h. apply kappa_low; [apply le_n|lia|apply Nat.le_0_l|].
  apply Forall_map, Forall_forall. intros. apply Nat.le_0_l.
Qed.
Theorem shapes_fall b ix r : sh_rows st mm cell sh b ix = Some r -> falls_at bonus cap weight (sh b) ix r.
Proof.
  destruct (high_is bonus cap weight) as (h1 & _ & h3 & _). unfold falls_at. rewrite h1, h3, sh_rank.
  destruct b as [k a c|k a c e|k a c|k a c]; destruct ix as [| |C [| | | |]| |]; cbn [sh_rows]; try discriminate.
  - intros [= <-]. cbn [arity result premises sh_weight sh_bonus h_data size]. pose proof (alpha_low k a c). pose proof (fmap_low k a c).
    assert (1 <= disk_bound cap k) by (unfold disk_bound; lia). repeat split; [lia|lia|constructor].
  - destruct (Nat.ltb_spec e (n_cells k)) as [lt|]; [|discriminate]. unfold n_cells in lt. intros [= <-]. cbn [arity result premises sh_weight sh_bonus h_data size].
    pose proof (alpha_low k a c). pose proof (kappa_low k a c (lift_tm mm sh k a c) e (map (lcell mm sh k a c) (seq 0 e)) (disk_bound cap k + 1 + e) ltac:(lia) ltac:(lia) ltac:(pose proof (lift_h k a c); lia) (lcells_low k a c e _ (le_n _))).
    repeat split; [lia|lia|constructor].
  - intros [= <-]. cbn [arity result premises]. rewrite d_ty_h. cbn [sh_weight sh_bonus size].
    pose proof (unit_ctx_low k a c) as u. pose proof (lift_sub_low k a c) as l. pose proof (proj1 (h_subst bonus cap weight) C (lift_sub mm sh k a c)) as s.
    split; [|split]; [rewrite ext_h; lia|lia|]. apply Forall_cons; [|apply Forall_nil]. unfold high_premise. rewrite h1, h3. lia.
  - intros [= <-]. cbn [arity result premises]. rewrite d_ty_h. cbn [sh_weight sh_bonus size].
    pose proof (unit_ctx_low k a c) as u. pose proof (alpha_low k a c) as z. pose proof (lift_sub_low k a c) as l. pose proof (proj1 (h_subst bonus cap weight) C (lift_sub mm sh k a c)) as s.
    assert (1 <= disk_bound cap k) by (unfold disk_bound; lia).
    split; [|split]; [rewrite ext_h; lia| |].
    + rewrite eqv_h, former_h, subx_h, !var_h, sh_rank, d_ty_h. cbn [sh_weight sh_bonus size]. lia.
    + apply Forall_cons; [|apply Forall_nil]. unfold high_premise. rewrite h1, h3. lia.
Qed.
End Shape.
