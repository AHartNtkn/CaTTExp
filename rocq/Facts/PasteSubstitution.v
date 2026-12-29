(* Substitution in paste and its naturality comparison. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import ConePartsSubstitution ConeSubstitution
  PullConeSubstitution SourceSubstitution StructureSourceSubstitution.
Import ListNotations.

Lemma subst_Lc f W U Y Z k t o c a h d :
  sub f (Lc W U Y Z k t o c a h d) =
    Lc (sub f W) (sub f U) (sub f Y) (sub f Z) (sub f k) (sub f t)
      (sub f o) (sub f c) (sub f a) (sub f h) (sub f d).
Proof. reflexivity. Qed.

Lemma subst_three f H x0 x1 x2 x3 l1 i l2 :
  sub f (three H x0 x1 x2 x3 l1 i l2) =
    three (sub_hom f H) (sub f x0) (sub f x1) (sub f x2) (sub f x3)
      (sub f l1) (sub f i) (sub f l2).
Proof. unfold three. rewrite subst_glue. reflexivity. Qed.

Lemma subst_mH f W Z : sub_hom f (mH W Z) = mH (sub f W) (sub f Z).
Proof. reflexivity. Qed.

Lemma subst_thenm f X Y Z p q :
  sub f (thenm X Y Z p q) = thenm (sub f X) (sub f Y) (sub f Z) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Lemma subst_identity f X : sub f (id_ob X) = id_ob (sub f X).
Proof. reflexivity. Qed.

Lemma sub_nth_inside f xs i :
  i < length xs -> sub f (nth i xs (var 0)) = nth i (sub_args f xs) (var 0).
Proof.
  intros bound. unfold sub_args.
  rewrite (nth_indep (map (sub f) xs) (var 0) (sub f (var 0))) by now rewrite length_map.
  symmetry. apply map_nth.
Qed.

Theorem paste_substitution f E X p σ e :
  length σ = 4 -> 6 <= length e ->
  sub f (paste E X p σ e) = paste (sub f E) (sub f X) (sub f p) (sub_args f σ) (sub_args f e).
Proof.
  intros σ_width e_width.
  pose proof (pull_part_at_substitution f E X X p (id_ob X) σ 1 σ_width ltac:(lia)) as first.
  pose proof (pull_part_at_substitution f E X X p (id_ob X) σ 2 σ_width ltac:(lia)) as second.
  rewrite subst_identity in first, second.
  unfold paste. cbn zeta.
  rewrite subst_three, subst_mH, !subst_thenm, !subst_identity, !subst_Lc.
  rewrite (carried_substitution _ _ _ first), (carried_substitution _ _ _ second).
  rewrite (drop_substitution _ _ _ first), (drop_substitution _ _ _ second).
  cbn [sub_args map].
  now rewrite !sub_nth_inside by lia.
Qed.

(* The naturality comparison in self-pull. *)

Lemma subst_hm f W X p q :
  sub_hom f (Hm W X p q) = Hm (sub f W) (sub f X) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Lemma subst_eqm f W X p q :
  sub_ty f (eqm W X p q) = eqm (sub f W) (sub f X) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Lemma subst_eqq f W X p q a b :
  sub_ty f (eqq W X p q a b) = eqq (sub f W) (sub f X) (sub f p) (sub f q) (sub f a) (sub f b).
Proof. reflexivity. Qed.

Local Lemma subst_l_one f W Y Z a o c h :
  sub f (L_one W Y Z a o c h) =
    L_one (sub f W) (sub f Y) (sub f Z) (sub f a) (sub f o) (sub f c) (sub f h).
Proof. reflexivity. Qed.

Lemma subst_unit_l f W X p :
  sub f (unit_l W X p) = unit_l (sub f W) (sub f X) (sub f p).
Proof. reflexivity. Qed.

Local Lemma subst_one_whisk f W X p q i :
  sub f (one_whisk W X p q i) = one_whisk (sub f W) (sub f X) (sub f p) (sub f q) (sub f i).
Proof. reflexivity. Qed.

Local Lemma subst_bound_variable f n i :
  i < n -> sub (up_sub n f) (var i) = var i.
Proof.
  intros inside. change (up_sub n f i = var i).
  unfold up_sub. now rewrite (Corelib.Init.Logic.proj2 (Nat.ltb_lt i n) inside).
Qed.

Local Lemma subst_args_append f xs ys :
  sub_args f (xs ++ ys) = sub_args f xs ++ sub_args f ys.
Proof. apply map_app. Qed.

(* The two projection units appearing as the two instances of the same
   local construction in nat_paste. *)
Local Definition projection_units W Y X x o (D : cone_part) args : tm * tm :=
  let c := carried_ D args in
  let La := Lc W W Y X (id_ob W) x o c x (carried_one D) (drop_ D args) in
  let Lb := Lc W W Y X (id_ob W) x o c x (carried_one D) (drop_val D) in
  let f := thenm W Y X x o in let H := Hm W X (thenm W W X (id_ob W) f) f in
  let F := Lc (wk 1 W) (wk 1 W) (wk 1 Y) (wk 1 X) (id_ob (wk 1 W)) (wk 1 x) (wk 1 o)
    (wk 1 c) (wk 1 x) (wk 1 (carried_one D)) (var 0) in
  (La, glue H [La; Lb; unit_l W X f]
     [(0, 1, cong H F false (eqm W Y c x) (drop_ D args) (drop_val D) (drop_one D));
      (1, 2, L_one W Y X x o c (carried_one D))] 0 2).

Local Lemma projection_units_substitution f W Y X x o D D' args :
  cone_part_substituted f D D' ->
  let units := projection_units W Y X x o D args in
  let units' := projection_units (sub f W) (sub f Y) (sub f X) (sub f x) (sub f o) D' (sub_args f args) in
  sub f (fst units) = fst units' /\ sub f (snd units) = snd units'.
Proof.
  intros part units units'. unfold units, units', projection_units; cbn [fst snd].
  split; [|rewrite subst_glue, subst_hm; cbn [sub_args map]].
  all: try rewrite subst_cong, subst_eqm.
  all: rewrite !subst_Lc.
  all: try rewrite !subst_l_one, !subst_unit_l, !subst_hm.
  all: try rewrite !sub_wk_ambient, !subst_identity.
  all: try rewrite !sub_wk_ambient, subst_bound_variable by lia.
  all: try rewrite !subst_thenm.
  all: rewrite !(carried_substitution _ _ _ part), !(carried_one_substitution _ _ _ part).
  all: rewrite !(drop_substitution _ _ _ part).
  all: try rewrite !(drop_value_substitution _ _ _ part), !(drop_one_substitution _ _ _ part).
  all: reflexivity.
Qed.

Theorem nat_paste_substitution f E X p σ e :
  length σ = 4 ->
  sub f (nat_paste E X p σ e) =
    nat_paste (sub f E) (sub f X) (sub f p) (sub_args f σ) (sub_args f e).
Proof.
  intros σ_width.
  set (one := id_ob X).
  set (P := pull_sg E X X p one).
  set (P' := pull_sg (sub f E) (sub f X) (sub f X) (sub f p) (id_ob (sub f X))).
  set (s := skipn 1 σ).
  set (es := skipn 1 (entries P)).
  pose proof (skipn_substituted_signature f Last 1 (entries P)) as suffix.
  change (skipn 1 (entries (sub_sg f P)) = entries (sub_sg f (Sg Last es))) in suffix.
  unfold P in suffix. rewrite subst_pull_sg in suffix. change (skipn 1 (entries P') = entries (sub_sg f (Sg Last es))) in suffix.
  pose proof (cone_ones_substitution f Last es s
    (pull_signature_tail_carrier_cone E X X p one)) as ones_sub.
  assert (s_width : length s = total entry_size es).
  { unfold s, es. rewrite length_skipn, σ_width. reflexivity. }
  specialize (ones_sub s_width). rewrite <- suffix in ones_sub.
  pose proof (pull_part_at_substitution f E X X p one σ 1 σ_width ltac:(lia)) as first.
  pose proof (pull_part_at_substitution f E X X p one σ 2 σ_width ltac:(lia)) as second.
  pose proof (pull_part_at_substitution f E X X p one σ 3 σ_width ltac:(lia)) as third.
  change (cone_part_substituted f (part_at P σ 1) (part_at P' (sub_args f σ) 1)) in first.
  change (cone_part_substituted f (part_at P σ 2) (part_at P' (sub_args f σ) 2)) in second.
  change (cone_part_substituted f (part_at P σ 3) (part_at P' (sub_args f σ) 3)) in third.
  unfold nat_paste. cbn beta iota zeta.
  fold one P P' s es.
  rewrite StructureSourceSubstitution.subst_mor_con.
  change (sg_size (Sg Last es) + sg_mor (Sg Last es)) with 6.
  assert (signature : sub_sg f (Sg Last es) = Sg Last (skipn 1 (entries P'))).
  { change (Sg Last (entries (sub_sg f (Sg Last es))) = Sg Last (skipn 1 (entries P'))). now rewrite <- suffix. }
  rewrite signature. unfold s. rewrite <- skipn_sub_args.
  f_equal.
  - assert (w_width : length (map (wk 6) σ) = 4) by now rewrite length_map.
    pose proof (pull_part_at_substitution (up_sub 6 f) (wk 6 E) (wk 6 X) (wk 6 X)
      (wk 6 p) (id_ob (wk 6 X)) (map (wk 6) σ) 3 w_width ltac:(lia)) as weakened.
    rewrite subst_eqq, !subst_thenm.
    rewrite (carried_substitution _ _ _ weakened).
    rewrite paste_substitution by (try exact w_width; reflexivity).
    rewrite !subst_identity, !sub_wk_ambient, !subst_wk_args.
    rewrite !ConeSubstitution.subst_vs_local by lia.
    rewrite !subst_bound_variable by lia.
    now rewrite sub_nth_inside by lia.
  - set (W := nth 3 σ (var 0)).
    set (W' := nth 3 (sub_args f σ) (var 0)).
    set (a := nth 2 σ (var 0)). set (a' := nth 2 (sub_args f σ) (var 0)).
    set (b := nth 1 σ (var 0)). set (b' := nth 1 (sub_args f σ) (var 0)).
    set (e1 := [id_ob W; W]).
    set (e2 := skipn 1 (cone_ones es (skipn 1 σ)) ++ skipn 1 (skipn 1 σ)).
    set (e1' := [id_ob W'; W']).
    set (e2' := skipn 1 (cone_ones (skipn 1 (entries P')) (skipn 1 (sub_args f σ))) ++
                skipn 1 (skipn 1 (sub_args f σ))).
    assert (W_sub : sub f W = W') by (apply sub_nth_inside; lia).
    assert (a_sub : sub f a = a') by (apply sub_nth_inside; lia).
    assert (b_sub : sub f b = b') by (apply sub_nth_inside; lia).
    assert (one_sub : sub f one = id_ob (sub f X)) by reflexivity.
    unfold s in ones_sub. rewrite <- skipn_sub_args in ones_sub.
    assert (e1_sub : sub_args f e1 = e1').
    { unfold e1, e1'. cbn [sub_args map]. now rewrite subst_identity, W_sub. }
    assert (e2_sub : sub_args f e2 = e2').
    { unfold e2, e2'. now rewrite subst_args_append, <- !skipn_sub_args, ones_sub. }
    destruct (projection_units_substitution f W E X a p _ _ e1 first) as [left_term left_cell].
    destruct (projection_units_substitution f W X X b one _ _ e2 second) as [right_term right_cell].
    rewrite W_sub, a_sub, e1_sub in left_term, left_cell.
    rewrite W_sub, b_sub, one_sub, e2_sub in right_term, right_cell.
    rewrite subst_glue, subst_hm. cbn [sub_args map].
    rewrite (carried_substitution _ _ _ third), (carried_one_substitution _ _ _ third).
    rewrite subst_wh, subst_one_whisk, !subst_three, !subst_cong.
    rewrite !subst_three, !subst_mH, !subst_eqm, !subst_hm.
    rewrite !sub_wk_ambient, subst_bound_variable by lia.
    unfold projection_units in left_term, right_term, left_cell, right_cell.
    cbn [fst snd] in left_term, right_term, left_cell, right_cell.
    rewrite !left_term, !right_term, !left_cell, !right_cell.
    rewrite !subst_unit_l, !subst_thenm, !subst_identity.
    rewrite !W_sub, !a_sub, !b_sub, !one_sub.
    rewrite !subst_args_append, <- skipn_sub_args, ones_sub.
    rewrite (sub_nth_inside f σ 0 ltac:(lia)). reflexivity.
Qed.
