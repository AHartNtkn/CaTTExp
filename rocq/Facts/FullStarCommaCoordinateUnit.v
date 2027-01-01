(* The second coordinate span at an identity comma morphism (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaCoordinateNaturality CompleteSubstitution ConePartsSubstitution
  LaxCommaCellComponent NamedTermSubstitution PasteSubstitution Presupposition PullbackMorphismFormation PullConeSubstitution RunSound SelfPullDataSubstitution
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition map_part E X W e x n :=
  part_at (pull_sg E X X (id_ob E) (id_ob X)) [x;x;e;W] n.
Local Definition second_part E X W e x := map_part E X W e x 2.
Local Definition center_args E X W e x := [carried_one (map_part E X W e x 1);id_ob W;e;W].
Local Definition identity_coordinate E X W e x :=
  let P := second_part E X W e x in let σ := center_args E X W e x in
  span (mH W X) (carried_ P σ) (thenm W W X (id_ob W) x) x (carried_one P) (drop_ P σ).
Local Definition identity_coordinate_comparison E X W e x :=
  let P := second_part E X W e x in let σ := center_args E X W e x in
  CommaCoordinateNaturality.cancel W X (carried_ P σ) (thenm W W X (id_ob W) x) x
    (carried_one P) (unit_l W X x) (drop_ P σ) (drop_one P).
Local Definition identity_coordinate_type E X W e x :=
  eqq W X (thenm W W X (id_ob W) x) x (unit_l W X x) (identity_coordinate E X W e x).

Local Definition parameters := [mapT (v 1) (v 2);mapT (v 0) (v 2);star;star;star].
Local Lemma identity_template : derivable [] (j_tm parameters
  (identity_coordinate_comparison (v 4) (v 3) (v 2) (v 1) (v 0))
  (identity_coordinate_type (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 48 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma coordinate_part_substitution f E X W e x n :
  0 < n < 4 ->
  cone_part_substituted f (map_part E X W e x n)
    (map_part (sub f E) (sub f X) (sub f W) (sub f e) (sub f x) n).
Proof.
  intro bound. unfold map_part.
  pose proof (pull_part_at_substitution f E X X (id_ob E) (id_ob X) [x;x;e;W] n eq_refl bound) as part.
  rewrite !subst_identity in part. cbn [sub_args map] in part.
  exact part.
Qed.

Local Lemma identity_coordinate_substitution f E X W e x :
  sub f (identity_coordinate E X W e x) =
  identity_coordinate (sub f E) (sub f X) (sub f W) (sub f e) (sub f x).
Proof.
  pose proof (coordinate_part_substitution f E X W e x 1 ltac:(lia)) as first.
  pose proof (coordinate_part_substitution f E X W e x 2 ltac:(lia)) as second.
  unfold identity_coordinate, second_part, center_args. cbv zeta.
  rewrite SelfPullDataSubstitution.subst_span, subst_mH, subst_thenm, subst_identity.
  rewrite (carried_substitution _ _ _ second), (drop_substitution _ _ _ second),
    (carried_one_substitution _ _ _ second).
  cbn [sub_args map]. now rewrite (carried_one_substitution _ _ _ first), subst_identity.
Qed.

Local Lemma identity_comparison_substitution f E X W e x :
  sub f (identity_coordinate_comparison E X W e x) =
  identity_coordinate_comparison (sub f E) (sub f X) (sub f W) (sub f e) (sub f x).
Proof.
  pose proof (coordinate_part_substitution f E X W e x 1 ltac:(lia)) as first.
  pose proof (coordinate_part_substitution f E X W e x 2 ltac:(lia)) as second.
  unfold identity_coordinate_comparison, second_part, center_args, CommaCoordinateNaturality.cancel.
  cbv zeta. rewrite subst_gencoh. cbn [sub_args map].
  rewrite subst_thenm, subst_identity, subst_unit_l.
  rewrite (carried_substitution _ _ _ second), (drop_substitution _ _ _ second),
    (drop_one_substitution _ _ _ second), (carried_one_substitution _ _ _ second).
  cbn [sub_args map]. now rewrite (carried_one_substitution _ _ _ first), subst_identity.
Qed.

Theorem full_star_comma_coordinate_unit_typed Σ Γ variance side E X p W e x arrow :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (mapT W E)) -> derivable Σ (j_tm Γ x (mapT W X)) ->
  let J := comma_sg variance side E X p in let σ := [arrow;x;e;W] in
  let center := one_mor Last (entries J) σ in let part := part_at J σ 2 in
  let inputs := skipn 2 center ++ skipn 2 σ in
  let from := thenm W W X (id_ob W) x in let unit := unit_l W X x in
  let to := span (mH W X) (carried_ part inputs) from x (nth 1 center (var 0)) (drop_ part inputs) in
  derivable Σ (j_tm Γ
    (CommaCoordinateNaturality.cancel W X (carried_ part inputs) from x (nth 1 center (var 0)) unit
      (drop_ part inputs) (drop_one part)) (eqq W X from x unit to)).
Proof.
  intros checked E_type X_type W_type e_type x_type J σ center part inputs from unit to.
  pose proof (derivable_registry_extension [] Σ _ identity_template) as template.
  assert (args : derivable Σ (j_sub Γ [x;e;W;X;E] parameters)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold parameters. repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as value.
  unfold identity_coordinate_type in value.
  rewrite identity_comparison_substitution, subst_eqq, subst_thenm, subst_identity, subst_unit_l,
    identity_coordinate_substitution in value.
  assert (part_shape : part = second_part E X W e x).
  { unfold part, J, σ, second_part, map_part. destruct variance, side; reflexivity. }
  assert (inputs_shape : inputs = center_args E X W e x).
  { unfold inputs, center, J, σ, center_args, map_part. destruct variance, side; reflexivity. }
  set (prefix := LaxCommaCellComponent.prefix E X).
  assert (center_tail : skipn 1 center = one_mor Last prefix [x;e;W]).
  { unfold center, J, σ, prefix, LaxCommaCellComponent.prefix. destruct variance, side; reflexivity. }
  assert (component_shape : nth 1 center (var 0) = carried_one (second_part E X W e x)).
  { change (hd (var 0) (skipn 1 center) = carried_one (second_part E X W e x)).
    rewrite center_tail, <- cone_ones_is_identity by (apply LaxCommaCellComponent.prefix_shape || reflexivity).
    reflexivity. }
  unfold to. rewrite part_shape, inputs_shape, component_shape.
  unfold identity_coordinate in value.
  exact value.
Qed.
