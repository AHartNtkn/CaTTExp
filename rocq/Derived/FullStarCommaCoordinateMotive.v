(* Evaluate the target-coordinate comparison in a comma morphism frame (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaCoordinateNaturality ConePartsSubstitution FullStarCommaLowerComponents
  LastMapNaturalitySyntax MorphismTelescopeFormation NamedTermSubstitution PasteSubstitution PullConeSubstitution
  SelfPullDataSubstitution SourceSubstitution.
From CaTTExp.Derived Require Import FullStarCommaCoordinateFrame LastMapNaturalitySubstitution
  LastMorphismFrameComputation.
Import ListNotations.

Local Abbreviation map_type := LastMapNaturalitySyntax.natural_map_type.

Lemma comma_coordinate_frame_natural v s E X p W e x arrow :
  let J := comma_sg v s E X p in let σ := [arrow;x;e;W] in
  natural_last_map (wk_sg 8 J) (map (wk 8) σ) (vs 4 4) (ids 4) (wk 8 X) (var 1) =
  morphism_contraction_in_frame J σ (map_type J σ X (var 1)) (unit_l W X x).
Proof.
  intros J σ.
  assert (size : sg_size J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (mors : sg_mor J = 4) by (unfold J; destruct v, s; reflexivity).
  assert (width : tel_size (eMor J σ) = 8).
  { change (sg_size J + sg_mor J = 8). now rewrite size, mors. }
  assert (positive : 0 < sg_size J) by (rewrite size; lia).
  assert (σ_width : length σ = sg_size J) by (now rewrite size).
  unfold morphism_contraction_in_frame, ordinary_contraction_in_frame. rewrite width. cbv zeta.
  change (natural_last_map (wk_sg 8 J) (map (wk 8) σ) (vs 4 4) (ids 4) (wk 8 X) (var 1) =
    con (ordinary_motive (eMor (sub_sg (shift_variables 8) J) (sub_args (shift_variables 8) σ)))
      (sub_ty (up_sub 8 (shift_variables 8)) (map_type J σ X (var 1)))
      (sub (shift_variables 8) (unit_l W X x)) (vs 0 8)).
  pose proof (LastMapNaturalitySubstitution.natural_map_type_substitution
    (shift_variables 8) J σ X (var 1) positive σ_width) as motive.
  rewrite size, mors in motive. cbn [Nat.add] in motive. rewrite motive.
  unfold shift_variables.
  rewrite <- ConeSubstitution.wk_sg_as_sub, subst_unit_l, <- !wk_as_sub.
  assert (images : sub_args (fun i => var (8+i)) σ = map (wk 8) σ).
  { unfold sub_args. apply map_ext. intro t. symmetry. apply wk_as_sub. }
  rewrite images.
  unfold natural_last_map, LastMapNaturalitySyntax.first_structure.
  assert (size8 : sg_size (wk_sg 8 J) = 4).
  { unfold J; rewrite FullStarCommaCoordinateFrame.comma_signature_weaken. destruct v, s; reflexivity. }
  rewrite size8. reflexivity.
Qed.

Lemma comma_coordinate_motive_instance v s E X p W e x arrow V f y psi k i j m :
  let J := comma_sg v s E X p in let σ := [arrow;x;e;W] in let τ := [psi;y;f;V] in
  let h := [m;j;i;k] in let P := part_at J σ 2 in let args := [i;k;f;V] in
  let yk := thenm W V X k y in
  (CommaCoordinateNaturality.coordinate_motive J X σ)[^ h ++ τ] =
  eqq W X yk x (natural_last_map J σ τ h X (var 1))
    (span (mH W X) (carried_ P args) yk x j (drop_ P args)).
Proof.
  intros J σ τ h P args yk.
  set (f_ := at_ (h ++ τ)).
  assert (cancel : forall t, sub f_ (wk 8 t) = t).
  { intro t. unfold f_. exact (SourceSubstitution.subst_args_cancel_wk (h ++ τ) t). }
  assert (part_image : cone_part_substituted f_ (part_at (wk_sg 8 J) (map (wk 8) σ) 2) P).
  { unfold P, J.
    rewrite FullStarCommaCoordinateFrame.comma_signature_weaken.
    destruct (FullStarCommaLowerComponents.comma_map_parts v s (wk 8 E) (wk 8 X) (wk 8 p) (map (wk 8) σ))
      as [_ old_part].
    destruct (FullStarCommaLowerComponents.comma_map_parts v s E X p σ) as [_ new_part].
    cbv zeta in old_part, new_part. rewrite old_part, new_part.
    pose proof (pull_part_at_substitution f_ (wk 8 E) (wk 8 X) (wk 8 X) (wk 8 p)
      (id_ob (wk 8 X)) (map (wk 8) σ) 2 eq_refl ltac:(lia)) as part.
    rewrite subst_identity, !cancel in part.
    unfold f_ in part.
    now rewrite instantiate_weakened_telescope_arguments in part by reflexivity. }
  unfold CommaCoordinateNaturality.coordinate_motive. cbv zeta.
  change (nth 3 σ (var 0)) with W. change (nth 1 σ (var 0)) with x.
  pose proof (comma_coordinate_frame_natural v s E X p W e x arrow) as natural_frame.
  cbv zeta in natural_frame. fold J σ in natural_frame. rewrite natural_frame.
  fold f_.
  rewrite subst_eqq, subst_thenm, SelfPullDataSubstitution.subst_span, subst_mH.
  rewrite (carried_substitution _ _ _ part_image), (drop_substitution _ _ _ part_image), !subst_thenm.
  rewrite !cancel.
  unfold f_.
  rewrite instantiate_morphism_contraction_in_frame.
  2: { change (8 = sg_size J + sg_mor J). unfold J; destruct v, s; reflexivity. }
  reflexivity.
Qed.
