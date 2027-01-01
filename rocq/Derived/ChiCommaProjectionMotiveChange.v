From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require CompleteSubstitution.
From CaTTExp.Facts Require MorphismTelescopeFormation.
From CaTTExp.Facts Require FibrationSubstitution.
From CaTTExp.Facts Require ConeSubstitution.
From CaTTExp.Facts Require SelfPullSubstitution.
From CaTTExp.Facts Require LiftRenaming.
From CaTTExp.Facts Require SourceSubstitution.
From CaTTExp.Facts Require Substitution.
From CaTTExp.Derived Require ChiCommaEndomorphism.
From CaTTExp.Derived Require OrdinaryContractionFrameComputation.
From CaTTExp.Derived Require ChiCommaProjectionTerm.
From Stdlib Require Lia.
From CaTTExp.Facts Require JudgmentPresentations.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Facts Require ConePartsSubstitution.
From CaTTExp.Facts Require CylinderEvaluationPostcomposition.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require PasteSubstitution.
From CaTTExp.Facts Require PullConeSubstitution.
From CaTTExp.Facts Require PullbackConeBaseNaturality.
From CaTTExp.Facts Require PullbackEndpointProjectionPasting.
From CaTTExp.Facts Require SignatureOverCellPartsSubstitution.
From CaTTExp.Facts Require SelfPullDataSubstitution.
From CaTTExp.Derived Require ChiCommaProjectionMotive.

Module ChiCommaProjectionShift.
(* Ambient substitutions commute with the framed comma comparison. *)
Import Judgments.
Import CompleteSubstitution MorphismTelescopeFormation FibrationSubstitution ConeSubstitution SelfPullSubstitution LiftRenaming SourceSubstitution Substitution.
Import ChiCommaEndomorphism OrdinaryContractionFrameComputation.
Import ChiCommaProjectionTerm.
Import ChiCommaProjectionPoint.
Import ListNotations.

Local Lemma shifted_term f t :
  sub (up_sub 4 f) (sub (shift_variables 4) t) =
  sub (shift_variables 4) (sub f t).
Proof.
  transitivity (sub (fun i => wk 4 (f i)) t).
  - apply sub_tm_comp. intro i. unfold shift_variables. apply up_sub_shift.
  - symmetry. apply sub_tm_comp. intro i. symmetry. apply wk_as_sub.
Qed.

Local Lemma shifted_type f C :
  sub_ty (up_sub 4 (up_sub 4 f)) (sub_ty (up_sub 4 (shift_variables 4)) C) =
  sub_ty (up_sub 4 (shift_variables 4)) (sub_ty (up_sub 4 f) C).
Proof.
  transitivity (sub_ty (up_sub 4 (fun i => wk 4 (f i))) C).
  - apply sub_ty_comp, up_sub_comp. intro i. unfold shift_variables. apply up_sub_shift.
  - symmetry. apply sub_ty_comp, up_sub_comp. intro i. symmetry. apply wk_as_sub.
Qed.

Lemma comma_comparison_frame_substitution f variance side V E a W u y g :
  sub (up_sub 4 f) (ChiCommaProjectionPoint.comma_comparison_in_frame variance side V E a W u y g) =
  ChiCommaProjectionPoint.comma_comparison_in_frame variance side
    (sub f V) (sub f E) (sub f a) (sub f W) (sub f u) (sub f y) (sub f g).
Proof.
  unfold ChiCommaProjectionPoint.comma_comparison_in_frame, ordinary_contraction_in_frame.
  assert (width : forall V E a W u y g, tel_size (eLift (comma_sg variance side V E a) [g;y;u;W]) = 4).
  { destruct variance, side; reflexivity. }
  rewrite !width.
  cbn [sub tr_tm tr_motive sub_motive].
  unfold ChiCommaProjectionPoint.C, ChiCommaProjectionPoint.p, ChiCommaEndomorphism.motive.
  rewrite shifted_type, shifted_term.
  cbn [sub_tel tr_tel].
  repeat rewrite comma_sig_substitution.
  repeat rewrite shifted_term.
  unfold ChiCommaEndomorphism.U, ChiCommaEndomorphism.center.
  unfold ChiCommaEndomorphism.J, ChiCommaEndomorphism.args.
  rewrite subst_eqT, subst_reflT.
  change (wk_ty 4 (mapT W (gen (comma_sg variance side V E a) 0)))
    with (mapT (wk 4 W) (wk 4 (gen (comma_sg variance side V E a) 0))).
  rewrite !SelfPullSubstitution.subst_mapT.
  repeat rewrite sub_wk_ambient.
  cbn [sub tr_tm sub_ty tr_ty map].
  repeat rewrite comma_sig_substitution.
  repeat rewrite shifted_term.
  reflexivity.
Qed.
End ChiCommaProjectionShift.

Module ChiCommaProjectionMotiveAmbient.
(* Substitution and contraction for the first-coordinate compatibility motive. *)
Import Judgments.
Import Lia.
Import JudgmentPresentations SubstitutionJudgment TermFormation ConeSubstitution ConePartsSubstitution CylinderEvaluationPostcomposition FibrationSubstitution FibrationCommaFormation MorphismTelescopeFormation PasteSubstitution PullConeSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting SignatureOverCellPartsSubstitution SelfPullDataSubstitution.
Import ChiCommaEndomorphism ChiCommaProjectionMotive.
Import ChiCommaProjectionTerm.
Import ChiCommaProjectionPoint ChiCommaProjectionShift.
Import ListNotations.
Lemma comma_projection_motive_substitution f variance side V E a W u y g :
  sub_ty (up_sub 4 f) (comma_projection_motive variance side V E a W u y g) =
  comma_projection_motive variance side
    (sub f V) (sub f E) (sub f a) (sub f W) (sub f u) (sub f y) (sub f g).
Proof.
  set (F := up_sub 4 f).
  assert (shift : forall t, sub F (wk 4 t) = wk 4 (sub f t)).
  { intro t. unfold F. apply SourceSubstitution.sub_wk_ambient. }
  pose proof (PullConeSubstitution.part_at_carrier_cone_substitution F
    (comma_sg variance side (wk 4 V) (wk 4 E) (wk 4 a)) (map (wk 4) [g;y;u;W]) 1
    (SignatureOverCellPartsSubstitution.comma_signature_carrier_cone variance side (wk 4 V) (wk 4 E) (wk 4 a))) as part.
  rewrite comma_sig_substitution, !shift in part.
  cbn [sub_args map] in part. rewrite !shift in part.
  specialize (part ltac:(destruct variance, side; cbn; lia) ltac:(destruct variance, side; cbn; lia)).
  unfold comma_projection_motive. cbv zeta.
  fold F.
  rewrite subst_eqq.
  unfold cylinder_endpoint_chain, span.
  rewrite !subst_glue, !subst_mH.
  cbn [sub_args map].
  rewrite !subst_glue, !subst_mH.
  cbn [sub_args map].
  rewrite (carried_substitution _ _ _ part), (drop_substitution _ _ _ part).
  cbn [sub_args map].
  unfold PullbackEndpointProjectionPasting.post_path.
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm.
  pose proof (comma_comparison_frame_substitution f variance side V E a W u y g) as compared.
  fold F in compared.
  rewrite compared.
  rewrite !shift.
  rewrite !subst_thenm.
  cbn [sub tr_tm map].
  rewrite !comma_sig_substitution.
  rewrite FibrationCommaFormation.first_beta_substitution by reflexivity.
  reflexivity.
Qed.
End ChiCommaProjectionMotiveAmbient.
