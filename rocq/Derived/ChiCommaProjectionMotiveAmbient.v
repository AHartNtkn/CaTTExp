(* Substitution and contraction for the first-coordinate compatibility motive. *)
From CaTTExp.Kernel Require Import Judgments.
From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import JudgmentPresentations SubstitutionJudgment TermFormation ConeSubstitution ConePartsSubstitution CylinderEvaluationPostcomposition FibrationSubstitution FibrationCommaFormation MorphismTelescopeFormation
  PasteSubstitution PullConeSubstitution PullbackConeBaseNaturality PullbackEndpointProjectionPasting
  SignatureOverCellPartsSubstitution SelfPullDataSubstitution.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaProjectionPoint ChiCommaProjectionMotive ChiCommaProjectionShift.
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
