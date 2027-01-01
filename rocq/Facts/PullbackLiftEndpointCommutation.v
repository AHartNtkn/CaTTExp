(* Specialize the endpoint cone commutation to an actual family lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledCylinderProjections CylinderEndpointProjection FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation PullbackArrowEndpointCommutation PullbackArrowCylinder PullbackLiftEndpointCompatibilityReadout
  PullbackConeProjectionAgreement PullbackFormation PullbackLiftBaseEquation PullbackLiftCylinderAgreement
  PullbackLiftCylinderEndpointPaths PullbackLiftCylinderEndpointProjections PullbackLiftCylinderExtraction PullbackConeReadout PullbackLiftCylinderLegs PullbackLiftBaseNormalization PullbackLiftProjectedArrowAgreement PullbackLiftTotalArrow PullbackSquareAt.
Import ListNotations.
Section Lift.
Context (variance : sign) (side : side) (E S X p t a o old_lift old_equation : tm) (which : bool).

Local Definition W := PullbackLiftCylinderAgreement.W variance side E S X p t.
Local Definition source := PullbackLiftCylinderAgreement.g variance side E S X p t.
Local Definition target := PullbackLiftCylinderAgreement.target variance side E S X p t a o.
Local Definition total_arrow := PullbackLiftCylinderAgreement.z variance side E S X p t a o old_lift.
Local Definition base_arrow := PullbackLiftCylinderAgreement.w variance side E S X p t a o.
Local Definition agreement := PullbackLiftCylinderAgreement.same variance side E S X p t a o old_lift old_equation.

Definition pullback_lift_endpoint_commutation :=
  pullback_arrow_endpoint_commutation variance side W E S X p t source target total_arrow base_arrow agreement which.

Local Opaque thenm pullback_cone_projection_commutes pullback_square_at cylinder_endpoint_projection bundled_cylinder_projection.

Local Definition family_l := PullbackLiftEndpointCompatibilityReadout.ArrowReadout.l W E S X p t source.
Local Definition family_r := PullbackLiftEndpointCompatibilityReadout.ArrowReadout.r W E S X p t target.
Local Lemma family_agreement_shape :
  PullbackArrowCylinder.compat variance side W E S X p t source target total_arrow base_arrow family_l family_r agreement =
  pullback_lift_cylinder_agreement variance side E S X p t a o old_lift old_equation.
Proof.
  unfold PullbackArrowCylinder.compat, pullback_lift_cylinder_agreement, family_l, family_r,
    PullbackLiftEndpointCompatibilityReadout.ArrowReadout.l, PullbackLiftEndpointCompatibilityReadout.ArrowReadout.r,
    PullbackLiftEndpointCompatibilityReadout.ArrowReadout.square_reverse,
    PullbackLiftEndpointCompatibilityReadout.ArrowReadout.square.
  unfold PullbackLiftCylinderAgreement.source_inv, PullbackLiftCylinderAgreement.target_inv,
    PullbackLiftCylinderAgreement.source_square, PullbackLiftCylinderAgreement.target_square,
    pullback_lift_source_square, pullback_lift_target_square_path, PullbackLiftBaseNormalization.square_path.
  reflexivity.
Qed.

Local Lemma family_cylinder_shape :
  pullback_arrow_cylinder variance side W E S X p t source target total_arrow base_arrow family_l family_r agreement =
  pullback_lift_extraction_cylinder variance side E S X p t a o old_lift old_equation.
Proof.
  unfold pullback_arrow_cylinder, pullback_lift_extraction_cylinder, pullback_lift_cylinder.
  rewrite family_agreement_shape.
  unfold PullbackArrowCylinder.m, PullbackArrowCylinder.n,
    pullback_lift_total_cylinder_part, pullback_lift_base_cylinder_part.
  reflexivity.
Qed.

Local Lemma commutation_at_family_shape :
  pullback_arrow_endpoint_commutation_type variance side W E S X p t source target total_arrow base_arrow agreement which =
  pullback_lift_endpoint_commutation_type variance side E S X p t a o old_lift old_equation which.
Proof.
  unfold pullback_arrow_endpoint_commutation_type, pullback_lift_endpoint_commutation_type.
  unfold PullbackArrowEndpointCommutation.etaE, PullbackArrowEndpointCommutation.etaS,
    PullbackArrowEndpointCommutation.chosen_square, PullbackArrowEndpointCommutation.kW,
    PullbackArrowEndpointCommutation.toE, PullbackArrowEndpointCommutation.toS, PullbackArrowEndpointCommutation.lifted,
    PullbackLiftCylinderEndpointPaths.to_total, PullbackLiftCylinderEndpointPaths.to_base,
    pullback_lift_total_endpoint_projection, pullback_lift_base_endpoint_projection,
    pullback_arrow_cylinder_total_endpoint, pullback_arrow_cylinder_base_endpoint,
    PullbackArrowCylinder.at_end, PullbackLiftCylinderEndpointProjections.lift,
    PullbackLiftCylinderEndpointPaths.at_end, PullbackLiftCylinderEndpointPaths.m.
  change PullbackLiftCylinderEndpointProjections.chosen with PullbackLiftCylinderExtraction.chosen.
  rewrite !PullbackLiftCylinderExtraction.chosen_map_shape.
  change (PullbackArrowEndpointCommutation.l W E S X p t source) with family_l.
  change (PullbackArrowEndpointCommutation.r W E S X p t target) with family_r.
  rewrite !family_cylinder_shape.
  unfold PullbackArrowCylinder.E_beta, PullbackArrowCylinder.S_beta.
  rewrite !family_agreement_shape.
  unfold PullbackLiftCylinderEndpointPaths.square, pullback_cone_readout_square.
  unfold PullbackArrowCylinder.m, PullbackArrowCylinder.n, PullbackArrowCylinder.E_eval, PullbackArrowCylinder.S_eval,
    PullbackArrowCylinder.onE, PullbackArrowCylinder.onS, PullbackArrowCylinder.row,
    PullbackLiftCylinderEndpointProjections.m, PullbackLiftCylinderEndpointProjections.n,
    PullbackLiftCylinderEndpointProjections.m_eval, PullbackLiftCylinderEndpointProjections.n_eval,
    pullback_lift_total_cylinder_part, pullback_lift_base_cylinder_part.
  reflexivity.
Qed.

Theorem pullback_lift_endpoint_commutation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  let R0 := comma_sg variance side E X p in
  derivable Sigma (j_tm Gamma a (mapT (gen R0 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R0 0) X (thenm (gen R0 0) E X a p) (gen R0 2))) ->
  derivable Sigma (j_tm Gamma old_lift (arrv variance side (gen R0 0) E (gen R0 1) a)) ->
  derivable Sigma (j_tm Gamma old_equation
    (lift_ty variance side E X p (gen R0 0) (gen R0 1) (gen R0 2) (gen R0 3) 3 a o old_lift (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma pullback_lift_endpoint_commutation
    (pullback_lift_endpoint_commutation_type variance side E S X p t a o old_lift old_equation which)).
Proof.
  intros registry E_type S_type X_type p_type t_type R0 a_type o_type old_lift_type old_eq_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type _].
  destruct (fibration_comma_typed Sigma Gamma variance side (pull E S X p t) S (gen (pull_sg E S X p t) 2)
    registry U_type S_type q_type) as (W_type & source_type & _).
  destruct (family_pullback_lift_targets_typed Sigma Gamma variance side E S X p t a o registry
    E_type S_type X_type p_type t_type a_type o_type) as [target_type _].
  pose proof (pullback_lift_total_arrow_typed variance side E S X p t a o old_lift Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_lift_type) as total_type.
  pose proof (Logic.proj1 (pullback_lift_base_equation_typed variance side E S X p t a o Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type)) as base_type.
  pose proof (pullback_lift_projected_arrow_agreement_typed variance side E S X p t a o old_lift old_equation Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type) as same_type.
  rewrite PullbackLiftCylinderAgreement.actual_arrow_agreement_shape in same_type.
  rewrite <- commutation_at_family_shape.
  exact (Logic.proj1 (pullback_arrow_endpoint_commutation_typed variance side W E S X p t source target total_arrow base_arrow agreement which
    Sigma Gamma registry E_type S_type X_type p_type t_type W_type source_type target_type total_type base_type same_type)).
Qed.
End Lift.
