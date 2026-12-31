(* The endpoint comparison in the total pullback follows from agreement of its two squares. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEndpointProjection DirectedPullbackCylinder FamilyPullbackCommaTyping
  FamilyPullbackLifts FibrationCommaFormation ProductProjectionTyping PullbackConeComparison PullbackConeProjectionAgreement PullbackConeReadout
  PullbackFormation PullbackLiftBaseNormalization PullbackLiftCylinderAgreement PullbackLiftCylinderEndpointProjections PullbackLiftCylinderExtraction
  PullbackLiftCylinderLegs Presupposition ResultTypeFormation UnaryMapEquations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm.

Local Definition chosen := PullbackLiftCylinderEndpointProjections.chosen.

Section Endpoint.
Context (variance : sign) (side : side) (E S X p t a o old_ell old_c : tm) (endpoint : bool).

Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition stop := chosen variance endpoint g target.
Local Definition agreement := pullback_lift_cylinder_agreement variance side E S X p t a o old_ell old_c.
Local Definition m := pullback_lift_extraction_cylinder variance side E S X p t a o old_ell old_c.
Local Definition at_end := pullback_cylinder_end side W B m endpoint.
Local Definition total := thenm W B E stop e.
Local Definition base := thenm W B S stop q.
Local Definition square := pullback_cone_readout_square E S X p t W stop.
Local Definition to_total := pullback_lift_total_endpoint_projection variance side E S X p t a o old_ell agreement endpoint.
Local Definition to_base := pullback_lift_base_endpoint_projection variance side E S X p t a o old_ell agreement endpoint.
Local Definition cone := pullback_cone_readout E S X p t W stop.

Definition pullback_lift_endpoint_commutation_type :=
  pullback_cone_projection_commutes E S X p t W total base square at_end to_total to_base.

Context (same : tm).

Local Definition square_agreement :=
  pullback_cone_projection_agreement E S X p t W total base square at_end to_total to_base same.
Local Definition compare_endpoint :=
  pullback_cone_from_projections E S X p t W total base square at_end to_total to_base square_agreement.
Local Definition compare_stop := pullback_cone_readout_comparison E S X p t W stop.

Definition pullback_lift_endpoint_path :=
  unary_map_span W B cone at_end stop compare_endpoint compare_stop.

Local Lemma comparison_endpoint_type_shape :
  pullback_lift_endpoint_type variance side E S X p t a o old_ell old_c endpoint =
  eqm W B at_end stop.
Proof.
  cbv [pullback_lift_endpoint_type PullbackLiftCylinderExtraction.endpoint PullbackLiftCylinderExtraction.stop
    PullbackLiftCylinderExtraction.m PullbackLiftCylinderExtraction.B PullbackLiftCylinderExtraction.W
    PullbackLiftCylinderExtraction.P PullbackLiftCylinderExtraction.Q PullbackLiftCylinderExtraction.q
    PullbackLiftCylinderExtraction.g PullbackLiftCylinderExtraction.target at_end stop m W B Q P q g target].
  reflexivity.
Qed.

Local Lemma readout_square_shape :
  PullbackLiftBaseNormalization.square_path variance side E S X p t stop = square.
Proof.
  cbv [PullbackLiftBaseNormalization.square_path pullback_cone_readout_square square
    PullbackLiftBaseNormalization.point_E PullbackLiftBaseNormalization.point_S
    PullbackLiftBaseNormalization.pref_E PullbackLiftBaseNormalization.pref_S
    PullbackLiftBaseNormalization.leg_E PullbackLiftBaseNormalization.leg_S
    PullbackLiftBaseNormalization.e_X PullbackLiftBaseNormalization.q_X
    PullbackLiftBaseNormalization.W PullbackLiftBaseNormalization.Q PullbackLiftBaseNormalization.P
    PullbackLiftBaseNormalization.B PullbackLiftBaseNormalization.e PullbackLiftBaseNormalization.q
    PullbackConeReadout.a PullbackConeReadout.b PullbackConeReadout.A PullbackConeReadout.B
    PullbackConeReadout.e_X PullbackConeReadout.q_X PullbackConeReadout.l PullbackConeReadout.r PullbackConeReadout.w
    PullbackConeReadout.map_E PullbackConeReadout.map_S PullbackConeReadout.e PullbackConeReadout.q
    PullbackConeReadout.U PullbackConeReadout.P W Q P B e q].
  reflexivity.
Qed.

Local Lemma total_endpoint_type_shape :
  pullback_lift_total_endpoint_projection_type variance side E S X p t a o old_ell agreement endpoint =
  eqm W E (thenm W B E at_end e) total.
Proof.
  unfold pullback_lift_total_endpoint_projection_type.
  rewrite PullbackLiftCylinderExtraction.chosen_map_shape.
  cbv [PullbackLiftCylinderEndpointProjections.W PullbackLiftCylinderEndpointProjections.B
    PullbackLiftCylinderEndpointProjections.P PullbackLiftCylinderEndpointProjections.Q
    PullbackLiftCylinderEndpointProjections.e PullbackLiftCylinderEndpointProjections.q
    PullbackLiftCylinderEndpointProjections.g PullbackLiftCylinderEndpointProjections.target
    PullbackLiftCylinderEndpointProjections.lift pullback_lift_extraction_cylinder
    PullbackLiftCylinderExtraction.agreement total base at_end stop m W B P Q e q g target].
  reflexivity.
Qed.

Local Lemma base_endpoint_type_shape :
  pullback_lift_base_endpoint_projection_type variance side E S X p t a o old_ell agreement endpoint =
  eqm W S (thenm W B S at_end q) base.
Proof.
  unfold pullback_lift_base_endpoint_projection_type.
  rewrite PullbackLiftCylinderExtraction.chosen_map_shape.
  cbv [PullbackLiftCylinderEndpointProjections.W PullbackLiftCylinderEndpointProjections.B
    PullbackLiftCylinderEndpointProjections.P PullbackLiftCylinderEndpointProjections.Q
    PullbackLiftCylinderEndpointProjections.e PullbackLiftCylinderEndpointProjections.q
    PullbackLiftCylinderEndpointProjections.g PullbackLiftCylinderEndpointProjections.target
    PullbackLiftCylinderEndpointProjections.lift pullback_lift_extraction_cylinder
    PullbackLiftCylinderExtraction.agreement total base at_end stop m W B P Q e q g target].
  reflexivity.
Qed.

Record endpoint_cone_typing Sigma Gamma : Prop := {
  endpoint_domain_typed : derivable Sigma (j_tm Gamma W star);
  endpoint_object_typed : derivable Sigma (j_tm Gamma B star);
  endpoint_projection_typed : derivable Sigma (j_tm Gamma q (mapT B S));
  endpoint_center_typed : derivable Sigma (j_tm Gamma cone (mapT W B));
  endpoint_actual_typed : derivable Sigma (j_tm Gamma at_end (mapT W B));
  endpoint_chosen_typed : derivable Sigma (j_tm Gamma stop (mapT W B));
  endpoint_total_leg_typed : derivable Sigma (j_tm Gamma total (mapT W E));
  endpoint_base_leg_typed : derivable Sigma (j_tm Gamma base (mapT W S));
  endpoint_readout_square_typed : derivable Sigma (j_tm Gamma square
    (eqm W X (thenm W E X total p) (thenm W S X base t)));
  endpoint_total_leg_comparison_typed : derivable Sigma (j_tm Gamma to_total (eqm W E (thenm W B E at_end e) total));
  endpoint_base_leg_comparison_typed : derivable Sigma (j_tm Gamma to_base (eqm W S (thenm W B S at_end q) base));
  endpoint_cone_square_comparison_typed : derivable Sigma (j_tm Gamma square_agreement
    (pullback_cone_projection_square_agreement E S X p t W total base square at_end to_total to_base));
  endpoint_cone_actual_comparison_typed : derivable Sigma (j_tm Gamma compare_endpoint (eqm W B cone at_end));
  endpoint_cone_chosen_comparison_typed : derivable Sigma (j_tm Gamma compare_stop (eqm W B cone stop))
}.

Theorem pullback_lift_endpoint_cone_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen R 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma old_ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_c
    (lift_ty variance side E X p (gen R 0) (gen R 1) (gen R 2) (gen R 3) 3 a o old_ell (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma same pullback_lift_endpoint_commutation_type) ->
  endpoint_cone_typing Sigma Gamma.
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type same_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type universal_square].
  destruct (fibration_comma_typed Sigma Gamma variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & _ & _).
  destruct (family_pullback_lift_targets_typed Sigma Gamma variance side E S X p t a o registry
    E_type S_type X_type p_type t_type a_type o_type) as [target_type _].
  assert (oriented : forall v b, derivable Sigma (j_tm Gamma (chosen v b g target) (mapT W B))).
  { intros [] []; assumption. }
  pose proof (oriented variance endpoint) as stop_type.
  pose proof (pullback_lift_cylinder_agreement_typed variance side E S X p t a o old_ell old_c Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type) as compatibility.
  pose proof (pullback_lift_extraction_cylinder_typed variance side E S X p t a o old_ell old_c Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type) as m_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W B m endpoint registry m_type) as end_type.
  destruct (pullback_lift_cylinder_endpoint_projections_typed variance side E S X p t a o old_ell agreement Sigma Gamma endpoint
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type compatibility) as [total_eq base_eq].
  rewrite total_endpoint_type_shape in total_eq.
  rewrite base_endpoint_type_shape in base_eq.
  pose proof (thenm_typed Sigma Gamma W B E stop e W_type B_type E_type stop_type e_type) as total_type.
  pose proof (thenm_typed Sigma Gamma W B S stop q W_type B_type S_type stop_type q_type) as base_type.
  pose proof (pullback_cone_readout_comparison_typed E S X p t W stop Sigma Gamma registry
    E_type S_type X_type p_type t_type W_type stop_type) as stop_eq.
  assert (formed : derivable Sigma (j_ty Gamma (eqm W B cone stop))).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ registry stop_eq)). }
  apply typed_cell_endpoints in formed as [cone_type _].
  pose proof (PullbackLiftBaseNormalization.square_path_typed variance side E S X p t Sigma Gamma stop registry
    W_type B_type E_type S_type X_type stop_type e_type q_type p_type t_type universal_square) as square_type.
  rewrite readout_square_shape in square_type.
  pose proof (pullback_cone_projection_agreement_typed E S X p t W total base square at_end to_total to_base same Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type total_type base_type square_type end_type total_eq base_eq same_type)
    as agreement_typed.
  pose proof (pullback_cone_from_projections_typed E S X p t W total base square at_end to_total to_base
    Sigma Gamma square_agreement registry E_type S_type X_type p_type t_type W_type total_type base_type square_type
    end_type total_eq base_eq agreement_typed)
    as endpoint_eq.
  constructor; assumption.
Qed.

Theorem pullback_lift_endpoint_path_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen R 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma old_ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_c
    (lift_ty variance side E X p (gen R 0) (gen R 1) (gen R 2) (gen R 3) 3 a o old_ell (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma same pullback_lift_endpoint_commutation_type) ->
  derivable Sigma (j_tm Gamma pullback_lift_endpoint_path
    (pullback_lift_endpoint_type variance side E S X p t a o old_ell old_c endpoint)).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type same_type.
  destruct (pullback_lift_endpoint_cone_typed Sigma Gamma registry E_type S_type X_type p_type t_type
    a_type o_type old_ell_type old_c_type same_type)
    as [W_type B_type _ cone_type end_type stop_type _ _ _ _ _ _ endpoint_eq stop_eq].
  rewrite comparison_endpoint_type_shape.
  exact (unary_map_span_typed Sigma Gamma W B cone at_end stop compare_endpoint compare_stop
    registry W_type B_type cone_type end_type stop_type endpoint_eq stop_eq).
Qed.
End Endpoint.
