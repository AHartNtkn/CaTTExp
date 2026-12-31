(* The constructed endpoint paths have the chosen projection to the new base. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackLifts PullbackConeFromProjectionsBase PullbackConeReadout
  PullbackConeReadoutBase PullbackEndpointProjectionPasting PullbackFormation PullbackLiftCylinderEndpointPaths
  PullbackLiftCylinderExtraction PullbackLiftFromEndpointSquares.

Section Projection.
Context (variance : sign) (side : side) (E S X p t a o old_ell old_c : tm) (which : bool) (same : tm).
Local Definition P := pull_sg E S X p t.
Local Notation B := (PullbackLiftCylinderEndpointPaths.B E S X p t).
Local Notation q := (PullbackLiftCylinderEndpointPaths.q E S X p t).
Local Definition R := comma_sg variance side E X p.
Local Notation W := (PullbackLiftCylinderEndpointPaths.W variance side E S X p t).
Local Notation stop := (PullbackLiftCylinderEndpointPaths.stop variance side E S X p t a o which).
Local Definition endpoint := pullback_lift_endpoint_path variance side E S X p t a o old_ell old_c which same.
Local Notation actual := (PullbackLiftCylinderEndpointPaths.at_end variance side E S X p t a o old_ell old_c which).
Local Notation total := (PullbackLiftCylinderEndpointPaths.total variance side E S X p t a o which).
Local Notation base := (PullbackLiftCylinderEndpointPaths.base variance side E S X p t a o which).
Local Notation square := (PullbackLiftCylinderEndpointPaths.square variance side E S X p t a o which).
Local Notation cone := (PullbackLiftCylinderEndpointPaths.cone variance side E S X p t a o which).
Local Notation total_beta := (PullbackLiftCylinderEndpointPaths.to_total variance side E S X p t a o old_ell old_c which).
Local Notation base_beta := (PullbackLiftCylinderEndpointPaths.to_base variance side E S X p t a o old_ell old_c which).
Local Definition center_beta := cone_beta P [square; base; total; W] 2.
Local Notation compare_end := (PullbackLiftCylinderEndpointPaths.compare_endpoint variance side E S X p t a o old_ell old_c which same).
Local Notation compare_stop := (PullbackLiftCylinderEndpointPaths.compare_stop variance side E S X p t a o which).
Local Notation square_agreement := (PullbackLiftCylinderEndpointPaths.square_agreement variance side E S X p t a o old_ell old_c which same).
Local Definition end_projection :=
  pullback_cone_from_projections_base_computation E S X p t W total base square actual total_beta base_beta square_agreement.
Local Definition stop_projection := pullback_cone_readout_base_computation E S X p t W stop.

Definition pullback_lift_endpoint_base_projection :=
  endpoint_projection_pasting W B S q cone actual stop compare_end compare_stop center_beta base_beta
    stop_projection end_projection.

Local Lemma cone_shape : into_pull E S X p t W total base square = cone.
Proof.
  cbv [PullbackLiftCylinderEndpointPaths.cone PullbackLiftCylinderEndpointPaths.total PullbackLiftCylinderEndpointPaths.base
    pullback_cone_readout PullbackConeReadout.map_E PullbackConeReadout.map_S PullbackConeReadout.U PullbackConeReadout.e
    PullbackConeReadout.q PullbackConeReadout.P PullbackLiftCylinderEndpointPaths.B PullbackLiftCylinderEndpointPaths.e
    PullbackLiftCylinderEndpointPaths.q PullbackLiftCylinderEndpointPaths.P PullbackLiftCylinderEndpointPaths.square].
  reflexivity.
Qed.

Local Lemma stop_projection_type_shape :
  eqq W S (PullbackConeReadoutBase.center_base E S X p t W stop) (PullbackConeReadoutBase.b E S X p t W stop)
    (PullbackConeReadoutBase.alpha_base E S X p t W stop) (PullbackConeReadoutBase.beta E S X p t W stop) =
  eqq W S (thenm W B S cone q) base
    (PullbackEndpointProjectionPasting.post_path W B S q cone stop compare_stop) center_beta.
Proof.
  cbv [PullbackConeReadoutBase.center_base PullbackConeReadoutBase.b PullbackConeReadoutBase.alpha_base
    PullbackConeReadoutBase.alpha PullbackConeReadoutBase.beta PullbackConeReadoutBase.cone PullbackConeReadoutBase.data
    PullbackConeReadoutBase.a PullbackConeReadoutBase.z PullbackConeReadoutBase.e PullbackConeReadoutBase.q
    PullbackConeReadoutBase.U PullbackConeReadoutBase.P PullbackEndpointProjectionPasting.post_path center_beta P
    PullbackLiftCylinderEndpointPaths.compare_stop PullbackLiftCylinderEndpointPaths.cone PullbackLiftCylinderEndpointPaths.square
    PullbackLiftCylinderEndpointPaths.total PullbackLiftCylinderEndpointPaths.base PullbackLiftCylinderEndpointPaths.B
    PullbackLiftCylinderEndpointPaths.e PullbackLiftCylinderEndpointPaths.q PullbackLiftCylinderEndpointPaths.P].
  reflexivity.
Qed.

Local Lemma end_projection_type_shape :
  pullback_cone_from_projections_base_computation_type E S X p t W total base square actual total_beta base_beta square_agreement =
  eqq W S (thenm W B S cone q) (thenm W B S actual q)
    (PullbackEndpointProjectionPasting.post_path W B S q cone actual compare_end)
    (endpoint_projection_expected W S (thenm W B S cone q) (thenm W B S actual q) base center_beta base_beta).
Proof.
  unfold pullback_cone_from_projections_base_computation_type, PullbackConeFromProjectionsBase.center_base,
    PullbackConeFromProjectionsBase.cone.
  rewrite cone_shape.
  cbv [PullbackConeFromProjectionsBase.U PullbackConeFromProjectionsBase.q PullbackConeFromProjectionsBase.P
    PullbackConeFromProjectionsBase.map_S PullbackConeFromProjectionsBase.alpha PullbackConeFromProjectionsBase.center_beta
    PullbackConeFromProjectionsBase.args PullbackEndpointProjectionPasting.post_path center_beta P
    PullbackLiftCylinderEndpointPaths.compare_endpoint PullbackLiftCylinderEndpointPaths.B PullbackLiftCylinderEndpointPaths.q
    PullbackLiftCylinderEndpointPaths.P].
  reflexivity.
Qed.

Local Lemma projection_type_shape :
  endpoint_projection_pasting_type W B S q cone actual stop compare_end compare_stop base_beta =
  pullback_lift_endpoint_projection_agreement variance side E S X p t a o old_ell old_c which endpoint.
Proof.
  cbv [endpoint_projection_pasting_type PullbackEndpointProjectionPasting.on PullbackEndpointProjectionPasting.post_path
    pullback_lift_endpoint_projection_agreement PullbackLiftCylinderExtraction.projected_endpoint PullbackLiftCylinderExtraction.chosen_image
    PullbackLiftCylinderExtraction.path_image PullbackLiftCylinderExtraction.prescribed PullbackLiftCylinderExtraction.endpoint
    PullbackLiftCylinderExtraction.stop PullbackLiftCylinderEndpointPaths.stop PullbackLiftCylinderEndpointPaths.chosen
    PullbackLiftCylinderEndpointPaths.at_end PullbackLiftCylinderEndpointPaths.to_base PullbackLiftCylinderEndpointPaths.m
    endpoint pullback_lift_endpoint_path PullbackLiftCylinderExtraction.m PullbackLiftCylinderExtraction.agreement
    PullbackLiftCylinderEndpointPaths.agreement PullbackLiftCylinderExtraction.W PullbackLiftCylinderExtraction.B
    PullbackLiftCylinderExtraction.P PullbackLiftCylinderExtraction.q PullbackLiftCylinderExtraction.Q
    PullbackLiftCylinderExtraction.g PullbackLiftCylinderExtraction.target PullbackLiftCylinderEndpointPaths.target
    PullbackLiftCylinderEndpointPaths.W PullbackLiftCylinderEndpointPaths.Q PullbackLiftCylinderEndpointPaths.g
    PullbackLiftCylinderEndpointPaths.q PullbackLiftCylinderEndpointPaths.B PullbackLiftCylinderEndpointPaths.P].
  reflexivity.
Qed.

Theorem pullback_lift_endpoint_base_projection_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen R 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma old_ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_c
    (lift_ty variance side E X p (gen R 0) (gen R 1) (gen R 2) (gen R 3) 3 a o old_ell (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma same
    (pullback_lift_endpoint_commutation_type variance side E S X p t a o old_ell old_c which)) ->
  derivable Sigma (j_tm Gamma pullback_lift_endpoint_base_projection
    (pullback_lift_endpoint_projection_agreement variance side E S X p t a o old_ell old_c which endpoint)).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type same_type.
  destruct (pullback_lift_endpoint_cone_typed variance side E S X p t a o old_ell old_c which same Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type same_type)
    as [W_type B_type q_type cone_type end_type stop_type total_type base_type square_type
      total_eq base_eq agrees end_eq stop_eq].
  pose proof (pullback_cone_from_projections_base_computation_typed E S X p t W total base square actual total_beta base_beta
    square_agreement Sigma Gamma registry E_type S_type X_type p_type t_type W_type total_type base_type square_type
    end_type total_eq base_eq agrees) as end_projection_type.
  pose proof (pullback_cone_readout_base_computation_typed E S X p t W stop Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type stop_type) as stop_projection_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t W total base square false
    registry E_type S_type X_type p_type t_type W_type total_type base_type square_type) as center_beta_type.
  rewrite cone_shape in center_beta_type.
  rewrite stop_projection_type_shape in stop_projection_type.
  rewrite end_projection_type_shape in end_projection_type.
  pose proof (endpoint_projection_pasting_typed Sigma Gamma W B S q cone actual stop compare_end compare_stop center_beta base_beta
    stop_projection end_projection registry W_type B_type S_type q_type cone_type end_type stop_type end_eq stop_eq
    center_beta_type base_eq stop_projection_type end_projection_type) as projected.
  rewrite projection_type_shape in projected.
  exact projected.
Qed.
End Projection.

Section Extraction.
Context (variance : sign) (side : side) (E S X p t a o old_ell old_c first_square last_square : tm).
Local Definition pullback := pull_sg E S X p t.
Local Definition total_object := gen pullback 0.
Local Definition projection := gen pullback 2.
Local Definition comma := comma_sg variance side total_object S projection.
Local Definition old_comma := comma_sg variance side E X p.
Local Definition domain := gen comma 0.
Local Definition source := gen comma 1.
Local Definition f := gen comma 2.
Local Definition phi := gen comma 3.
Local Definition lift_target := pullback_lift_target variance side E S X p t a o.
Local Definition over := pullback_lift_target_over variance side E S X p t a o.
Local Definition endpoint_type := pullback_lift_endpoint_commutation_type variance side E S X p t a o old_ell old_c.
Local Definition first_projection :=
  pullback_lift_endpoint_base_projection variance side E S X p t a o old_ell old_c false first_square.
Local Definition last_projection :=
  pullback_lift_endpoint_base_projection variance side E S X p t a o old_ell old_c true last_square.
Definition pullback_lift_arrow :=
  pullback_lift_arrow_from_endpoint_squares variance side E S X p t a o old_ell old_c first_square last_square.
Definition pullback_lift_projection_equation :=
  pullback_lift_equation_from_endpoint_squares variance side E S X p t a o old_ell old_c
    first_square last_square first_projection last_projection.

Theorem pullback_lift_and_projection_equation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen old_comma 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen old_comma 0) X (thenm (gen old_comma 0) E X a p) (gen old_comma 2))) ->
  derivable Sigma (j_tm Gamma old_ell (arrv variance side (gen old_comma 0) E (gen old_comma 1) a)) ->
  derivable Sigma (j_tm Gamma old_c
    (lift_ty variance side E X p (gen old_comma 0) (gen old_comma 1) (gen old_comma 2) (gen old_comma 3) 3 a o old_ell (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma first_square (endpoint_type false)) ->
  derivable Sigma (j_tm Gamma last_square (endpoint_type true)) ->
  derivable Sigma (j_tm Gamma pullback_lift_arrow (arrv variance side domain total_object source lift_target)) /\
  derivable Sigma (j_tm Gamma pullback_lift_projection_equation
     (lift_ty variance side total_object S projection domain source f phi 3 lift_target over pullback_lift_arrow (var 0) (var 0))).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type first_type last_type.
  destruct (pullback_lift_from_endpoint_squares_typed variance side E S X p t a o old_ell old_c
    first_square last_square first_projection last_projection Sigma Gamma registry E_type S_type X_type p_type t_type
    a_type o_type old_ell_type old_c_type first_type last_type) as [ell_type equation_type].
  split; [exact ell_type|].
  apply equation_type.
  - exact (pullback_lift_endpoint_base_projection_typed variance side E S X p t a o old_ell old_c false first_square
      Sigma Gamma registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type first_type).
  - exact (pullback_lift_endpoint_base_projection_typed variance side E S X p t a o old_ell old_c true last_square
      Sigma Gamma registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type last_type).
Qed.
End Extraction.
