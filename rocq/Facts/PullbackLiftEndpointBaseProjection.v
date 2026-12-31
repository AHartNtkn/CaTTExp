(* The constructed endpoint paths have the chosen projections to the original total object and the new base. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedPullbackCylinder FamilyPullbackLifts PullbackConeFromProjectionsBase PullbackConeReadout
  PullbackConeReadoutBase PullbackEndpointProjectionPasting PullbackFormation PullbackLiftCylinderEndpointPaths
  PullbackLiftCylinderExtraction PullbackLiftFromEndpointSquares.

(* Match the named pullback maps before reducing their syntax. *)
Local Opaque thenm postc pull_sg cone_beta pullback_cylinder_end.

Section Projection.
Context (first : bool) (variance : sign) (side : side) (E S X p t a o old_ell old_c : tm) (which : bool) (same : tm).
Local Definition P := pull_sg E S X p t.
Local Abbreviation B := (PullbackLiftCylinderEndpointPaths.B E S X p t).
Local Definition Y := if first then E else S.
Local Definition j := if first then 1 else 2.
Local Definition projection := gen P j.
Local Definition R := comma_sg variance side E X p.
Local Abbreviation W := (PullbackLiftCylinderEndpointPaths.W variance side E S X p t).
Local Abbreviation stop := (PullbackLiftCylinderEndpointPaths.stop variance side E S X p t a o which).
Local Definition endpoint := pullback_lift_endpoint_path variance side E S X p t a o old_ell old_c which same.
Local Abbreviation actual := (PullbackLiftCylinderEndpointPaths.at_end variance side E S X p t a o old_ell old_c which).
Local Abbreviation total := (PullbackLiftCylinderEndpointPaths.total variance side E S X p t a o which).
Local Abbreviation base := (PullbackLiftCylinderEndpointPaths.base variance side E S X p t a o which).
Local Abbreviation square := (PullbackLiftCylinderEndpointPaths.square variance side E S X p t a o which).
Local Abbreviation cone := (PullbackLiftCylinderEndpointPaths.cone variance side E S X p t a o which).
Local Abbreviation total_beta := (PullbackLiftCylinderEndpointPaths.to_total variance side E S X p t a o old_ell old_c which).
Local Abbreviation base_beta := (PullbackLiftCylinderEndpointPaths.to_base variance side E S X p t a o old_ell old_c which).
Local Definition leg := thenm W B Y stop projection.
Local Definition beta := if first then total_beta else base_beta.
Local Definition center_beta := cone_beta P [square; base; total; W] j.
Local Abbreviation compare_end := (PullbackLiftCylinderEndpointPaths.compare_endpoint variance side E S X p t a o old_ell old_c which same).
Local Abbreviation compare_stop := (PullbackLiftCylinderEndpointPaths.compare_stop variance side E S X p t a o which).
Local Abbreviation square_agreement := (PullbackLiftCylinderEndpointPaths.square_agreement variance side E S X p t a o old_ell old_c which same).
Local Definition end_projection :=
  pullback_cone_from_projections_computation first E S X p t W total base square actual total_beta base_beta square_agreement.
Local Definition stop_projection := pullback_cone_readout_computation first E S X p t W stop.

Definition pullback_lift_endpoint_projection :=
  endpoint_projection_pasting W B Y projection cone actual stop compare_end compare_stop center_beta beta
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
  eqq W Y (PullbackConeReadoutBase.center_image first E S X p t W stop) (PullbackConeReadoutBase.x first E S X p t W stop)
    (PullbackConeReadoutBase.alpha_image first E S X p t W stop) (PullbackConeReadoutBase.beta first E S X p t W stop) =
  eqq W Y (thenm W B Y cone projection) leg
    (PullbackEndpointProjectionPasting.post_path W B Y projection cone stop compare_stop) center_beta.
Proof.
  cbv [Y leg projection j center_beta PullbackConeReadoutBase.center_image PullbackConeReadoutBase.x
    PullbackConeReadoutBase.alpha_image PullbackConeReadoutBase.beta PullbackConeReadoutBase.projection
    PullbackConeReadoutBase.j PullbackConeReadoutBase.Y PullbackConeReadoutBase.alpha PullbackConeReadoutBase.cone
    PullbackConeReadoutBase.data PullbackConeReadoutBase.a PullbackConeReadoutBase.b PullbackConeReadoutBase.z
    PullbackConeReadoutBase.e PullbackConeReadoutBase.q PullbackConeReadoutBase.U PullbackConeReadoutBase.P
    PullbackEndpointProjectionPasting.post_path P
    PullbackLiftCylinderEndpointPaths.compare_stop PullbackLiftCylinderEndpointPaths.cone PullbackLiftCylinderEndpointPaths.square
    PullbackLiftCylinderEndpointPaths.total PullbackLiftCylinderEndpointPaths.base PullbackLiftCylinderEndpointPaths.B
    PullbackLiftCylinderEndpointPaths.e PullbackLiftCylinderEndpointPaths.q PullbackLiftCylinderEndpointPaths.P].
  destruct first; reflexivity.
Qed.

Local Lemma end_projection_type_shape :
  pullback_cone_from_projections_computation_type first E S X p t W total base square actual total_beta base_beta square_agreement =
  eqq W Y (thenm W B Y cone projection) (thenm W B Y actual projection)
    (PullbackEndpointProjectionPasting.post_path W B Y projection cone actual compare_end)
    (endpoint_projection_expected W Y (thenm W B Y cone projection) (thenm W B Y actual projection) leg center_beta beta).
Proof.
  unfold pullback_cone_from_projections_computation_type, PullbackConeFromProjectionsBase.center_image,
    PullbackConeFromProjectionsBase.cone.
  rewrite cone_shape.
  cbv [Y projection j leg center_beta beta PullbackConeFromProjectionsBase.map_image
    PullbackConeFromProjectionsBase.projection PullbackConeFromProjectionsBase.j PullbackConeFromProjectionsBase.Y
    PullbackConeFromProjectionsBase.x PullbackConeFromProjectionsBase.beta PullbackConeFromProjectionsBase.center_beta
    PullbackConeFromProjectionsBase.U PullbackConeFromProjectionsBase.P PullbackConeFromProjectionsBase.alpha
    PullbackConeFromProjectionsBase.args PullbackEndpointProjectionPasting.post_path P
    PullbackLiftCylinderEndpointPaths.compare_endpoint PullbackLiftCylinderEndpointPaths.B
    PullbackLiftCylinderEndpointPaths.P].
  destruct first; reflexivity.
Qed.

Local Lemma projection_type_shape :
  endpoint_projection_pasting_type W B Y projection cone actual stop compare_end compare_stop beta =
  pullback_lift_endpoint_projection_agreement variance side E S X p t a o old_ell old_c first which endpoint.
Proof.
  cbv [Y projection j beta endpoint_projection_pasting_type PullbackEndpointProjectionPasting.on
    PullbackEndpointProjectionPasting.post_path pullback_lift_endpoint_projection_agreement
    PullbackLiftCylinderExtraction.projected_endpoint PullbackLiftCylinderExtraction.chosen_image
    PullbackLiftCylinderExtraction.path_image PullbackLiftCylinderExtraction.prescribed
    PullbackLiftCylinderExtraction.projection_base PullbackLiftCylinderExtraction.projection
    PullbackLiftCylinderExtraction.endpoint PullbackLiftCylinderExtraction.stop
    PullbackLiftCylinderEndpointPaths.stop PullbackLiftCylinderEndpointPaths.chosen
    PullbackLiftCylinderEndpointPaths.at_end PullbackLiftCylinderEndpointPaths.to_total
    PullbackLiftCylinderEndpointPaths.to_base PullbackLiftCylinderEndpointPaths.m endpoint
    pullback_lift_endpoint_path PullbackLiftCylinderExtraction.m PullbackLiftCylinderExtraction.agreement
    PullbackLiftCylinderEndpointPaths.agreement PullbackLiftCylinderExtraction.W PullbackLiftCylinderExtraction.B
    PullbackLiftCylinderExtraction.P PullbackLiftCylinderExtraction.q PullbackLiftCylinderExtraction.Q
    PullbackLiftCylinderExtraction.g PullbackLiftCylinderExtraction.target PullbackLiftCylinderEndpointPaths.target
    PullbackLiftCylinderEndpointPaths.W PullbackLiftCylinderEndpointPaths.Q PullbackLiftCylinderEndpointPaths.g
    PullbackLiftCylinderEndpointPaths.q PullbackLiftCylinderEndpointPaths.B PullbackLiftCylinderEndpointPaths.P P].
  destruct first; reflexivity.
Qed.

Theorem pullback_lift_endpoint_projection_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma pullback_lift_endpoint_projection
    (pullback_lift_endpoint_projection_agreement variance side E S X p t a o old_ell old_c first which endpoint)).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type same_type.
  destruct (pullback_lift_endpoint_cone_typed variance side E S X p t a o old_ell old_c which same Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type same_type)
    as [W_type B_type q_type cone_type end_type stop_type total_type base_type square_type
      total_eq base_eq agrees end_eq stop_eq].
  pose proof (pullback_cone_from_projections_computation_typed first E S X p t W total base square actual total_beta base_beta
    square_agreement Sigma Gamma registry E_type S_type X_type p_type t_type W_type total_type base_type square_type
    end_type total_eq base_eq agrees) as end_projection_type.
  pose proof (pullback_cone_readout_computation_typed first E S X p t W stop Sigma Gamma
    registry E_type S_type X_type p_type t_type W_type stop_type) as stop_projection_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t W total base square first
    registry E_type S_type X_type p_type t_type W_type total_type base_type square_type) as center_beta_type.
  rewrite cone_shape in center_beta_type.
  assert (center_beta_aligned : derivable Sigma (j_tm Gamma center_beta (eqm W Y (thenm W B Y cone projection) leg))).
  { cbv [center_beta Y j projection leg] in center_beta_type |- *.
    destruct first; exact center_beta_type. }
  change (derivable Sigma (j_tm Gamma stop_projection
    (eqq W Y (PullbackConeReadoutBase.center_image first E S X p t W stop)
      (PullbackConeReadoutBase.x first E S X p t W stop)
      (PullbackConeReadoutBase.alpha_image first E S X p t W stop)
      (PullbackConeReadoutBase.beta first E S X p t W stop)))) in stop_projection_type.
  rewrite stop_projection_type_shape in stop_projection_type.
  rewrite end_projection_type_shape in end_projection_type.
  assert (Y_type : derivable Sigma (j_tm Gamma Y star)) by (cbv [Y beta projection j leg]; destruct first; assumption).
  assert (projection_type : derivable Sigma (j_tm Gamma projection (mapT B Y))).
  { cbv [Y projection j]. destruct first.
    - exact (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type).
    - exact q_type. }
  assert (beta_type : derivable Sigma (j_tm Gamma beta (eqm W Y (thenm W B Y actual projection) leg)))
    by (cbv [Y beta projection j leg]; destruct first; assumption).
  pose proof (endpoint_projection_pasting_typed Sigma Gamma W B Y projection cone actual stop compare_end compare_stop center_beta beta
    stop_projection end_projection registry W_type B_type Y_type projection_type cone_type end_type stop_type end_eq stop_eq
    center_beta_aligned beta_type stop_projection_type end_projection_type) as projected.
  rewrite projection_type_shape in projected.
  exact projected.
Qed.
End Projection.

Section Extraction.
Context (variance : sign) (side : side) (E S X p t a o old_ell old_c first_square last_square : tm).
Local Definition pullback := pull_sg E S X p t.
Local Definition total_object := gen pullback 0.
Local Definition base_map := gen pullback 2.
Local Definition comma := comma_sg variance side total_object S base_map.
Local Definition old_comma := comma_sg variance side E X p.
Local Definition domain := gen comma 0.
Local Definition source := gen comma 1.
Local Definition f := gen comma 2.
Local Definition phi := gen comma 3.
Local Definition lift_target := pullback_lift_target variance side E S X p t a o.
Local Definition over := pullback_lift_target_over variance side E S X p t a o.
Local Definition endpoint_type := pullback_lift_endpoint_commutation_type variance side E S X p t a o old_ell old_c.
Local Definition first_projection :=
  pullback_lift_endpoint_projection false variance side E S X p t a o old_ell old_c false first_square.
Local Definition last_projection :=
  pullback_lift_endpoint_projection false variance side E S X p t a o old_ell old_c true last_square.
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
     (lift_ty variance side total_object S base_map domain source f phi 3 lift_target over pullback_lift_arrow (var 0) (var 0))).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type first_type last_type.
  destruct (pullback_lift_from_endpoint_squares_typed variance side E S X p t a o old_ell old_c
    first_square last_square first_projection last_projection Sigma Gamma registry E_type S_type X_type p_type t_type
    a_type o_type old_ell_type old_c_type first_type last_type) as [ell_type equation_type].
  split; [exact ell_type|].
  apply equation_type.
  - exact (pullback_lift_endpoint_projection_typed false variance side E S X p t a o old_ell old_c false first_square
      Sigma Gamma registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type first_type).
  - exact (pullback_lift_endpoint_projection_typed false variance side E S X p t a o old_ell old_c true last_square
      Sigma Gamma registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type last_type).
Qed.
End Extraction.
