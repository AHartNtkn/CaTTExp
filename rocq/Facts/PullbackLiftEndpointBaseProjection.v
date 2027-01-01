(* The constructed endpoint paths have the chosen projections to the original total object and the new base. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedPullbackCylinder FamilyPullbackLifts PullbackConeEndpointProjection PullbackEndpointProjectionPasting PullbackLiftCylinderEndpointPaths
  PullbackLiftCylinderExtraction PullbackLiftFromEndpointSquares.

(* Match the named pullback maps before reducing their syntax. *)
Local Opaque thenm postc pull_sg cone_beta pullback_cylinder_end.

Section Projection.
Context (first : bool) (variance : sign) (side : side) (E S X p t a o old_ell old_c : tm) (which : bool) (same : tm).
Local Definition P := pull_sg E S X p t.
Local Abbreviation B := (PullbackLiftCylinderEndpointPaths.B E S X p t).
Local Definition R := comma_sg variance side E X p.
Local Abbreviation W := (PullbackLiftCylinderEndpointPaths.W variance side E S X p t).
Local Abbreviation stop := (PullbackLiftCylinderEndpointPaths.stop variance side E S X p t a o which).
Local Definition endpoint := pullback_lift_endpoint_path variance side E S X p t a o old_ell old_c which same.
Local Abbreviation actual := (PullbackLiftCylinderEndpointPaths.at_end variance side E S X p t a o old_ell old_c which).
Local Abbreviation total_beta := (PullbackLiftCylinderEndpointPaths.to_total variance side E S X p t a o old_ell old_c which).
Local Abbreviation base_beta := (PullbackLiftCylinderEndpointPaths.to_base variance side E S X p t a o old_ell old_c which).
Definition pullback_lift_endpoint_projection :=
  pullback_cone_endpoint_projection first E S X p t W stop actual total_beta base_beta same.

Local Lemma projection_type_shape :
  pullback_cone_endpoint_projection_type first E S X p t W stop actual total_beta base_beta same =
  pullback_lift_endpoint_projection_agreement variance side E S X p t a o old_ell old_c first which endpoint.
Proof.
  cbv [pullback_cone_endpoint_projection_type PullbackConeEndpointProjection.Y
    PullbackConeEndpointProjection.projection PullbackConeEndpointProjection.j PullbackConeEndpointProjection.leg
    PullbackConeEndpointProjection.beta PullbackConeEndpointProjection.B PullbackConeEndpointProjection.P
    pullback_cone_endpoint_path PullbackConeEndpointProjection.cone PullbackConeEndpointProjection.compare_end
    PullbackConeEndpointProjection.compare_stop PullbackConeEndpointProjection.square_agreement
    PullbackConeEndpointProjection.total PullbackConeEndpointProjection.base PullbackConeEndpointProjection.square
    PullbackLiftCylinderEndpointPaths.cone PullbackLiftCylinderEndpointPaths.compare_endpoint
    PullbackLiftCylinderEndpointPaths.compare_stop PullbackLiftCylinderEndpointPaths.square_agreement
    PullbackLiftCylinderEndpointPaths.total PullbackLiftCylinderEndpointPaths.base PullbackLiftCylinderEndpointPaths.square
    PullbackLiftCylinderEndpointPaths.e PullbackConeReadout.pullback_cone_readout_square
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
    as [W_type _ _ _ end_type stop_type _ _ _ total_eq base_eq _ _ _].
  pose proof (pullback_cone_endpoint_projection_typed first E S X p t W stop actual total_beta base_beta same
    Sigma Gamma registry E_type S_type X_type p_type t_type W_type stop_type end_type total_eq base_eq same_type) as projected.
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
