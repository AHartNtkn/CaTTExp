(* Extracting the pullback lift and its equation from endpoint paths with the chosen base projections. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledCylinderProjections CylinderEndpointProjection CylinderProjectedArrow
  DirectedPullbackCylinder FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation FibrationUnaryWhiskering ProductProjectionTyping
  PullbackFormation PullbackLiftBaseEquation PullbackLiftCylinderAgreement PullbackLiftCylinderEndpointProjections
  PullbackLiftCylinderLegs PullbackLiftTotalArrow UnaryCanonicalCylinder.

Local Definition chosen := PullbackLiftCylinderEndpointProjections.chosen.
Local Definition row := PullbackLiftCylinderEndpointProjections.row.

Local Lemma chosen_map_shape variance b W U V g k q :
  chosen variance b (thenm W U V g q) (thenm W U V k q) =
  thenm W U V (chosen variance b g k) q.
Proof. now destruct variance, b. Qed.

Local Lemma orient_arrow variance side W X a b :
  arrv variance side W X a b =
  cellT side W X (chosen variance false a b) (chosen variance true a b).
Proof. now destruct variance. Qed.

Local Lemma orient_post variance side W U V g k z q :
  post_lift_cell variance side W U V g k z q =
  post_lift_cell Cocart side W U V (chosen variance false g k) (chosen variance true g k) z q.
Proof. now destruct variance. Qed.

Section Extraction.
Context (variance : sign) (side : side) (E S X p t a o old_ell old_c : tm).

Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition phi := gen Q 3.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition over := pullback_lift_target_over variance side E S X p t a o.
Local Definition agreement := pullback_lift_cylinder_agreement variance side E S X p t a o old_ell old_c.
Definition pullback_lift_extraction_cylinder := pullback_lift_cylinder variance side E S X p t a o old_ell agreement.
Local Definition m := pullback_lift_extraction_cylinder.
Local Definition total := pullback_lift_total_cylinder_part variance side E S X p t a o old_ell 0.
Local Definition base := pullback_lift_base_cylinder_part variance side E S X p t a o 0.
Local Definition V := fst (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition U := snd (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition beta := bundled_cylinder_projection V U E S X p t total base agreement false.
Local Definition w := pullback_lift_base_arrow variance side E S X p t a o.
Local Definition stop b := chosen variance b g target.
Local Definition endpoint b := pullback_cylinder_end side W B m b.
Local Definition path_image b h := term (postc (Cel (Hm W B (endpoint b) (stop b)) h) S q).
Local Definition chosen_image b := thenm W B S (stop b) q.
Local Definition projected_endpoint b := thenm W B S (endpoint b) q.
Local Definition prescribed b := pullback_lift_base_endpoint_projection variance side E S X p t a o old_ell agreement b.

Definition pullback_lift_endpoint_type b := eqm W B (endpoint b) (stop b).
Definition pullback_lift_endpoint_projection_agreement b h :=
  eqq W S (projected_endpoint b) (chosen_image b) (path_image b h) (prescribed b).

Theorem pullback_lift_extraction_cylinder_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen R 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma old_ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_c
    (lift_ty variance side E X p (gen R 0) (gen R 1) (gen R 2) (gen R 3) 3 a o old_ell (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma pullback_lift_extraction_cylinder (maps (cylinder_inputs side W) B)).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type.
  pose proof (pullback_lift_cylinder_agreement_typed variance side E S X p t a o old_ell old_c Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type) as compatibility.
  exact (pullback_lift_cylinder_typed Sigma Gamma variance side E S X p t a o old_ell agreement
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type compatibility).
Qed.

Context (start finish start_base finish_base : tm).

Definition pullback_lift_extracted_arrow := unary_cylinder_move side W B m (stop false) (stop true) start finish.
Definition pullback_lift_extracted_base_agreement :=
  cylinder_projected_arrow side W B S m q (stop false) (stop true) w beta start finish start_base finish_base.
Definition pullback_lift_extracted_equation :=
  pullback_lift_equation variance side E S X p t a o pullback_lift_extracted_arrow pullback_lift_extracted_base_agreement.

Local Lemma base_cylinder_shape part :
  pullback_lift_base_cylinder_part variance side E S X p t a o part =
  unary_cylinder_part side W S (chosen_image false) (chosen_image true) w part.
Proof.
  unfold pullback_lift_base_cylinder_part, PullbackLiftCylinderLegs.leg_part, unary_cylinder_part.
  unfold chosen_image, stop.
  rewrite <- (chosen_map_shape variance false W B S g target q), <- (chosen_map_shape variance true W B S g target q).
  reflexivity.
Qed.

Local Lemma projected_endpoint_type_shape b h :
  pullback_lift_endpoint_projection_agreement b h =
  eqq W S (projected_endpoint b) (chosen_image b) (path_image b h)
    (cylinder_endpoint_projection side W B S m q base beta b (chosen_image b)
      (unary_cylinder_part side W S (chosen_image false) (chosen_image true) w (row b))).
Proof.
  cbv [pullback_lift_endpoint_projection_agreement prescribed pullback_lift_base_endpoint_projection PullbackLiftCylinderEndpointProjections.n_eval].
  unfold row, PullbackLiftCylinderEndpointProjections.row.
  rewrite (base_cylinder_shape (if b then 2 else 1)).
  unfold PullbackLiftCylinderEndpointProjections.W, PullbackLiftCylinderEndpointProjections.B in *.
  rewrite chosen_map_shape.
  reflexivity.
Qed.

(* Match the endpoint premises using their named maps and comparisons. *)
Local Opaque thenm postc unary_cylinder_part cylinder_endpoint_projection pullback_cylinder_end.

Theorem pullback_lift_cylinder_extraction_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen R 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma old_ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_c
    (lift_ty variance side E X p (gen R 0) (gen R 1) (gen R 2) (gen R 3) 3 a o old_ell (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma start (pullback_lift_endpoint_type false)) ->
  derivable Sigma (j_tm Gamma finish (pullback_lift_endpoint_type true)) ->
  derivable Sigma (j_tm Gamma pullback_lift_extracted_arrow (arrv variance side W B g target)) /\
  (derivable Sigma (j_tm Gamma start_base (pullback_lift_endpoint_projection_agreement false start)) ->
   derivable Sigma (j_tm Gamma finish_base (pullback_lift_endpoint_projection_agreement true finish)) ->
   derivable Sigma (j_tm Gamma pullback_lift_extracted_equation
     (lift_ty variance side B S q W g f phi 3 target over pullback_lift_extracted_arrow (var 0) (var 0)))).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type start_type finish_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type _].
  destruct (fibration_comma_typed Sigma Gamma variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & _ & _).
  destruct (family_pullback_lift_targets_typed Sigma Gamma variance side E S X p t a o registry
    E_type S_type X_type p_type t_type a_type o_type) as [target_type _].
  pose proof (pullback_lift_cylinder_agreement_typed variance side E S X p t a o old_ell old_c Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type) as compatibility.
  pose proof (pullback_lift_cylinder_typed Sigma Gamma variance side E S X p t a o old_ell agreement
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type compatibility) as m_type.
  assert (stops : forall v b0, derivable Sigma (j_tm Gamma (chosen v b0 g target) (mapT W B))).
  { intros [] []; assumption. }
  pose proof (directed_pullback_cylinder_typed Sigma Gamma side W B m (stop false) (stop true) start finish
    registry m_type (stops variance false) (stops variance true) start_type finish_type) as ell_type.
  assert (actual : derivable Sigma (j_tm Gamma pullback_lift_extracted_arrow (arrv variance side W B g target))).
  { now rewrite orient_arrow. }
  split; [exact actual|].
  intros start_base_type finish_base_type.
  pose proof (pullback_lift_cylinder_projections_typed Sigma Gamma variance side E S X p t a o old_ell agreement
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type compatibility false) as beta_type.
  rewrite PullbackLiftCylinderEndpointProjections.bundled_projection_type_at_interval in beta_type.
  change (derivable Sigma (j_tm Gamma beta (eqT (maps (cylinder_inputs side W) S)
    (CylinderEndpointProjection.binary_post side W B S m q) base))) in beta_type.
  assert (base_shape : base = unary_cylinder_part side W S (chosen_image false) (chosen_image true) w 0).
  { exact (base_cylinder_shape 0). }
  rewrite base_shape in beta_type.
  rewrite projected_endpoint_type_shape in start_base_type, finish_base_type.
  rewrite base_shape in start_base_type, finish_base_type.
  destruct (pullback_lift_base_equation_typed variance side E S X p t a o Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type) as [w_type equation_typed].
  change (derivable Sigma (j_tm Gamma w (arrv variance side W S
    (thenm W B S g q) (thenm W B S target q)))) in w_type.
  rewrite orient_arrow, !chosen_map_shape in w_type.
  fold (stop false) (stop true) in w_type.
  cbv [row PullbackLiftCylinderEndpointProjections.row projected_endpoint chosen_image path_image endpoint]
    in start_base_type, finish_base_type.
  cbv [chosen_image] in beta_type.
  cbv [pullback_lift_endpoint_type endpoint] in start_type, finish_type.
  pose proof (cylinder_projected_arrow_typed side W B S m q (stop false) (stop true) w beta start finish
    start_base finish_base Sigma Gamma registry W_type B_type S_type (stops variance false) (stops variance true)
    m_type q_type) as project.
  cbv [CylinderProjectedArrow.a_post CylinderProjectedArrow.b_post CylinderProjectedArrow.m_post
    CylinderProjectedArrow.n CylinderProjectedArrow.n_l CylinderProjectedArrow.n_r CylinderProjectedArrow.l_prescribed
    CylinderProjectedArrow.r_prescribed CylinderProjectedArrow.u0 CylinderProjectedArrow.v0 CylinderProjectedArrow.end_of
    CylinderProjectedArrow.u2 CylinderProjectedArrow.v2 CylinderProjectedArrow.l_image CylinderProjectedArrow.r_image]
    in project.
  specialize (project w_type).
  specialize (project beta_type).
  specialize (project start_type finish_type).
  specialize (project start_base_type).
  specialize (project finish_base_type).
  apply equation_typed; [exact actual|].
  change (derivable Sigma (j_tm Gamma pullback_lift_extracted_base_agreement
    (eqT (arrv variance side W S (thenm W B S g q) (thenm W B S target q))
      (post_lift_cell variance side W B S g target pullback_lift_extracted_arrow q) w))).
  rewrite orient_arrow, !chosen_map_shape, orient_post.
  exact project.
Qed.
End Extraction.
