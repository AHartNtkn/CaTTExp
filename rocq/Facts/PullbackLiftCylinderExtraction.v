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
Local Definition stop b := chosen variance b g target.
Local Definition endpoint b := pullback_cylinder_end side W B m b.

Local Definition projection_base (first : bool) := if first then E else S.
Local Definition projection (first : bool) := gen P (if first then 1 else 2).
Local Definition leg_part (first : bool) i :=
  if first then pullback_lift_total_cylinder_part variance side E S X p t a o old_ell i
  else pullback_lift_base_cylinder_part variance side E S X p t a o i.
Local Definition beta first := bundled_cylinder_projection V U E S X p t total base agreement first.
Local Definition expected_arrow (first : bool) :=
  if first then pullback_lift_total_arrow variance side E S X p t a o old_ell
  else pullback_lift_base_arrow variance side E S X p t a o.
Local Definition path_image first b h :=
  term (postc (Cel (Hm W B (endpoint b) (stop b)) h) (projection_base first) (projection first)).
Local Definition chosen_image first b := thenm W B (projection_base first) (stop b) (projection first).
Local Definition projected_endpoint first b := thenm W B (projection_base first) (endpoint b) (projection first).
Local Definition prescribed (first : bool) b :=
  if first then pullback_lift_total_endpoint_projection variance side E S X p t a o old_ell agreement b
  else pullback_lift_base_endpoint_projection variance side E S X p t a o old_ell agreement b.

Definition pullback_lift_endpoint_type b := eqm W B (endpoint b) (stop b).
Definition pullback_lift_endpoint_projection_agreement first b h :=
  eqq W (projection_base first) (projected_endpoint first b) (chosen_image first b) (path_image first b h) (prescribed first b).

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

Context (start finish : tm).

Definition pullback_lift_extracted_arrow := unary_cylinder_move side W B m (stop false) (stop true) start finish.
Definition pullback_lift_extracted_projection first start_projection finish_projection :=
  cylinder_projected_arrow side W B (projection_base first) m (projection first) (stop false) (stop true)
    (expected_arrow first) (beta first) start finish start_projection finish_projection.
Definition pullback_lift_extracted_equation start_projection finish_projection :=
  pullback_lift_equation variance side E S X p t a o pullback_lift_extracted_arrow
    (pullback_lift_extracted_projection false start_projection finish_projection).

Definition pullback_lift_extracted_projection_type first :=
  let Y := projection_base first in let r := projection first in
  eqT (arrv variance side W Y (thenm W B Y g r) (thenm W B Y target r))
    (post_lift_cell variance side W B Y g target pullback_lift_extracted_arrow r) (expected_arrow first).

Local Lemma leg_cylinder_shape first part :
  leg_part first part =
  unary_cylinder_part side W (projection_base first) (chosen_image first false) (chosen_image first true)
    (expected_arrow first) part.
Proof.
  unfold leg_part, pullback_lift_total_cylinder_part, pullback_lift_base_cylinder_part, PullbackLiftCylinderLegs.leg_part.
  unfold chosen_image, stop.
  rewrite <- !chosen_map_shape.
  destruct first; reflexivity.
Qed.

Local Lemma projected_endpoint_type_shape first b h :
  pullback_lift_endpoint_projection_agreement first b h =
  eqq W (projection_base first) (projected_endpoint first b) (chosen_image first b) (path_image first b h)
    (cylinder_endpoint_projection side W B (projection_base first) m (projection first) (leg_part first 0) (beta first)
      b (chosen_image first b) (leg_part first (row b))).
Proof.
  unfold pullback_lift_endpoint_projection_agreement, prescribed, chosen_image, stop.
  rewrite <- chosen_map_shape.
  destruct first; reflexivity.
Qed.

(* Keep the cylinder operations opaque while matching the selected legs. *)
Local Opaque thenm postc unary_cylinder_part cylinder_endpoint_projection pullback_cylinder_end.

Local Lemma directed_lift_projection_typed Sigma Gamma first start_projection finish_projection :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma (projection_base first) star) ->
  derivable Sigma (j_tm Gamma (projection first) (mapT B (projection_base first))) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma g (mapT W B)) ->
  derivable Sigma (j_tm Gamma target (mapT W B)) ->
  derivable Sigma (j_tm Gamma m (maps (cylinder_inputs side W) B)) ->
  derivable Sigma (j_tm Gamma (expected_arrow first) (arrv variance side W (projection_base first)
    (thenm W B (projection_base first) g (projection first)) (thenm W B (projection_base first) target (projection first)))) ->
  derivable Sigma (j_tm Gamma (beta first) (eqT (maps (cylinder_inputs side W) (projection_base first))
    (CylinderEndpointProjection.binary_post side W B (projection_base first) m (projection first)) (leg_part first 0))) ->
  derivable Sigma (j_tm Gamma start (pullback_lift_endpoint_type false)) ->
  derivable Sigma (j_tm Gamma finish (pullback_lift_endpoint_type true)) ->
  derivable Sigma (j_tm Gamma start_projection (pullback_lift_endpoint_projection_agreement first false start)) ->
  derivable Sigma (j_tm Gamma finish_projection (pullback_lift_endpoint_projection_agreement first true finish)) ->
  derivable Sigma (j_tm Gamma (pullback_lift_extracted_projection first start_projection finish_projection)
    (pullback_lift_extracted_projection_type first)).
Proof.
  intros registry B_type Y_type projection_type W_type g_type target_type m_type arrow_type beta_type
    start_type finish_type start_projection_type finish_projection_type.
  assert (stops : forall v b0, derivable Sigma (j_tm Gamma (chosen v b0 g target) (mapT W B))).
  { intros [] []; assumption. }
  rewrite leg_cylinder_shape in beta_type.
  rewrite !projected_endpoint_type_shape, !leg_cylinder_shape in start_projection_type, finish_projection_type.
  rewrite orient_arrow, !chosen_map_shape in arrow_type.
  fold (stop false) (stop true) in arrow_type.
  unfold chosen_image in beta_type.
  cbv [row PullbackLiftCylinderEndpointProjections.row projected_endpoint chosen_image path_image endpoint]
    in start_projection_type, finish_projection_type.
  cbv [pullback_lift_endpoint_type endpoint] in start_type, finish_type.
  pose proof (cylinder_projected_arrow_typed side W B (projection_base first) m (projection first) (stop false) (stop true)
    (expected_arrow first) (beta first) start finish start_projection finish_projection Sigma Gamma
    registry W_type B_type Y_type (stops variance false) (stops variance true) m_type projection_type) as project.
  cbv [CylinderProjectedArrow.a_post CylinderProjectedArrow.b_post CylinderProjectedArrow.m_post
    CylinderProjectedArrow.n CylinderProjectedArrow.n_l CylinderProjectedArrow.n_r CylinderProjectedArrow.l_prescribed
    CylinderProjectedArrow.r_prescribed CylinderProjectedArrow.u0 CylinderProjectedArrow.v0 CylinderProjectedArrow.end_of
    CylinderProjectedArrow.u2 CylinderProjectedArrow.v2 CylinderProjectedArrow.l_image CylinderProjectedArrow.r_image]
    in project.
  specialize (project arrow_type).
  specialize (project beta_type).
  specialize (project start_type finish_type).
  specialize (project start_projection_type).
  specialize (project finish_projection_type).
  unfold pullback_lift_extracted_projection_type.
  rewrite orient_arrow, !chosen_map_shape, orient_post.
  exact project.
Qed.

Theorem pullback_lift_cylinder_extraction_typed Sigma Gamma start_base finish_base :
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
  (derivable Sigma (j_tm Gamma start_base (pullback_lift_endpoint_projection_agreement false false start)) ->
   derivable Sigma (j_tm Gamma finish_base (pullback_lift_endpoint_projection_agreement false true finish)) ->
   derivable Sigma (j_tm Gamma (pullback_lift_extracted_equation start_base finish_base)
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
  destruct (pullback_lift_base_equation_typed variance side E S X p t a o Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type) as [w_type equation_typed].
  apply equation_typed; [exact actual|].
  exact (directed_lift_projection_typed Sigma Gamma false start_base finish_base registry B_type S_type q_type W_type
    g_type target_type m_type w_type beta_type start_type finish_type start_base_type finish_base_type).
Qed.

Theorem pullback_lift_total_extraction_typed Sigma Gamma start_projection finish_projection :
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
  derivable Sigma (j_tm Gamma start_projection (pullback_lift_endpoint_projection_agreement true false start)) ->
  derivable Sigma (j_tm Gamma finish_projection (pullback_lift_endpoint_projection_agreement true true finish)) ->
  derivable Sigma (j_tm Gamma (pullback_lift_extracted_projection true start_projection finish_projection)
    (pullback_lift_extracted_projection_type true)).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type
    start_type finish_type start_projection_type finish_projection_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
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
  pose proof (pullback_lift_cylinder_projections_typed Sigma Gamma variance side E S X p t a o old_ell agreement
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type compatibility true) as beta_type.
  rewrite PullbackLiftCylinderEndpointProjections.bundled_projection_type_at_interval in beta_type.
  pose proof (pullback_lift_total_arrow_typed variance side E S X p t a o old_ell Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type) as w_type.
  exact (directed_lift_projection_typed Sigma Gamma true start_projection finish_projection registry B_type E_type e_type W_type
    g_type target_type m_type w_type beta_type start_type finish_type start_projection_type finish_projection_type).
Qed.
End Extraction.
