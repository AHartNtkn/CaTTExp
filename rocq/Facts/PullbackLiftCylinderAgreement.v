(* The actual pullback lift cylinder has compatible total and base legs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderAgreement FamilyPullbackCommaTyping FamilyPullbackLifts
  FibrationCommaFormation FibrationUnaryWhiskering ProductProjectionTyping PullbackFormation
  PullbackLiftBaseEquation PullbackLiftBaseNormalization PullbackLiftCylinderLegs PullbackLiftProjectedArrowAgreement
  PullbackLiftTargetPathComparison PullbackLiftTotalArrow TensorUnit UnaryArrowTransport.
Import ListNotations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta reverse_map_equality.

Definition lift_cylinder_agreement variance side W E S X a b A B z w p t l r h :=
  match variance with
  | Cocart => canonical_cylinder_agreement side W E S X a b A B z w p t l r h
  | Cart => canonical_cylinder_agreement side W E S X b a B A z w p t r l h
  end.

Local Definition leg := CylinderEndpointProjection.binary_post.
Local Definition cylinder := UnaryCanonicalCylinder.unary_cylinder_part.
Local Definition start (variance : sign) (a b : tm) := match variance with Cocart => a | Cart => b end.
Local Definition finish (variance : sign) (a b : tm) := match variance with Cocart => b | Cart => a end.
Local Definition agrees variance side W E S X a b A B z w p t :=
  eqT (maps (DirectedPullbackCylinder.cylinder_inputs side W) X)
    (leg side W E X (cylinder side W E (start variance a b) (finish variance a b) z 0) p)
    (leg side W S X (cylinder side W S (start variance A B) (finish variance A B) w 0) t).
Local Definition arrow_agrees variance side W E S X a b A B z w p t l r :=
  let pa := thenm W E X a p in let pb := thenm W E X b p in
  let tA := thenm W S X A t in let tB := thenm W S X B t in
  let pz := post_lift_cell variance side W E X a b z p in
  let tw := post_lift_cell variance side W S X A B w t in
  eqT (arrv variance side W X tA tB)
    (PullbackLiftTotalArrow.move_lift_leg variance side W X pa pb tA tB l r pz) tw.

Local Lemma lift_cylinder_agreement_typed Sigma Gamma variance side W E S X a b A B z w p t l r h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W S)) -> derivable Sigma (j_tm Gamma B (mapT W S)) ->
  derivable Sigma (j_tm Gamma z (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma w (arrv variance side W S A B)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X (thenm W S X A t) (thenm W E X a p))) ->
  derivable Sigma (j_tm Gamma r (eqm W X (thenm W S X B t) (thenm W E X b p))) ->
  derivable Sigma (j_tm Gamma h (arrow_agrees variance side W E S X a b A B z w p t l r)) ->
  derivable Sigma (j_tm Gamma (lift_cylinder_agreement variance side W E S X a b A B z w p t l r h)
    (agrees variance side W E S X a b A B z w p t)).
Proof.
  intros registry W_type E_type S_type X_type a_type b_type A_type B_type z_type w_type p_type t_type l_type r_type h_type.
  destruct variance.
  - exact (canonical_cylinder_agreement_typed side W E S X a b A B z w p t l r h Sigma Gamma
      registry W_type E_type S_type X_type a_type b_type A_type B_type z_type w_type p_type t_type l_type r_type h_type).
  - exact (canonical_cylinder_agreement_typed side W E S X b a B A z w p t r l h Sigma Gamma
      registry W_type E_type S_type X_type b_type a_type B_type A_type z_type w_type p_type t_type r_type l_type h_type).
Qed.

Local Lemma agrees_binary_shape variance side W E S X a b A B z w p t :
  let L := fst (PullbackLiftCylinderLegs.side_inputs side W) in
  let R := snd (PullbackLiftCylinderLegs.side_inputs side W) in
  agrees variance side W E S X a b A B z w p t =
  eqT (maps [L; R] X)
    (binary_comp L R E X (PullbackLiftCylinderLegs.leg_part variance side W E a b z 0) p)
    (binary_comp L R S X (PullbackLiftCylinderLegs.leg_part variance side W S A B w 0) t).
Proof. now destruct side. Qed.

Section Lift.
Context (variance : sign) (side : side) (E S X p t a o ell old_equation : tm).

Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition T := gen R 0.
Local Definition g := gen Q 1.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition g_E := thenm W B E g e.
Local Definition g_S := thenm W B S g q.
Local Definition t_E := thenm W B E target e.
Local Definition t_S := thenm W B S target q.
Local Definition src_E := thenm W E X g_E p.
Local Definition src_S := thenm W S X g_S t.
Local Definition dst_E := thenm W E X t_E p.
Local Definition dst_S := thenm W S X t_S t.
Local Definition source_square := pullback_lift_source_square variance side E S X p t.
Local Definition target_square := pullback_lift_target_square_path variance side E S X p t a o.
Local Definition source_inv := reverse_map_equality W X src_E src_S source_square.
Local Definition target_inv := reverse_map_equality W X dst_E dst_S target_square.
Local Definition z := pullback_lift_total_arrow variance side E S X p t a o ell.
Local Definition w := pullback_lift_base_arrow variance side E S X p t a o.
Local Definition same := pullback_lift_projected_arrow_agreement variance side E S X p t a o ell old_equation.

Definition pullback_lift_cylinder_agreement :=
  lift_cylinder_agreement variance side W E S X g_E t_E g_S t_S z w p t source_inv target_inv same.

Local Lemma cylinder_agreement_type_shape :
  agrees variance side W E S X g_E t_E g_S t_S z w p t =
  pullback_lift_cylinder_compatibility_type variance side E S X p t a o ell.
Proof.
  rewrite agrees_binary_shape.
  reflexivity.
Qed.

Local Lemma actual_arrow_agreement_shape :
  pullback_lift_projected_arrow_agreement_type variance side E S X p t a o ell =
  arrow_agrees variance side W E S X g_E t_E g_S t_S z w p t source_inv target_inv.
Proof.
  cbv [pullback_lift_projected_arrow_agreement_type arrow_agrees
    PullbackLiftProjectedArrowAgreement.align PullbackLiftProjectedArrowAgreement.move
    PullbackLiftProjectedArrowAgreement.projected_E PullbackLiftProjectedArrowAgreement.projected_S
    PullbackLiftProjectedArrowAgreement.src_E PullbackLiftProjectedArrowAgreement.src_S
    PullbackLiftProjectedArrowAgreement.dst_E PullbackLiftProjectedArrowAgreement.dst_S
    PullbackLiftProjectedArrowAgreement.source_inv PullbackLiftProjectedArrowAgreement.target_inv
    PullbackLiftProjectedArrowAgreement.source_square PullbackLiftProjectedArrowAgreement.target_square
    PullbackLiftProjectedArrowAgreement.W PullbackLiftProjectedArrowAgreement.B PullbackLiftProjectedArrowAgreement.P
    PullbackLiftProjectedArrowAgreement.Q PullbackLiftProjectedArrowAgreement.e PullbackLiftProjectedArrowAgreement.q
    PullbackLiftProjectedArrowAgreement.g PullbackLiftProjectedArrowAgreement.target
    g_E g_S t_E t_S z w src_E src_S dst_E dst_S source_inv target_inv source_square target_square W B P Q e q g target].
  reflexivity.
Qed.

Theorem pullback_lift_cylinder_agreement_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma o (eqm T X (thenm T E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_equation
    (lift_ty variance side E X p T (gen R 1) (gen R 2) (gen R 3) 3 a o ell (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma pullback_lift_cylinder_agreement
    (pullback_lift_cylinder_compatibility_type variance side E S X p t a o ell)).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type ell_type old_c.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type square_type].
  destruct (fibration_comma_typed Sigma Gamma variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & f_type & phi_type).
  destruct (family_pullback_lift_targets_typed Sigma Gamma variance side E S X p t a o registry
    E_type S_type X_type p_type t_type a_type o_type) as [target_type _].
  pose proof (thenm_typed Sigma Gamma W B E g e W_type B_type E_type g_type e_type) as g_E_type.
  pose proof (thenm_typed Sigma Gamma W B S g q W_type B_type S_type g_type q_type) as g_S_type.
  pose proof (thenm_typed Sigma Gamma W B E target e W_type B_type E_type target_type e_type) as t_E_type.
  pose proof (thenm_typed Sigma Gamma W B S target q W_type B_type S_type target_type q_type) as t_S_type.
  pose proof (thenm_typed Sigma Gamma W E X g_E p W_type E_type X_type g_E_type p_type) as src_E_type.
  pose proof (thenm_typed Sigma Gamma W S X g_S t W_type S_type X_type g_S_type t_type) as src_S_type.
  pose proof (thenm_typed Sigma Gamma W E X t_E p W_type E_type X_type t_E_type p_type) as dst_E_type.
  pose proof (thenm_typed Sigma Gamma W S X t_S t W_type S_type X_type t_S_type t_type) as dst_S_type.
  pose proof (PullbackLiftBaseNormalization.square_path_typed variance side E S X p t Sigma Gamma g registry
    W_type B_type E_type S_type X_type g_type e_type q_type p_type t_type square_type) as source_square_type.
  pose proof (PullbackLiftBaseNormalization.square_path_typed variance side E S X p t Sigma Gamma target registry
    W_type B_type E_type S_type X_type target_type e_type q_type p_type t_type square_type) as target_square_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W X src_E src_S source_square W_type X_type
    src_E_type src_S_type source_square_type) as source_inv_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W X dst_E dst_S target_square W_type X_type
    dst_E_type dst_S_type target_square_type) as target_inv_type.
  pose proof (pullback_lift_total_arrow_typed variance side E S X p t a o ell Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type ell_type) as z_type.
  pose proof (Logic.proj1 (pullback_lift_base_equation_typed variance side E S X p t a o Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type)) as w_type.
  pose proof (pullback_lift_projected_arrow_agreement_typed variance side E S X p t a o ell old_equation Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type ell_type old_c) as h_type.
  rewrite actual_arrow_agreement_shape in h_type.
  rewrite <- cylinder_agreement_type_shape.
  exact (lift_cylinder_agreement_typed Sigma Gamma variance side W E S X g_E t_E g_S t_S z w p t source_inv target_inv same
    registry W_type E_type S_type X_type g_E_type t_E_type g_S_type t_S_type z_type w_type p_type t_type
    source_inv_type target_inv_type h_type).
Qed.
End Lift.
