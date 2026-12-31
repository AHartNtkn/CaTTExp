(* Comparing canonical cylinders after transporting the endpoints of an arrow. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivity CylinderEndpointProjection
  CylinderEvaluationPostcomposition CylinderMoveComposition CylinderMoveCongruence DirectedArrowEquality DirectedPullbackCylinder
  InverseCylinderMove LaxCommaProjectionTransport LiftArrowTransformEquations Presupposition ResultTypeFormation UnaryArrowTransport UnaryCanonicalCylinder.

Section EndpointMove.
Context (side : side) (W X a b A B z w l r h : tm).

Local Definition m := unary_cylinder_part side W X a b z 0.
Local Definition left_beta := unary_cylinder_part side W X a b z 1.
Local Definition right_beta := unary_cylinder_part side W X a b z 2.
Local Definition evaluation := unary_cylinder_part side W X a b z 3.
Local Definition u := pullback_cylinder_end side W X m false.
Local Definition v := pullback_cylinder_end side W X m true.
Local Definition inverse_l := reverse_map_equality W X A a l.
Local Definition inverse_r := reverse_map_equality W X B b r.
Local Definition start := cylinder_endpoint_chain W X u a A left_beta inverse_l.
Local Definition finish := cylinder_endpoint_chain W X v b B right_beta inverse_r.
Local Definition eval := unary_cylinder_eval side W X m.
Local Definition move := mv (gap_at side) (cylinder_hom side W X).
Local Definition step0 := move u v A B eval start finish.
Local Definition moved := move u v a b eval left_beta right_beta.
Local Definition step1 := move a b A B moved inverse_l inverse_r.
Local Definition step2 := move a b A B z inverse_l inverse_r.
Local Definition step3 := move_unary_arrow (gap_at side) W X a b A B l r z.
Local Definition chord := directed_arrow_equality_chain Cocart side W X A B.
Local Definition e0 := directed_arrow_equality_reverse Cocart side W X A B step1 step0
  (cylinder_move_composition side W X u v a b A B eval left_beta right_beta inverse_l inverse_r).
Local Definition e1 := cylinder_move_congruence side W X a b A B inverse_l inverse_r inverse_l inverse_r moved z
  (reflT (eqm W X a A) inverse_l) (reflT (eqm W X b B) inverse_r) evaluation.
Local Definition e2 := inverse_cylinder_move side W X a b A B z l r.
Local Definition joined := chord step0 step3 w (chord step0 step2 step3 (chord step0 step1 step2 e0 e1) e2) h.

Definition canonical_cylinder_endpoint_move :=
  unary_cylinder_to_center side W X A B w m start finish joined.

Definition canonical_cylinder_endpoint_move_type :=
  eqT (maps (cylinder_inputs side W) X) (unary_cylinder_part side W X A B w 0) m.

Local Lemma endpoints Sigma Gamma slot f g z0 z1 :
  derivable Sigma (j_ty Gamma (eqT (cellT slot W X f g) z0 z1)) ->
  derivable Sigma (j_tm Gamma z0 (cellT slot W X f g)) /\
  derivable Sigma (j_tm Gamma z1 (cellT slot W X f g)).
Proof. destruct slot; intro formed; now apply typed_cell_endpoints in formed. Qed.

Theorem canonical_cylinder_endpoint_move_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (cellT side W X a b)) ->
  derivable Sigma (j_tm Gamma w (cellT side W X A B)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma h (eqT (cellT side W X A B) step3 w)) ->
  derivable Sigma (j_tm Gamma canonical_cylinder_endpoint_move canonical_cylinder_endpoint_move_type).
Proof.
  intros registry W_type X_type a_type b_type A_type B_type z_type w_type l_type r_type h_type.
  destruct (unary_canonical_cylinder_typed Sigma Gamma side W X a b z registry W_type X_type a_type b_type z_type)
    as (m_type & left_type & right_type & eval_eq).
  rewrite unary_cylinder_to_move in eval_eq.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W X m false registry m_type) as u_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W X m true registry m_type) as v_type.
  pose proof (unary_cylinder_eval_typed Sigma Gamma side W X m registry m_type) as eval_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W X A a l W_type X_type A_type a_type l_type) as il_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W X B b r W_type X_type B_type b_type r_type) as ir_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X u a A left_beta inverse_l
    W_type X_type u_type a_type A_type left_type il_type) as start_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X v b B right_beta inverse_r
    W_type X_type v_type b_type B_type right_type ir_type) as finish_type.
  pose proof (cylinder_move_composition_typed Sigma Gamma side W X u v a b A B eval left_beta right_beta inverse_l inverse_r
    W_type X_type u_type v_type a_type b_type A_type B_type eval_type left_type right_type il_type ir_type) as merged.
  destruct (endpoints Sigma Gamma side A B _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry merged)))
    as [step1_type step0_type].
  pose proof (directed_arrow_refl_typed Sigma Gamma Cocart side W X A B step1 registry step1_type) as refl1.
  pose proof (LaxCommaProjectionTransport.chain_typed Sigma Gamma Cocart side W X A B step1 step0 step1 _ _
    W_type X_type A_type B_type step1_type step0_type step1_type merged refl1) as eq0.
  destruct (endpoints Sigma Gamma side a b _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry eval_eq)))
    as [moved_type _].
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X a A inverse_l registry il_type) as refl_l.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X b B inverse_r registry ir_type) as refl_r.
  pose proof (cylinder_move_congruence_typed Sigma Gamma side W X a b A B inverse_l inverse_r inverse_l inverse_r
    moved z _ _ evaluation W_type X_type a_type b_type A_type B_type
    il_type ir_type il_type ir_type moved_type z_type refl_l refl_r eval_eq) as eq1.
  pose proof (inverse_cylinder_move_typed Sigma Gamma side W X a b A B z l r
    W_type X_type a_type b_type A_type B_type z_type l_type r_type) as eq2.
  destruct (endpoints Sigma Gamma side A B _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry eq2)))
    as [step2_type step3_type].
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma Cocart side W X A B step0 step1 step2 _ _
    registry W_type X_type A_type B_type step0_type step1_type step2_type eq0 eq1) as eq01.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma Cocart side W X A B step0 step2 step3 _ _
    registry W_type X_type A_type B_type step0_type step2_type step3_type eq01 eq2) as eq012.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma Cocart side W X A B step0 step3 w _ _
    registry W_type X_type A_type B_type step0_type step3_type w_type eq012 h_type) as completed.
  unfold canonical_cylinder_endpoint_move, canonical_cylinder_endpoint_move_type.
  apply unary_cylinder_to_center_typed; try assumption.
Qed.
End EndpointMove.
