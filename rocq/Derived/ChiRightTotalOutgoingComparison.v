(* Directional outgoing comparison at the total rebase. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DirectedArrowEquality DirectedEndpointTransportLaws
  FibrationUnaryWhiskering LiftArrowTransformEquations PullbackConeCenterComputation
  ProductProjectionTyping PullbackEndpointProjectionPasting SphereBridgeTyping UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiRightTotalEquationExplicit ChiRightTotalRebaseUnit.

Section Outgoing.
Context (variance : sign) (side : side) (W E X p b z B q k : tm).
Local Definition on x := thenm W E X x p.
Local Definition old := ChiRightTotalEquationExplicit.k_moved_with_post variance side W E X p b z B q k.
Local Definition new := right_total_second_moved variance side W E X p b z B q k.
Local Definition comparison := ChiRightTotalEquationExplicit.k_comparison variance side W E X p b z B q k.
Theorem right_total_outgoing_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma q (eqm W E z B)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on b) (on z))) ->
  derivable Sigma (j_tm Gamma comparison (eqT (arrv variance side W X (on b) (on B)) old new)).
Proof.
  intros registry W_type E_type X_type p_type b_type z_type B_type q_type k_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as projected.
  pose proof (unary_map_refl_typed Sigma Gamma W E b W_type E_type b_type) as b_refl.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z B q W_type E_type z_type B_type q_type) as q_back.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X b b
    (reflT (mapT W E) b) p registry W_type E_type X_type b_type b_type b_refl p_type) as at_b.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X B z
    (reverse_map_equality W E z B q) p registry W_type E_type X_type B_type z_type q_back p_type) as at_z.
  pose proof (unary_map_refl_typed Sigma Gamma W X (on b) W_type X_type (projected b b_type)) as at_b_refl.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E X p b
    W_type E_type X_type p_type b_type) as at_b_compare.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X (on B) (on z)
    _ registry at_z) as at_z_compare.
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W X (on b) (on z) k registry k_type) as k_refl.
  exact (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W X (on b) (on z) (on b) (on B)
    _ _ _ _ k k _ _ _ W_type X_type (projected b b_type) (projected z z_type) (projected b b_type) (projected B B_type)
    at_b at_z at_b_refl at_z k_type k_type at_b_compare at_z_compare k_refl).
Qed.
End Outgoing.
