(* Restricting the bundled pullback square to one interval endpoint. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledPullbackEndpointEta BundledPullbackPlanarEndpointEta
  CanonicalCylinderEndpointCancellation CylinderEndpointProjection CylinderEvaluationPostcomposition DirectedPullbackCylinder
  OrderedTensorBeta OrderedTensorDirectBeta OrderedTensorEta OrderedTensorEtaEndpoint OrderedTensorPlanarEndpointEta OrderedTensorSources
  PlanarEtaPathCancellation Presupposition ResultTypeFormation UnaryArrowTransport UnaryEqualitySpanPrecomposition.
Import ListNotations.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Section BundledSquare.
Context (W E S X p t m n c : tm) (side : side) (which : bool).
Local Definition target := BundledPullbackPlanarEndpointEta.target W S X t n side.
Local Definition inputs := cylinder_inputs side W.
Local Definition tensor := ordered_tensor_source inputs.
Local Definition center := bundle_multimap inputs X target.
Local Definition left := BundledPullbackEndpointEta.left W E X p m side.
Local Definition right := BundledPullbackEndpointEta.right W S X t n side.
Local Definition left_beta := BundledPullbackEndpointEta.left_planar W E S X p t m n c side.
Local Definition right_beta := BundledPullbackEndpointEta.right_planar W S X t n side.
Local Definition square := BundledPullbackEndpointEta.square W E S X p t m n c side.
Local Definition eta_left := BundledPullbackEndpointEta.eta_left W E S X p t m n c side.
Local Definition eta_right := BundledPullbackEndpointEta.eta_right W S X t n side.
Local Definition gen_end := OrderedTensorEtaEndpoint.gen_end side W which.
Local Definition target_end := CylinderEndpointProjection.evaluate side W I_ X target (Iend which).
Local Definition center_end := thenm W tensor X gen_end center.
Local Definition left_end := thenm W tensor X gen_end left.
Local Definition right_end := thenm W tensor X gen_end right.
Local Definition at_left := PlanarEta.planar_eta_endpoint side W X target left left_beta which.
Local Definition at_right := PlanarEta.planar_eta_endpoint side W X target right right_beta which.
Local Definition left_path := planar_endpoint_beta side W X target left left_beta which.
Local Definition right_path := planar_endpoint_beta side W X target right right_beta which.
Local Definition center_path := planar_endpoint_beta side W X target center (bundle_multimap_direct_beta inputs X target) which.
Local Definition left_natural := bundled_left_planar_endpoint_eta W E S X p t m n c side which.
Local Definition right_natural := bundled_right_planar_endpoint_eta W S X t n side which.
Local Definition identified_left := solve_eta W X center_end left_end target_end at_left left_path center_path left_natural.
Local Definition identified_right := solve_eta W X center_end right_end target_end at_right right_path center_path right_natural.
Local Definition span_comparison := precomposed_equality_span W tensor X gen_end center left right eta_left eta_right.
Local Definition square_end := wh W tensor X gen_end left right square.

Definition bundled_pullback_square_endpoint :=
  cancel_eta_span W X center_end left_end right_end target_end at_left at_right left_path right_path center_path
    square_end span_comparison identified_left identified_right.
Definition bundled_pullback_square_endpoint_type :=
  eqq W X left_end right_end square_end (chain W X left_end target_end right_end left_path (reverse W X right_end target_end right_path)).

Local Opaque cancel_eta_span solve_eta wh thenm bundle_multimap ordered_tensor_carrier_eta.
Theorem bundled_pullback_square_endpoint_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma target (maps inputs X)) ->
  derivable Sigma (j_tm Gamma square (eqm tensor X left right)) ->
  derivable Sigma (j_tm Gamma bundled_pullback_square_endpoint bundled_pullback_square_endpoint_type).
Proof.
  intros registry W_type X_type target_type square_type.
  destruct (BundledPullbackEndpointEta.bundled_pullback_eta_paths_typed W E S X p t m n c Sigma Gamma side square_type)
    as [etaL etaR].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry etaL))) as [center_type left_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry etaR))) as [_ right_type].
  destruct (OrderedTensorPlanarEndpointEta.planar_endpoint_data_typed Sigma Gamma side W X target left which
    registry W_type X_type target_type left_type) as [sources_type tensor_type _ _ _ _ _ target_end_type _ _ _ _ _].
  pose proof (OrderedTensorPlanarEndpointEta.PlanarEta.tensor_generator_endpoint_typed side W which Sigma Gamma registry W_type sources_type) as generator_type.
  pose proof (precomposed_equality_span_typed Sigma Gamma W tensor X gen_end center left right eta_left eta_right
    registry W_type tensor_type X_type generator_type center_type left_type right_type etaL etaR) as span_type.
  unfold UnaryEqualitySpanPrecomposition.image_type, UnaryEqualitySpanPrecomposition.span in span_type.
  assert (shape : square = equality_span_map [tensor] X center left right eta_left eta_right).
  { exact (BundledPullbackEndpointEta.bundled_square_eta_shape W E S X p t m n c side). }
  rewrite <- shape in span_type.
  destruct (bundled_pullback_planar_endpoint_eta_typed W E S X p t m n c Sigma Gamma side which
    registry W_type X_type target_type square_type) as [left_natural_type right_natural_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry left_natural_type)))
    as [left_chain_type center_path_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry right_natural_type)))
    as [right_chain_type _].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X center_end left_end target_end at_left left_path
    left_chain_type) as [at_left_type left_path_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X center_end right_end target_end at_right right_path
    right_chain_type) as [at_right_type right_path_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry at_left_type)))
    as [center_end_type left_end_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry at_right_type)))
    as [_ right_end_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry span_type)))
    as [square_end_type _].
  pose proof (solve_eta_typed Sigma Gamma W X center_end left_end target_end at_left left_path center_path left_natural
    W_type X_type center_end_type left_end_type target_end_type at_left_type left_path_type center_path_type left_natural_type)
    as identified_left_type.
  pose proof (solve_eta_typed Sigma Gamma W X center_end right_end target_end at_right right_path center_path right_natural
    W_type X_type center_end_type right_end_type target_end_type at_right_type right_path_type center_path_type right_natural_type)
    as identified_right_type.
  exact (cancel_eta_span_typed Sigma Gamma W X center_end left_end right_end target_end at_left at_right left_path right_path center_path
    square_end span_comparison identified_left identified_right W_type X_type center_end_type left_end_type right_end_type
    target_end_type at_left_type at_right_type left_path_type right_path_type center_path_type square_end_type span_type
    identified_left_type identified_right_type).
Qed.
End BundledSquare.
