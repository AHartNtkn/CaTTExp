(* Restricting the two tensor η paths in the bundled pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledCylinderPullback CylinderEndpointProjection CylinderEndpointSpanComputation
  DirectedPullbackCylinder OrderedTensorBeta OrderedTensorDirectBeta OrderedTensorEta OrderedTensorEtaEndpoint
  OrderedTensorSources PullbackLiftCylinderLegs.
Import ListNotations.

Section BundledSquare.
Context (W E S X p t m n c : tm).
Local Definition A side := fst (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition B side := snd (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition ss side := cylinder_inputs side W.
Local Definition V side := ordered_tensor_source (ss side).
Local Definition generator side := ordered_tensor_generator (ss side).
Local Definition m_X side := CylinderEndpointProjection.binary_post side W E X m p.
Local Definition n_X side := CylinderEndpointProjection.binary_post side W S X n t.
Local Definition left side := thenm (V side) E X (bundle_multimap (ss side) E m) p.
Local Definition right side := thenm (V side) S X (bundle_multimap (ss side) S n) t.
Local Definition left_planar side := BundledCylinderPullback.binary_eq_chain (A side) (B side) X
  (CylinderEndpointProjection.binary_post side W (V side) X (generator side) (left side)) (m_X side) (n_X side)
  (bundled_binary_post_beta (A side) (B side) E X m p) c.
Local Definition right_planar side := bundled_binary_post_beta (A side) (B side) S X n t.
Local Definition left_carrier side := planar_to_carrier (ss side) X (left side) (n_X side) (left_planar side).
Local Definition right_carrier side := planar_to_carrier (ss side) X (right side) (n_X side) (right_planar side).
Local Definition eta_left side := ordered_tensor_carrier_eta (ss side) X (n_X side) (left side) (left_carrier side).
Local Definition eta_right side := ordered_tensor_carrier_eta (ss side) X (n_X side) (right side) (right_carrier side).
Local Definition square side := bundled_binary_pullback_square (A side) (B side) E S X p t m n c.
Local Opaque equality_span_map ordered_tensor_carrier_eta bundled_binary_post_beta thenm bundle_multimap.

Local Lemma bundled_square_eta_shape side : square side =
  equality_span_map [V side] X (bundle_multimap (ss side) X (n_X side)) (left side) (right side)
    (eta_left side) (eta_right side).
Proof.
  unfold square, bundled_binary_pullback_square, ordered_tensor_planar_unique, ordered_tensor_planar_eta,
    eta_left, eta_right, left_carrier, right_carrier, planar_to_carrier, reverse_carrier_planar,
    OrderedTensorEtaEndpoint.transport, OrderedTensorEtaEndpoint.planar_map, OrderedTensorEtaEndpoint.comparison,
    OrderedTensorEtaEndpoint.carrier_refl, OrderedTensorEtaEndpoint.comparison_source, OrderedTensorEtaEndpoint.comparison_generator.
  cbv [ss A B V generator left right m_X n_X left_planar right_planar
    PullbackLiftCylinderLegs.side_inputs cylinder_inputs cylinder_before cylinder_after CylinderEndpointProjection.binary_post].
  now destruct side.
Qed.

Local Lemma bundled_pullback_eta_paths_typed Sigma Gamma side :
  derivable Sigma (j_tm Gamma (square side) (eqT (mapT (V side) X) (left side) (right side))) ->
  derivable Sigma (j_tm Gamma (eta_left side) (eqm (V side) X (bundle_multimap (ss side) X (n_X side)) (left side))) /\
  derivable Sigma (j_tm Gamma (eta_right side) (eqm (V side) X (bundle_multimap (ss side) X (n_X side)) (right side))).
Proof.
  rewrite bundled_square_eta_shape.
  exact (binary_span_paths_typed Sigma Gamma [V side] X (bundle_multimap (ss side) X (n_X side))
    (left side) (right side) (eta_left side) (eta_right side)).
Qed.

Local Lemma bundled_pullback_eta_arguments_typed Sigma Gamma side :
  derivable Sigma (j_tm Gamma (square side) (eqT (mapT (V side) X) (left side) (right side))) ->
  derivable Sigma (j_tm Gamma (left side) (mapT (V side) X)) /\
  derivable Sigma (j_tm Gamma (left_carrier side) (eqT (maps (ss side) X)
    (carrier_postcompose (ss side) (V side) X (generator side) (left side)) (n_X side))) /\
  derivable Sigma (j_tm Gamma (right side) (mapT (V side) X)) /\
  derivable Sigma (j_tm Gamma (right_carrier side) (eqT (maps (ss side) X)
    (carrier_postcompose (ss side) (V side) X (generator side) (right side)) (n_X side))).
Proof.
  intro square_type.
  destruct (bundled_pullback_eta_paths_typed Sigma Gamma side square_type) as [etaL etaR].
  destruct (OrderedTensorEtaEndpoint.tensor_eta_arguments_typed Sigma Gamma (ss side) X (n_X side) (left side) (left_carrier side) etaL)
    as [left_type left_path].
  destruct (OrderedTensorEtaEndpoint.tensor_eta_arguments_typed Sigma Gamma (ss side) X (n_X side) (right side) (right_carrier side) etaR)
    as [right_type right_path].
  repeat split; assumption.
Qed.

Definition bundled_left_endpoint_eta side which :=
  tensor_eta_endpoint_computation side W X (n_X side) (left side) (left_carrier side) which.
Definition bundled_right_endpoint_eta side which :=
  tensor_eta_endpoint_computation side W X (n_X side) (right side) (right_carrier side) which.

Theorem bundled_pullback_endpoint_eta_typed Sigma Gamma side which :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma (n_X side) (maps (ss side) X)) ->
  derivable Sigma (j_tm Gamma (square side) (eqT (mapT (V side) X) (left side) (right side))) ->
  derivable Sigma (j_tm Gamma (bundled_left_endpoint_eta side which)
    (OrderedTensorEtaEndpoint.natural_type side W X (n_X side) (left side) (left_carrier side) which)) /\
  derivable Sigma (j_tm Gamma (bundled_right_endpoint_eta side which)
    (OrderedTensorEtaEndpoint.natural_type side W X (n_X side) (right side) (right_carrier side) which)).
Proof.
  intros registry W_type X_type n_type square_type.
  destruct (bundled_pullback_eta_arguments_typed Sigma Gamma side square_type)
    as (left_type & left_path & right_type & right_path).
  split.
  - exact (tensor_eta_endpoint_computation_typed Sigma Gamma side W X (n_X side) (left side) (left_carrier side) which
      registry W_type X_type n_type left_type left_path).
  - exact (tensor_eta_endpoint_computation_typed Sigma Gamma side W X (n_X side) (right side) (right_carrier side) which
      registry W_type X_type n_type right_type right_path).
Qed.
End BundledSquare.
