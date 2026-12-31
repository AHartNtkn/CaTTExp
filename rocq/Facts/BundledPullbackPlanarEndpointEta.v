(* The planar β paths for the two η terms of the bundled pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledPullbackEndpointEta DirectedPullbackCylinder OrderedTensorPlanarEndpointEta.
Import ListNotations.

Section BundledSquare.
Context (W E S X p t m n c : tm).
Local Definition inputs side := BundledPullbackEndpointEta.ss W side.
Local Definition tensor side := BundledPullbackEndpointEta.V W side.
Local Definition target side := BundledPullbackEndpointEta.n_X W S X t n side.
Local Definition left side := BundledPullbackEndpointEta.left W E X p m side.
Local Definition right side := BundledPullbackEndpointEta.right W S X t n side.
Local Definition left_beta side := BundledPullbackEndpointEta.left_planar W E S X p t m n c side.
Local Definition right_beta side := BundledPullbackEndpointEta.right_planar W S X t n side.
Local Definition square side := BundledPullbackEndpointEta.square W E S X p t m n c side.
Local Definition computation := PlanarEta.planar_eta_endpoint_computation.
Local Definition computation_type := PlanarEta.planar_eta_endpoint_type.

Definition bundled_left_planar_endpoint_eta side which :=
  computation side W X (target side) (left side) (left_beta side) which.
Definition bundled_right_planar_endpoint_eta side which :=
  computation side W X (target side) (right side) (right_beta side) which.

Theorem bundled_pullback_planar_endpoint_eta_typed Sigma Gamma side which :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma (target side) (maps (inputs side) X)) ->
  derivable Sigma (j_tm Gamma (square side) (eqT (mapT (tensor side) X) (left side) (right side))) ->
  derivable Sigma (j_tm Gamma (bundled_left_planar_endpoint_eta side which)
    (computation_type side W X (target side) (left side) (left_beta side) which)) /\
  derivable Sigma (j_tm Gamma (bundled_right_planar_endpoint_eta side which)
    (computation_type side W X (target side) (right side) (right_beta side) which)).
Proof.
  intros registry W_type X_type target_type square_type.
  destruct (BundledPullbackEndpointEta.bundled_pullback_eta_arguments_typed W E S X p t m n c Sigma Gamma side square_type)
    as (left_type & left_carrier & right_type & right_carrier).
  pose proof (supplied_planar_argument_typed side W X (target side) (left side) (left_beta side) Sigma Gamma left_carrier)
    as left_path.
  pose proof (supplied_planar_argument_typed side W X (target side) (right side) (right_beta side) Sigma Gamma right_carrier)
    as right_path.
  split.
  - exact (PlanarEta.planar_eta_endpoint_computation_typed side W X (target side) (left side) (left_beta side) which Sigma Gamma
      registry W_type X_type target_type left_type left_path).
  - exact (PlanarEta.planar_eta_endpoint_computation_typed side W X (target side) (right side) (right_beta side) which Sigma Gamma
      registry W_type X_type target_type right_type right_path).
Qed.
End BundledSquare.
