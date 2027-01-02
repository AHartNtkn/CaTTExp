(* Identify the posted canonical endpoint proof with the mixed leg observation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPullbackMixedEndpoint CanonicalCylinderContractionEndpoints
  CanonicalCylinderPostcomposition CylinderEndpointProjection DirectedPullbackCylinder
  PostedCanonicalCylinderEndpoint PostedCanonicalCylinderEndpointPasting PostedCanonicalCylinderPath UnaryCanonicalCylinder.
Module Mixed := BinaryPullbackMixedEndpoint.

Local Lemma posted_endpoint_shape variance side W U Y a b first last proj path (endpoint : bool) :
  let start := match variance with Cocart => a | Cart => b end in
  let finish := match variance with Cocart => b | Cart => a end in
  let point := if endpoint then finish else start in
  let cyl x := unary_cylinder_part side W U start finish x 0 in
  let beta x := unary_cylinder_part side W U start finish x (if endpoint then 2 else 1) in
  let post x := PostedCanonicalCylinderPath.post_cylinder variance side W U Y a b proj x in
  let actual := CylinderEndpointProjection.evaluated_equation side W I_ Y (post first) (post last) path (Iend endpoint) in
  PostedCanonicalCylinderEndpointPasting.conclusion W Y (if endpoint then thenm W U Y finish proj else thenm W U Y start proj)
    (CylinderEndpointProjection.evaluate side W I_ Y (post first) (Iend endpoint))
    (CylinderEndpointProjection.evaluate side W I_ Y (post last) (Iend endpoint))
    (CanonicalCylinderContractionEndpoints.supplied side W U Y start finish first proj endpoint)
    (CanonicalCylinderContractionEndpoints.supplied side W U Y start finish last proj endpoint) actual =
  Mixed.edge_type side W I_ U (cyl first) (cyl last) point (beta first) (beta last) (Iend endpoint) Y proj path.
Proof.
  cbv beta zeta.
  unfold PostedCanonicalCylinderEndpointPasting.conclusion, Mixed.edge_type, Mixed.edge_end,
    Mixed.local_beta, Mixed.local_end, Mixed.common, Mixed.post_eq.
  assert (post_shape : forall x,
    PostedCanonicalCylinderPath.post_cylinder variance side W U Y a b proj x =
    CylinderPostcomposition.post side W I_ U Y
      (unary_cylinder_part side W U (match variance with Cocart => a | Cart => b end)
        (match variance with Cocart => b | Cart => a end) x 0) proj).
  { intro x. unfold PostedCanonicalCylinderPath.post_cylinder, PostedCanonicalCylinderPath.cylinder,
      PostedCanonicalCylinderPath.start, PostedCanonicalCylinderPath.finish.
    destruct variance, side; reflexivity. }
  rewrite !post_shape.
  unfold CanonicalCylinderContractionEndpoints.supplied, CanonicalCylinderContractionEndpoints.select,
    CanonicalCylinderContractionEndpoints.first, CanonicalCylinderContractionEndpoints.second,
    CanonicalCylinderPostcomposition.first, CanonicalCylinderPostcomposition.second,
    CanonicalCylinderPostcomposition.L, CanonicalCylinderPostcomposition.R,
    CanonicalCylinderPostcomposition.lp, CanonicalCylinderPostcomposition.rp,
    CanonicalCylinderPostcomposition.a0, CanonicalCylinderPostcomposition.b0,
    CanonicalCylinderPostcomposition.l, CanonicalCylinderPostcomposition.r,
    CanonicalCylinderPostcomposition.m, CanonicalCylinderPostcomposition.post,
    CanonicalCylinderPostcomposition.A, CanonicalCylinderPostcomposition.B,
    CanonicalCylinderPostcomposition.pa0, CanonicalCylinderPostcomposition.pb0,
    CanonicalCylinderPostcomposition.a1, CanonicalCylinderPostcomposition.b1.
  unfold CanonicalCylinderPostcomposition.a0, CanonicalCylinderPostcomposition.b0,
    CanonicalCylinderPostcomposition.post, CanonicalCylinderPostcomposition.m,
    PostedCanonicalCylinderEndpointPasting.chain, PostedCanonicalCylinderEndpointPasting.reverse.
  assert (evaluate_end : forall Y x i,
    pullback_cylinder_end side W Y x i =
      CylinderEndpointProjection.evaluate side W I_ Y x (Iend i)).
  { intros; now destruct side, i. }
  assert (post_binary_shape : forall x,
    CylinderEndpointProjection.binary_post side W U Y x proj =
    CylinderPostcomposition.post side W I_ U Y x proj).
  { intros; now destruct side. }
  rewrite !evaluate_end.
  try rewrite !post_binary_shape.
  destruct variance, side, endpoint; reflexivity.
Qed.

Lemma posted_canonical_mixed_endpoint_type variance side W U Y a b first last proj h (which : bool) :
  let start := match variance with Cocart => a | Cart => b end in
  let finish := match variance with Cocart => b | Cart => a end in
  let point := if which then finish else start in
  let cyl x := unary_cylinder_part side W U start finish x 0 in
  let beta x := unary_cylinder_part side W U start finish x (if which then 2 else 1) in
  posted_canonical_cylinder_endpoint_type variance side W U Y a b first last proj h which =
  Mixed.edge_type side W I_ U (cyl first) (cyl last) point (beta first) (beta last) (Iend which) Y proj
    (posted_canonical_cylinder_path variance side W U Y a b first last proj h).
Proof.
  exact (posted_endpoint_shape variance side W U Y a b first last proj
    (posted_canonical_cylinder_path variance side W U Y a b first last proj h) which).
Qed.
