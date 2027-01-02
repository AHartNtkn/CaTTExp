(* Both left binary mixed routes give the same evaluated endpoint path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPullbackMixedEndpoint CanonicalCylinderContractionEndpoints CanonicalCylinderPostcomposition CylinderEndpointProjection
  Presupposition ProductProjectionTyping PullbackFormation ResidualFormation ResultTypeFormation UnaryCanonicalCylinder DirectedPullbackCylinder PostedCanonicalCylinderEndpoint PostedCanonicalCylinderEndpointPasting PostedCanonicalCylinderPath TensorUnit.
From CaTTExp.Derived Require Import PullbackChiBaseSquares PullbackChiLeftCylinderReturnProjections
  PullbackChiLeftProjection PullbackChiRightProjection.
Import ListNotations.
Module Left := PullbackChiLeftCylinderReturnProjections.
Module Mixed := BinaryPullbackMixedEndpoint.
Local Opaque thenm pre postc glue.
Section Endpoint.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (which : bool).
Local Definition W := Left.W v s S X t G.
Local Definition U := Left.U S X t G.
Local Definition E := Left.E G.
Local Definition m := Left.before_cylinder v s S X t G.
Local Definition n := Left.after_cylinder v s S X t G.
Local Definition z := Left.point v s S X t G which.
Local Definition mb := Left.end_beta v s S X t G (Left.before v s S X t G) which.
Local Definition nb := Left.end_beta v s S X t G (Left.after v s S X t G) which.
Local Definition e := PullbackChiLeftProjection.e S X t G.
Local Definition q := PullbackChiBaseSquares.q S X t G.
Local Definition p := Left.p G.
Local Definition sq := Left.sq S X t G.
Local Definition pe := pullback_chi_left_cylinder_return_projection v s S X t G true.
Local Definition pq := pullback_chi_left_cylinder_return_projection v s S X t G false.
Local Definition ne := pullback_chi_left_cylinder_return_endpoint v s S X t G true which.
Local Definition nq := pullback_chi_left_cylinder_return_endpoint v s S X t G false which.
Local Definition j := Iend which.

Definition pullback_chi_left_cylinder_mixed_endpoint :=
  binary_pullback_mixed_endpoint s W I_ U E S X e q p t sq m n z mb nb pe pq j ne nq.
Definition pullback_chi_left_cylinder_mixed_endpoint_type :=
  binary_pullback_mixed_endpoint_type s W I_ U E S X e q p t sq m n pe pq j.

Local Lemma beta_shape arrow :
  Left.beta_type v s S X t G arrow which =
  eqm W U (CylinderEndpointProjection.evaluate s W I_ U
    (unary_cylinder_part s W U (Left.start v s S X t G) (Left.finish v s S X t G) arrow 0) j) z.
Proof. unfold Left.beta_type, j, z, W, U. now destruct s, which. Qed.

Local Transparent postc glue.
Local Lemma posted_endpoint_shape variance side W0 U0 Y0 a b first last proj path (endpoint : bool) :
  let start := match variance with Cocart => a | Cart => b end in
  let finish := match variance with Cocart => b | Cart => a end in
  let point := if endpoint then finish else start in
  let cyl x := unary_cylinder_part side W0 U0 start finish x 0 in
  let beta x := unary_cylinder_part side W0 U0 start finish x (if endpoint then 2 else 1) in
  let post x := PostedCanonicalCylinderPath.post_cylinder variance side W0 U0 Y0 a b proj x in
  let actual := CylinderEndpointProjection.evaluated_equation side W0 I_ Y0 (post first) (post last) path (Iend endpoint) in
  PostedCanonicalCylinderEndpointPasting.conclusion W0 Y0 (if endpoint then thenm W0 U0 Y0 finish proj else thenm W0 U0 Y0 start proj)
    (CylinderEndpointProjection.evaluate side W0 I_ Y0 (post first) (Iend endpoint))
    (CylinderEndpointProjection.evaluate side W0 I_ Y0 (post last) (Iend endpoint))
    (CanonicalCylinderContractionEndpoints.supplied side W0 U0 Y0 start finish first proj endpoint)
    (CanonicalCylinderContractionEndpoints.supplied side W0 U0 Y0 start finish last proj endpoint) actual =
  Mixed.edge_type side W0 I_ U0 (cyl first) (cyl last) point (beta first) (beta last) (Iend endpoint) Y0 proj path.
Proof.
  cbv beta zeta.
  unfold PostedCanonicalCylinderEndpointPasting.conclusion, Mixed.edge_type, Mixed.edge_end,
    Mixed.local_beta, Mixed.local_end, Mixed.common, Mixed.post_eq.
  assert (post_shape : forall x,
    PostedCanonicalCylinderPath.post_cylinder variance side W0 U0 Y0 a b proj x =
    CylinderPostcomposition.post side W0 I_ U0 Y0
      (unary_cylinder_part side W0 U0 (match variance with Cocart => a | Cart => b end)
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
    pullback_cylinder_end side W0 Y x i =
      CylinderEndpointProjection.evaluate side W0 I_ Y x (Iend i)).
  { intros; now destruct side, i. }
  assert (post_binary_shape : forall x,
    CylinderEndpointProjection.binary_post side W0 U0 Y0 x proj =
    CylinderPostcomposition.post side W0 I_ U0 Y0 x proj).
  { intros; now destruct side. }
  rewrite !evaluate_end.
  try rewrite !post_binary_shape.
  destruct variance, side, endpoint; reflexivity.
Qed.

Local Opaque postc glue.
Local Lemma left_endpoint_shape total :
  pullback_chi_left_cylinder_return_endpoint_type v s S X t G total which =
  Mixed.edge_type s W I_ U m n z mb nb j (Left.T S G total) (Left.q S X t G total)
    (pullback_chi_left_cylinder_return_projection v s S X t G total).
Proof.
  exact (posted_endpoint_shape v s W U (Left.T S G total)
    (Left.a' v s S X t G) (Left.b' v s S X t G)
    (Left.before v s S X t G) (Left.after v s S X t G) (Left.q S X t G total)
    (pullback_chi_left_cylinder_return_projection v s S X t G total) which).
Qed.

Theorem pullback_chi_left_cylinder_mixed_endpoint_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_cylinder_mixed_endpoint pullback_chi_left_cylinder_mixed_endpoint_type).
Proof.
  intros registry St Xt tt family.
  destruct (Left.left_return_projection_data_typed v s S X t G true Σ Γ registry St Xt tt family)
    as (eps & ends & _ & ep & mt & nt).
  destruct (ends which) as [mbt nbt].
  pose proof (pullback_chi_left_cylinder_return_projection_typed v s S X t G false Σ Γ registry St Xt tt family) as qpt.
  pose proof (eps which) as ne_t.
  pose proof (pullback_chi_left_cylinder_return_endpoint_typed v s S X t G false which Σ Γ registry St Xt tt family) as nq_t.
  rewrite !beta_shape in mbt, nbt.
  rewrite left_endpoint_shape in ne_t, nq_t.
  assert (shape : cylinder_inputs s W = CylinderEndpointProjection.shape s W I_) by now destruct s.
  unfold W in shape.
  rewrite shape in mt, nt.
  rewrite Left.projection_shape in ep, qpt.
  rewrite <- Left.input_shape in ep, qpt.
  rewrite shape in ep, qpt.
  assert (post_shape : forall Y f x,
    binary_comp (Left.first_input v s S X t G) (Left.second_input v s S X t G) U Y x f =
      CylinderPostcomposition.post s W I_ U Y x f).
  { intros. unfold Left.first_input, Left.second_input, W. now destruct s. }
  rewrite !post_shape in ep, qpt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ (CylinderEndpointProjection.shape s W I_) U)
    (Logic.proj2 (term_presupposition _ _ _ _ registry mt))) as (_ & Ut & inputs).
  assert (Wt : derivable Σ (j_tm Γ W star)) by (destruct s; [exact (Forall_inv inputs)|exact (Forall_inv (Forall_inv_tail inputs))]).
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & pts & _).
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & et & _).
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt sqt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mbt)) as shape_m.
  apply typed_cell_endpoints in shape_m as [_ zt].
  exact (binary_pullback_mixed_endpoint_typed s W I_ U E S X e q p t sq m n z mb nb pe pq j
    Σ Γ registry Wt It Ut Et St Xt et qt pt tt sqt (pts which) zt ne nq mt nt mbt nbt ep qpt ne_t nq_t).
Qed.
End Endpoint.
