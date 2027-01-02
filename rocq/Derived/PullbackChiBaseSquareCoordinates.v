(* Project both actual χ base squares to the two cone coordinates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import UnaryArrowTransport LiftCarrierFormation CanonicalCylinderEndpointCancellation CylinderEvaluationPostcomposition LastRelativeMapEquationSyntax PullbackEndpointProjectionPasting Presupposition ProductProjectionTyping ResidualFormation
  ResultTypeFormation ContractionReflexivityTyping.
From CaTTExp.Derived Require Import ChiPostMapTriple RelativeMapPathEquations ChiBaseSquareCoordinates ChiBaseTriangleProjection ChiForwardNaturality
  ChiLeftConeProjection ChiLeftCoordinates ChiRightBaseCoordinate ChiRightBaseEndpointNaturality FibrationCommaTyping
  PullbackChiBaseSquares PullbackChiInverse PullbackChiLeftProjection PullbackChiRightBaseEndpoint
  PullbackChiRoundtripCoordinates.

Module Base := PullbackChiBaseSquares.
Module Endpoints := PullbackChiRightBaseEndpoint.

Local Opaque thenm postc pre pull_sg glue.
Section Coordinates.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Context (forward first : bool).
Local Definition U := Base.U S X t G.
Local Definition V := Base.V v s S X t G.
Local Definition q := Base.q S X t G.
Local Definition a := Base.f v s S X t G.
Local Definition aq := Base.fq v s S X t G.
Local Definition u := Base.u v s S X t G.
Local Definition ell := Base.ell v s S X t G.
Local Definition cmp := Base.cmp v s S X t G.
Local Definition L := Base.L v s S X t G.
Local Definition R := Base.R v s S X t G.
Local Definition B := gen (Base.B v s S X t G) 0.
Local Definition C := if first then V else S.
Local Definition p := gen (Base.B v s S X t G) (if first then 1 else 2).
Local Definition W := gen (if forward then L else R) 0.
Local Definition J := gen (if forward then R else L) 0.
Local Definition k := if forward then Base.chi v s S X t G else Base.inv v s S X t G.
Local Definition args := Base.forward_args v s S X t G.
Local Definition f0 := if forward then Base.forward_point v s S X t G else Base.inverse_point v s S X t G.
Local Definition left := Base.left_readback v s S X t G.
Local Definition right := Base.right_readback v s S X t G.
Local Definition f1 := if forward then right else left.
Local Definition f2 := if forward then left else right.
Local Definition g0 := Endpoints.Inverse.coord S X t G first W (gen (if forward then L else R) 1) (gen (if forward then L else R) 2).
Local Definition g1 := Endpoints.Inverse.coord S X t G first J (gen (if forward then R else L) 1) (gen (if forward then R else L) 2).
Local Definition beta_L :=
  Endpoints.Inverse.beta v s S X t G first (gen L 0) (gen L 1) (gen L 2) (gen L 3).
Local Definition beta_R :=
  ChiRightBaseEndpointNaturality.beta v s U S q V a first (gen R 0) (gen R 1) (gen R 2) (gen R 4).
Local Definition e0 :=
  if forward then ChiRightBaseEndpointNaturality.beta v s U S q V a first W (gen L 1) (gen L 2) (Base.kl v s S X t G)
  else Endpoints.Inverse.beta v s S X t G first W (gen R 1) (gen R 2) (Base.wr v s S X t G).
Local Definition e1 := if forward then beta_R else beta_L.
Local Definition e2 := if forward then beta_L else beta_R.
Local Definition nf := if forward then Base.forward_first v s S X t G else Base.inverse_first v s S X t G.
Local Definition ng :=
  if forward then right_base_readback_coordinate v s U S q V u a ell first W (gen L 1) (gen L 2)
    (nth 2 args (var 0)) (Base.kl v s S X t G) (nth 0 args (var 0))
  else Endpoints.Inverse.posted_beta v s S X t G first.
Local Definition change := if forward then Base.forward_second v s S X t G else Base.inverse_second v s S X t G.
Local Definition adjusted := Endpoints.pullback_chi_base_change_coordinate v s S X t G forward first.
Local Definition naturality :=
  if forward then Endpoints.Forward.pullback_chi_forward_point_base_endpoint v s S X t G first
  else Endpoints.Inverse.pullback_chi_inverse_point_base_endpoint v s S X t G first.

Definition pullback_chi_base_square_coordinate :=
  chi_base_square_coordinate W J B C k p f0 f1 f2 g0 g1 e0 e1 e2 nf ng change forward
    (relative_final_path_comparison W J B C k p f0 f1 g0 g1 e0 e1 nf ng naturality) adjusted.
Definition pullback_chi_base_square_coordinate_type :=
  chi_base_square_coordinate_type W J B C k p f0 f1 f2 g0 g1 e1 e2 nf ng change forward.

Lemma base_square_coordinate_inputs Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ W star) /\
  derivable Σ (j_tm Γ J star) /\
  derivable Σ (j_tm Γ B star) /\
  derivable Σ (j_tm Γ C star) /\
  derivable Σ (j_tm Γ k (mapT W J)) /\
  derivable Σ (j_tm Γ p (mapT B C)) /\
  derivable Σ (j_tm Γ f0 (mapT W B)) /\
  derivable Σ (j_tm Γ f1 (mapT J B)) /\
  derivable Σ (j_tm Γ f2 (mapT W B)) /\
  derivable Σ (j_tm Γ g0 (mapT W C)) /\
  derivable Σ (j_tm Γ g1 (mapT J C)) /\
  derivable Σ (j_tm Γ e0 (eqm W C (thenm W B C f0 p) g0)) /\
  derivable Σ (j_tm Γ e1 (eqm J C (thenm J B C f1 p) g1)) /\
  derivable Σ (j_tm Γ e2 (eqm W C (thenm W B C f2 p) g0)) /\
  derivable Σ (j_tm Γ nf (eqm W B (thenm W J B k f1) f0)) /\
  derivable Σ (j_tm Γ ng (eqm W C (thenm W J C k g1) g0)) /\
  derivable Σ (j_tm Γ change (if forward then eqm W B f2 f0 else eqm W B f0 f2)) /\
  derivable Σ (j_tm Γ naturality (LastRelativeMapEquationSyntax.relative_map_equation_naturality_type
    W J B C k p f0 f1 g0 g1 e0 e1 nf ng)) /\
  derivable Σ (j_tm Γ adjusted (ChiBaseSquareCoordinates.change_type W B C p f0 f2 g0 e0 e2 change forward)).
Proof.
  intros registry St Xt tt family.
  pose proof (Endpoints.Forward.pullback_chi_forward_point_base_endpoint_typed v s S X t G first
    Σ Γ registry St Xt tt family) as ft.
  pose proof (Endpoints.Inverse.pullback_chi_inverse_point_base_endpoint_typed v s S X t G first
    Σ Γ registry St Xt tt family) as it.
  assert (nat : derivable Σ (j_tm Γ naturality (LastRelativeMapEquationSyntax.relative_map_equation_naturality_type
    W J B C k p f0 f1 g0 g1 e0 e1 nf ng))).
  { unfold naturality, k, f0, f1, nf, e0, e1, ng, g0, g1, W, J, B, C, p. destruct forward; [exact ft|exact it]. }
  destruct (Endpoints.pullback_chi_base_change_typed v s S X t G forward first
    Σ Γ registry St Xt tt family) as [change_t adjusted_t].
  assert (adjust : derivable Σ (j_tm Γ adjusted (ChiBaseSquareCoordinates.change_type W B C p f0 f2 g0 e0 e2 change forward))).
  { unfold adjusted, ChiBaseSquareCoordinates.change_type, W, f0, f2, change, g0, e0, e2, W.
    destruct forward; exact adjusted_t. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry nat)) as nat_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ nat_t) as (_ & left_t & right_t & _).
  set (start := thenm W J B k f1).
  set (post x := thenm W B C x p).
  set (post_nf := PullbackEndpointProjectionPasting.post_path W B C p start f0 nf).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W C (post start) (post f0)
    g0 post_nf e0 left_t) as [_ e0t].
  assert (e2t : derivable Σ (j_tm Γ e2 (eqm W C (post f2) g0))).
  { unfold ChiBaseSquareCoordinates.change_type in adjust.
    destruct forward.
    - pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry adjust)) as adjusted_type.
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ adjusted_type) as (_ & _ & e2t & _).
      exact e2t.
    - pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry adjust)) as adjusted_type.
      destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ adjusted_type) as (_ & route & _ & _).
      destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W C (post f0) (post f2)
        g0 _ e2 route) as [_ e2t].
      exact e2t. }
  assert (change_ok : derivable Σ (j_tm Γ change (if forward then eqm W B f2 f0 else eqm W B f0 f2))).
  { unfold change, W, f0, f2. destruct forward; exact change_t. }
  assert (nft : derivable Σ (j_tm Γ nf (eqm W B start f0))).
  { unfold start, W, B, k, J, f1, f0, nf. destruct forward.
    - pose proof (Base.pullback_chi_forward_base_square_typed v s S X t G Σ Γ registry St Xt tt family) as sq.
      exact (Logic.proj1 (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ _ _ _ _ _ _ _ sq)).
    - pose proof (Base.pullback_chi_inverse_base_square_typed v s S X t G Σ Γ registry St Xt tt family) as sq.
      exact (Logic.proj1 (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ _ _ _ _ _ _ _ sq)). }
  assert (kt : derivable Σ (j_tm Γ k (mapT W J))).
  { unfold W, J, k. destruct forward.
    - exact (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family).
    - exact (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family). }
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ registry kt))) as (_ & Jt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  assert (f1t : derivable Σ (j_tm Γ f1 (mapT J B))).
  { unfold J, f1, B. destruct forward.
    - pose proof (Base.pullback_chi_inverse_base_square_typed v s S X t G Σ Γ registry St Xt tt family) as sq.
      exact (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _
        (Logic.proj2 (term_presupposition _ _ _ _ registry sq)))).
    - pose proof (Base.pullback_chi_forward_base_square_typed v s S X t G Σ Γ registry St Xt tt family) as sq.
      exact (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _
        (Logic.proj2 (term_presupposition _ _ _ _ registry sq)))). }
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [J] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry f1t))) as (_ & Bt & _).
  pose proof (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry nft)))) as f0t.
  assert (f2t : derivable Σ (j_tm Γ f2 (mapT W B))).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry change_ok)) as shape.
    unfold W, f2, f0 in shape |- *. destruct forward.
    - exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ shape)).
    - exact (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _ shape)). }
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & qt & Vt & _ & atype & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Ut St atype qt) as aqt.
  destruct (lax_comma_generators_typed Σ Γ v s V S aq registry Vt St aqt) as (_ & p1t & p2t & _).
  assert (Ct : derivable Σ (j_tm Γ C star)) by (unfold C; destruct first; assumption).
  assert (pt : derivable Σ (j_tm Γ p (mapT B C))) by (unfold p, C; destruct first; assumption).
  assert (e1t : derivable Σ (j_tm Γ e1 (eqm J C (thenm J B C f1 p) g1))).
  { unfold J, f1 in f1t. unfold e1, g1, J, f1. destruct forward.
    - exact (Logic.proj2 (ChiRightBaseEndpointNaturality.base_pair_typed
        v s U S q V a first Σ Γ (gen R 0) (gen R 1) (gen R 2) (gen R 4)
        registry Ut St Vt qt atype f1t)).
    - destruct (left_lift_coordinate_pair_typed v s S V aq Σ Γ
        (gen L 0) (gen L 1) (thenm (gen L 0) U S (gen L 2) q)
        (pullback_chi_left_cone_arrow v s U S V a aq q cmp (gen L 0) (gen L 1) (gen L 2) (gen L 3))
        registry Vt St aqt f1t) as [comma total].
      unfold beta_L, Endpoints.Inverse.beta, ChiLeftProjectionCoordinates.beta, Endpoints.Inverse.coord, p, C.
      destruct first; assumption. }
  pose proof (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry e1t)))) as g1t.
  destruct (ChiPostMapTriple.triple_inputs Σ Γ false W C
    (post start) (thenm W J C k (thenm J B C f1 p)) (thenm W J C k g1) g0
    (assoc3 W J B C k f1 p) (wh W J C k (thenm J B C f1 p) g1 e1) ng right_t)
    as (_ & _ & _ & g0t & _ & _ & ngt).
  repeat split; assumption.
Qed.

Theorem pullback_chi_base_square_coordinate_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_base_square_coordinate pullback_chi_base_square_coordinate_type).
Proof.
  intros registry St Xt tt family.
  destruct (base_square_coordinate_inputs Σ Γ registry St Xt tt family) as
    (Wt & Jt & Bt & Ct & kt & pt & f0t & f1t & f2t & g0t & g1t & e0t & e1t & e2t & nft & ngt & change_t & nat & adjust).
  pose proof (relative_final_path_comparison_typed Σ Γ W J B C k p f0 f1 g0 g1 e0 e1 nf ng naturality
    registry Wt Jt Bt Ct kt pt f1t g0t g1t e1t ngt nat) as final.
  exact (chi_base_square_coordinate_typed Σ Γ W J B C k p f0 f1 f2 g0 g1 e0 e1 e2 nf ng change forward
    _ adjusted Wt Jt Bt Ct kt pt f0t f1t f2t g0t g1t e0t e1t e2t nft ngt change_t final adjust).
Qed.
End Coordinates.
