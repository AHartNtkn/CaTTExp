(* Both projections of the first directed-arrow return along the actual coordinate βs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderPostcomposition BinaryPullbackMixedEndpoint BinaryPullbackSquarePath CylinderEndpointProjection DirectedPullbackCylinder
  EqualityTelescopeFormation FibrationUnaryWhiskering ProductProjectionTyping Presupposition PullbackFormation
  CanonicalCylinderContractionEndpoints PullbackLiftTotalArrow PostedCanonicalCylinderEndpoint PostedCanonicalCylinderPath ResidualFormation ResultTypeFormation TensorUnit UnaryCanonicalCylinder.
From CaTTExp.Derived Require Import ChiRightCoordinatePostcomposition PostedLiftReturnBridge PullbackChiBaseSquares
  PullbackChiRightFirstBaseReturn PullbackChiRightOriginalTotalReturn PullbackChiRightFields
  PullbackChiLeftProjection PullbackChiInverse PullbackChiRightProjection PullbackChiRoundtripCoordinates RightBaseFactorReturn.
Module Raw := PullbackChiRoundtripCoordinates.
Module Project := PullbackChiRightProjection.
Local Opaque thenm postc glue pre.
Local Lemma endpoints_in_order Σ Γ v W U a b :
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ (match v with Cocart => a | Cart => b end) (mapT W U)) /\
  derivable Σ (j_tm Γ (match v with Cocart => b | Cart => a end) (mapT W U)).
Proof. destruct v; auto. Qed.

Local Lemma inputs_in_order Σ Γ s W :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ I_ star) ->
  derivable Σ (j_tm Γ (match s with After => W | Before => I_ end) star) /\
  derivable Σ (j_tm Γ (match s with After => I_ | Before => W end) star).
Proof. destruct s; auto. Qed.

Section Projections.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Project.W v s S X t G.
Local Definition U := Project.U S X t G.
Local Definition E := Project.E G.
Local Definition V := Project.V v s S X t G.
Local Definition h := Project.h v s S X t G.
Local Definition u := Project.u v s S X t G.
Local Definition a := thenm W V U h u.
Local Definition b := Project.z v s S X t G.
Local Definition m := Project.m v s S X t G.
Local Definition f := thenm W (Raw.A v s S X t G) W (Raw.g v s S X t G) (Raw.f v s S X t G).
Local Definition l := post_chi_coordinate W W V U f h u h (pullback_chi_roundtrip_coordinate v s S X t G false true).
Local Definition r := pullback_chi_roundtrip_coordinate v s S X t G false false.
Local Definition X' (total : bool) := if total then E else S.
Local Definition p' (total : bool) := if total then Project.e S X t G else Project.q S X t G.
Local Definition compare (total : bool) := if total then pullback_chi_right_original_total_return v s S X t G
  else pullback_chi_right_first_base_return v s S X t G.

Definition pullback_chi_right_arrow_return_projection total :=
  posted_lift_return_bridge v s W W U (X' total) f (p' total) a b a b l r m m (compare total).
Definition pullback_chi_right_arrow_return_projection_type total :=
  posted_lift_return_bridge_type v s W W U (X' total) f (p' total) a b a b l r m m.
Local Definition a' := thenm W W U f a.
Local Definition b' := thenm W W U f b.
Local Definition before := pre_lift_cell v s W W U f a b m.
Local Definition after := PullbackLiftTotalArrow.move_lift_leg v s W U a b a' b' l r m.

Definition pullback_chi_right_cylinder_return_projection total :=
  posted_canonical_cylinder_path v s W U (X' total) a' b' before after (p' total)
    (pullback_chi_right_arrow_return_projection total).
Definition pullback_chi_right_cylinder_return_projection_type total :=
  posted_canonical_cylinder_path_type v s W U (X' total) a' b' before after (p' total).

Local Definition first_input := match s with After => W | Before => I_ end.
Local Definition second_input := match s with After => I_ | Before => W end.
Local Definition start := match v with Cocart => a' | Cart => b' end.
Local Definition finish := match v with Cocart => b' | Cart => a' end.
Local Definition before_cylinder := unary_cylinder_part s W U start finish before 0.
Local Definition after_cylinder := unary_cylinder_part s W U start finish after 0.
Local Definition p := part_of G 1.
Local Definition sq := gen (pull_sg E S X p t) 3.
Local Definition mixed_route :=
  binary_pullback_square_path_route first_input second_input U E S X (p' true) (p' false) p t sq
    before_cylinder after_cylinder (pullback_chi_right_cylinder_return_projection true)
    (pullback_chi_right_cylinder_return_projection false).
Local Definition mixed_route_type :=
  binary_pullback_square_path_route_type first_input second_input U E S X (p' true) (p' false) p t
    before_cylinder after_cylinder.

Definition pullback_chi_right_cylinder_mixed_type := eqT mixed_route_type (mixed_route true) (mixed_route false).

Local Lemma input_shape : cylinder_inputs s W = (first_input :: second_input :: nil)%list.
Proof. unfold first_input, second_input; now destruct s. Qed.
Local Lemma projection_shape total :
  pullback_chi_right_cylinder_return_projection_type total =
    eqT (maps (first_input :: second_input :: nil) (X' total))
      (binary_comp first_input second_input U (X' total) before_cylinder (p' total))
      (binary_comp first_input second_input U (X' total) after_cylinder (p' total)).
Proof.
  unfold pullback_chi_right_cylinder_return_projection_type, posted_canonical_cylinder_path_type.
  rewrite input_shape.
  unfold PostedCanonicalCylinderPath.post_cylinder, PostedCanonicalCylinderPath.cylinder.
  assert (post_shape : forall Z y proj,
    CylinderEndpointProjection.binary_post s W U Z y proj = binary_comp first_input second_input U Z y proj).
  { unfold first_input, second_input. now destruct s. }
  now rewrite !post_shape.
Qed.

Definition pullback_chi_right_cylinder_return_endpoint total which :=
  posted_canonical_cylinder_endpoint v s W U (X' total) a' b' before after (p' total)
    (pullback_chi_right_arrow_return_projection total) which.
Definition pullback_chi_right_cylinder_return_endpoint_type total which :=
  posted_canonical_cylinder_endpoint_type v s W U (X' total) a' b' before after (p' total)
    (pullback_chi_right_arrow_return_projection total) which.

Local Definition common_end (which : bool) := if which then finish else start.
Local Definition before_beta (which : bool) :=
  unary_cylinder_part s W U start finish before (if which then 2 else 1).
Local Definition after_beta (which : bool) :=
  unary_cylinder_part s W U start finish after (if which then 2 else 1).
Local Definition beta_type c which :=
  eqm W U (CylinderEndpointProjection.evaluate s W I_ U c (Iend which)) (common_end which).

Local Lemma right_return_projection_data_typed total Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  (forall which, derivable Σ (j_tm Γ (pullback_chi_right_cylinder_return_endpoint total which)
    (pullback_chi_right_cylinder_return_endpoint_type total which))) /\
  (forall which,
    derivable Σ (j_tm Γ (before_beta which) (beta_type before_cylinder which)) /\
    derivable Σ (j_tm Γ (after_beta which) (beta_type after_cylinder which))) /\
  (derivable Σ (j_tm Γ (pullback_chi_right_arrow_return_projection total) (pullback_chi_right_arrow_return_projection_type total)) /\
  derivable Σ (j_tm Γ (pullback_chi_right_cylinder_return_projection total) (pullback_chi_right_cylinder_return_projection_type total)) /\
  derivable Σ (j_tm Γ before_cylinder (maps (cylinder_inputs s W) U)) /\
  derivable Σ (j_tm Γ after_cylinder (maps (cylinder_inputs s W) U))).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & ht & bt & mt & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & _ & _ & Vt & ut & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & _ & _ & _ & et & _).
  destruct (PullbackChiBaseSquares.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & qt & _).
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (Raw.A v s S X t G))
    (Logic.proj2 (term_presupposition _ _ _ _ registry it))) as (_ & Jt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt it ft) as composite_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht ut) as atype.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ false true registry St Xt tt family) as ht_return.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ false false registry St Xt tt family) as r_t.
  pose proof (RightBaseFactorReturn.posted_coordinate_typed Σ Γ W W V U f h u h _
    registry Wt Wt Vt Ut composite_t ht ut ht ht_return) as l_t.
  assert (leg : derivable Σ (j_tm Γ (p' total) (mapT U (X' total)))) by (unfold p', X'; destruct total; assumption).
  assert (env : derivable Σ (j_tm Γ (X' total) star)) by (unfold X'; destruct total; assumption).
  assert (cmp_t : derivable Σ (j_tm Γ (compare total)
    (eqT (arrv v s W (X' total) (PostedLiftReturnBridge.nested W W U (X' total) f (p' total) a)
      (PostedLiftReturnBridge.nested W W U (X' total) f (p' total) b))
      (PostedLiftReturnBridge.arrow2 v s W W U (X' total) f (p' total) a b m)
      (PostedLiftReturnBridge.returned_on_nested v s W W U (X' total) f (p' total) a b a b l r m)))).
  { unfold X', p', compare. destruct total.
    - exact (pullback_chi_right_original_total_return_typed v s S X t G Σ Γ registry St Xt tt family).
    - exact (pullback_chi_right_first_base_return_typed v s S X t G Σ Γ registry St Xt tt family). }
  pose proof (posted_lift_return_bridge_typed v s W W U (X' total) f (p' total) a b a b l r m m (compare total) Σ Γ
    registry Wt Wt Ut env composite_t leg atype bt atype bt l_t r_t mt mt cmp_t) as directed.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Ut composite_t atype) as a't.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Ut composite_t bt) as b't.
  pose proof (pre_lift_cell_typed Σ Γ v s W W U f a b m registry Wt Wt Ut composite_t atype bt mt) as before_t.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W U a b a' b' l r m Wt Ut atype bt a't b't l_t r_t mt) as after_t.
  split.
  { intro which.
    exact (posted_canonical_cylinder_endpoint_typed v s W U (X' total) a' b' before after (p' total)
      (pullback_chi_right_arrow_return_projection total) which Σ Γ registry Wt Ut env a't b't before_t after_t leg directed). }
  destruct (endpoints_in_order Σ Γ v W U a' b' a't b't) as [start_t finish_t].
  assert (arrow_type : arrv v s W U a' b' = cellT s W U start finish) by (unfold start, finish; now destruct v).
  pose proof (posted_canonical_cylinder_path_typed v s W U (X' total) a' b' before after (p' total)
    (pullback_chi_right_arrow_return_projection total) Σ Γ registry Wt Ut env a't b't before_t after_t leg directed) as cylinder_t.
  change (derivable Σ (j_tm Γ before (arrv v s W U a' b'))) in before_t.
  change (derivable Σ (j_tm Γ after (arrv v s W U a' b'))) in after_t.
  rewrite arrow_type in before_t, after_t.
  destruct (unary_canonical_cylinder_typed Σ Γ s W U start finish before registry Wt Ut start_t finish_t before_t)
    as (before_map & before_start & before_finish & _).
  destruct (unary_canonical_cylinder_typed Σ Γ s W U start finish after registry Wt Ut start_t finish_t after_t)
    as (after_map & after_start & after_finish & _).
  split.
  - intro which. unfold before_beta, after_beta, beta_type, common_end, before_cylinder, after_cylinder.
    destruct s, which; split; first [exact before_start | exact before_finish | exact after_start | exact after_finish].
  - exact (conj directed (conj cylinder_t (conj before_map after_map))).

Qed.

Local Lemma right_return_projections_typed total Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_arrow_return_projection total) (pullback_chi_right_arrow_return_projection_type total)) /\
  derivable Σ (j_tm Γ (pullback_chi_right_cylinder_return_projection total) (pullback_chi_right_cylinder_return_projection_type total)) /\
  derivable Σ (j_tm Γ before_cylinder (maps (cylinder_inputs s W) U)) /\
  derivable Σ (j_tm Γ after_cylinder (maps (cylinder_inputs s W) U)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj2 (Logic.proj2 (right_return_projection_data_typed total Σ Γ registry St Xt tt family))).
Qed.

Theorem pullback_chi_right_cylinder_return_endpoint_typed total which Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_cylinder_return_endpoint total which)
    (pullback_chi_right_cylinder_return_endpoint_type total which)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (right_return_projection_data_typed total Σ Γ registry St Xt tt family) which).
Qed.

Theorem pullback_chi_right_arrow_return_projection_typed total Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_arrow_return_projection total) (pullback_chi_right_arrow_return_projection_type total)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (right_return_projections_typed total Σ Γ registry St Xt tt family)).
Qed.

Theorem pullback_chi_right_cylinder_return_projection_typed total Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_cylinder_return_projection total) (pullback_chi_right_cylinder_return_projection_type total)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (right_return_projections_typed total Σ Γ registry St Xt tt family))).
Qed.
Theorem pullback_chi_right_cylinder_mixed_type_formed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_ty Γ pullback_chi_right_cylinder_mixed_type).
Proof.
  intros registry St Xt tt family.
  destruct (right_return_projections_typed true Σ Γ registry St Xt tt family) as (_ & ep & before_t & after_t).
  pose proof (pullback_chi_right_cylinder_return_projection_typed false Σ Γ registry St Xt tt family) as qp.
  rewrite projection_shape in ep, qp. rewrite input_shape in before_t, after_t.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Et & _ & _ & pt & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & _ & _ & _ & et & _).
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt sqt].
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as (It & _).
  destruct (inputs_in_order Σ Γ s W Wt It) as [At Bt].
  pose proof (fun first => binary_pullback_square_path_route_typed first_input second_input U E S X
    (p' true) (p' false) p t sq before_cylinder after_cylinder
    (pullback_chi_right_cylinder_return_projection true) (pullback_chi_right_cylinder_return_projection false)
    Σ Γ first registry At Bt Ut Et St Xt et qt pt tt sqt before_t after_t ep qp) as route.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry (route true))) as form.
  exact (equality_type_formation_at_last_gap _ _ _ _ _ form (route true) (route false)).
Qed.
Definition pullback_chi_right_cylinder_mixed_endpoint_type which :=
  BinaryPullbackMixedEndpoint.binary_pullback_mixed_endpoint_type s W I_ U E S X (p' true) (p' false) p t sq
    before_cylinder after_cylinder (pullback_chi_right_cylinder_return_projection true)
    (pullback_chi_right_cylinder_return_projection false) (Iend which).

Definition pullback_chi_right_cylinder_mixed_endpoint which :=
  BinaryPullbackMixedEndpoint.binary_pullback_mixed_endpoint s W I_ U E S X (p' true) (p' false) p t sq
    before_cylinder after_cylinder (common_end which) (before_beta which) (after_beta which)
    (pullback_chi_right_cylinder_return_projection true) (pullback_chi_right_cylinder_return_projection false) (Iend which)
    (pullback_chi_right_cylinder_return_endpoint true which) (pullback_chi_right_cylinder_return_endpoint false which).

Local Lemma evaluate_end Y x which :
  pullback_cylinder_end s W Y x which = CylinderEndpointProjection.evaluate s W I_ Y x (Iend which).
Proof. now destruct s, which. Qed.

Local Lemma post_binary_shape Y f x :
  CylinderEndpointProjection.binary_post s W U Y x f = CylinderPostcomposition.post s W I_ U Y x f.
Proof. now destruct s. Qed.

Local Lemma leg_endpoint_shape total which :
  pullback_chi_right_cylinder_return_endpoint_type total which =
  BinaryPullbackMixedEndpoint.edge_type s W I_ U before_cylinder after_cylinder (common_end which)
    (before_beta which) (after_beta which) (Iend which) (X' total) (p' total)
    (pullback_chi_right_cylinder_return_projection total).
Proof.
  unfold pullback_chi_right_cylinder_return_endpoint_type,
    posted_canonical_cylinder_endpoint_type, PostedCanonicalCylinderEndpointPasting.conclusion,
    BinaryPullbackMixedEndpoint.edge_type, BinaryPullbackMixedEndpoint.edge_end,
    BinaryPullbackMixedEndpoint.local_beta,
    BinaryPullbackMixedEndpoint.common, BinaryPullbackMixedEndpoint.local_end,
    BinaryPullbackMixedEndpoint.post_eq, common_end, before_beta, after_beta, before_cylinder, after_cylinder,
    PostedCanonicalCylinderPath.post_cylinder, PostedCanonicalCylinderPath.cylinder,
    CanonicalCylinderContractionEndpoints.supplied, CanonicalCylinderContractionEndpoints.select,
    start, finish, PostedCanonicalCylinderPath.start, PostedCanonicalCylinderPath.finish,
    PostedCanonicalCylinderPath.start', PostedCanonicalCylinderPath.finish'.
  unfold PostedCanonicalCylinderPath.start, PostedCanonicalCylinderPath.finish,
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
    CanonicalCylinderPostcomposition.post, CanonicalCylinderPostcomposition.m.
  rewrite !evaluate_end, !post_binary_shape.
  unfold pullback_chi_right_cylinder_return_projection,
    PostedCanonicalCylinderEndpointPasting.chain, PostedCanonicalCylinderEndpointPasting.reverse.
  destruct v, s, which; reflexivity.
Qed.

Theorem pullback_chi_right_cylinder_mixed_endpoint_typed Σ Γ which :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_cylinder_mixed_endpoint which)
    (pullback_chi_right_cylinder_mixed_endpoint_type which)).
Proof.
  intros registry St Xt tt family.
  destruct (right_return_projection_data_typed true Σ Γ registry St Xt tt family)
    as (end_E & both_beta & _ & leg_E & before_t & after_t).
  destruct (both_beta which) as [mb nb].
  pose proof (pullback_chi_right_cylinder_return_projection_typed false Σ Γ registry St Xt tt family) as leg_S.
  pose proof (pullback_chi_right_cylinder_return_endpoint_typed false which Σ Γ registry St Xt tt family) as end_S.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Et & _ & _ & pt & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & _ & _ & _ & et & _).
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry Et St Xt pt tt) as [qt sqt].
  destruct (free_arrow_typed Σ Γ (term_context _ _ _ _ Wt)) as [It [ends _]].
  pose proof (term_presupposition _ _ _ _ registry mb) as [_ endpoint_type].
  change (derivable Σ (j_ty Γ (cell Eq 1 (mapT W U)
    (CylinderEndpointProjection.evaluate s W I_ U before_cylinder (Iend which)) (common_end which)))) in endpoint_type.
  pose proof (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _ endpoint_type)) as zt.
  rewrite projection_shape in leg_E, leg_S.
  assert (input_def : cylinder_inputs s W = CylinderEndpointProjection.shape s W I_) by now destruct s.
  rewrite input_def in before_t, after_t.
  rewrite <- input_shape in leg_E, leg_S.
  rewrite input_def in leg_E, leg_S.
  assert (post_shape : forall Y f x, binary_comp first_input second_input U Y x f =
    CylinderPostcomposition.post s W I_ U Y x f) by (intros; unfold first_input, second_input; now destruct s).
  rewrite !post_shape in leg_E, leg_S.
  pose proof (end_E which) as end_E_point.
  rewrite leg_endpoint_shape in end_E_point, end_S.
  exact (BinaryPullbackMixedEndpoint.binary_pullback_mixed_endpoint_typed s W I_ U E S X (p' true) (p' false) p t sq
    before_cylinder after_cylinder (common_end which) (before_beta which) (after_beta which)
    (pullback_chi_right_cylinder_return_projection true) (pullback_chi_right_cylinder_return_projection false) (Iend which)
    Σ Γ registry Wt It Ut Et St Xt et qt pt tt sqt (ends which) zt
    (pullback_chi_right_cylinder_return_endpoint true which) (pullback_chi_right_cylinder_return_endpoint false which)
    before_t after_t mb nb leg_E leg_S end_E_point end_S).
Qed.
End Projections.
