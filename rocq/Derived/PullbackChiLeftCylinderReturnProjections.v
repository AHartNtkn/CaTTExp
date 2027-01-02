(* Both projections of the left directed-arrow return along the actual coordinate βs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPullbackSquarePath CylinderEndpointProjection DirectedPullbackCylinder
  EqualityTelescopeFormation FibrationUnaryWhiskering ProductProjectionTyping Presupposition PullbackFormation
  PullbackLiftTotalArrow PostedCanonicalCylinderEndpoint PostedCanonicalCylinderPath ResidualFormation ResultTypeFormation TensorUnit UnaryCanonicalCylinder.
Import ListNotations.
From CaTTExp.Derived Require Import ChiRightCoordinatePostcomposition PostedLiftReturnBridge PullbackChiBaseSquares
  PullbackChiLeftBaseReturn PullbackChiLeftTotalReturn FibrationCommaTyping
  PullbackChiLeftProjection PullbackChiInverse PullbackChiRightProjection PullbackChiRoundtripCoordinates RightBaseFactorReturn.
Module Base := PullbackChiBaseSquares.
Local Opaque thenm postc glue pre.
Local Lemma endpoints_in_order Σ Γ v W U a b :
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ (match v with Cocart => a | Cart => b end) (mapT W U)) /\
  derivable Σ (j_tm Γ (match v with Cocart => b | Cart => a end) (mapT W U)).
Proof. destruct v; auto. Qed.

Section Projections.
Context (v : sign) (s : side) (S X t : tm) (G : list tm) (total : bool).
Local Definition W := Base.Wl v s S X t G.
Local Definition H := Base.Wr v s S X t G.
Local Definition U := Base.U S X t G.
Local Definition V := Base.V v s S X t G.
Local Definition h := Base.hl v s S X t G.
Local Definition u := Base.f v s S X t G.
Local Definition a := thenm W V U h u.
Local Definition b := Base.zl v s S X t G.
Local Definition m := Base.wl v s S X t G.
Local Definition f := thenm W H W (Base.chi v s S X t G) (Base.inv v s S X t G).
Local Definition l := post_chi_coordinate W W V U f h u h (pullback_chi_roundtrip_coordinate v s S X t G true true).
Local Definition r := pullback_chi_roundtrip_coordinate v s S X t G true false.
Local Definition E := PullbackChiLeftProjection.E G.
Local Definition T := if total then E else S.
Local Definition q := if total then PullbackChiLeftProjection.e S X t G else Base.q S X t G.
Local Definition compare := if total then pullback_chi_left_total_return v s S X t G
  else pullback_chi_left_base_return v s S X t G.

Definition pullback_chi_left_arrow_return_projection :=
  posted_lift_return_bridge v s W W U T f q a b a b l r m m compare.
Definition pullback_chi_left_arrow_return_projection_type :=
  posted_lift_return_bridge_type v s W W U T f q a b a b l r m m.
Local Definition a' := thenm W W U f a.
Local Definition b' := thenm W W U f b.
Local Definition before := pre_lift_cell v s W W U f a b m.
Local Definition after := PullbackLiftTotalArrow.move_lift_leg v s W U a b a' b' l r m.

Definition pullback_chi_left_cylinder_return_projection :=
  posted_canonical_cylinder_path v s W U T a' b' before after q
    (pullback_chi_left_arrow_return_projection).
Definition pullback_chi_left_cylinder_return_projection_type :=
  posted_canonical_cylinder_path_type v s W U T a' b' before after q.

Local Definition start := match v with Cocart => a' | Cart => b' end.
Local Definition finish := match v with Cocart => b' | Cart => a' end.
Local Definition first_input := match s with After => W | Before => I_ end.
Local Definition second_input := match s with After => I_ | Before => W end.
Local Definition before_cylinder := unary_cylinder_part s W U start finish before 0.
Local Definition after_cylinder := unary_cylinder_part s W U start finish after 0.

Local Lemma input_shape : cylinder_inputs s W = (first_input :: second_input :: nil)%list.
Proof. unfold first_input, second_input; now destruct s. Qed.
Local Lemma projection_shape :
  pullback_chi_left_cylinder_return_projection_type =
    eqT (maps (first_input :: second_input :: nil) (T))
      (binary_comp first_input second_input U (T) before_cylinder (q))
      (binary_comp first_input second_input U (T) after_cylinder (q)).
Proof.
  unfold pullback_chi_left_cylinder_return_projection_type, posted_canonical_cylinder_path_type.
  rewrite input_shape.
  unfold PostedCanonicalCylinderPath.post_cylinder, PostedCanonicalCylinderPath.cylinder.
  assert (post_shape : forall Z y proj,
    CylinderEndpointProjection.binary_post s W U Z y proj = binary_comp first_input second_input U Z y proj).
  { unfold first_input, second_input. now destruct s. }
  now rewrite !post_shape.
Qed.

Local Definition point (which : bool) := if which then finish else start.
Local Definition end_beta arrow (which : bool) := unary_cylinder_part s W U start finish arrow (if which then 2 else 1).
Local Definition beta_type arrow which := eqm W U
  (pullback_cylinder_end s W U (unary_cylinder_part s W U start finish arrow 0) which) (point which).

Definition pullback_chi_left_cylinder_return_endpoint which :=
  posted_canonical_cylinder_endpoint v s W U T a' b' before after q
    pullback_chi_left_arrow_return_projection which.
Definition pullback_chi_left_cylinder_return_endpoint_type which :=
  posted_canonical_cylinder_endpoint_type v s W U T a' b' before after q
    pullback_chi_left_arrow_return_projection which.

Local Lemma left_return_projection_data_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  (forall which, derivable Σ (j_tm Γ (pullback_chi_left_cylinder_return_endpoint which)
    (pullback_chi_left_cylinder_return_endpoint_type which))) /\
  ((forall which, derivable Σ (j_tm Γ (end_beta before which) (beta_type before which)) /\
    derivable Σ (j_tm Γ (end_beta after which) (beta_type after which))) /\
  (derivable Σ (j_tm Γ (pullback_chi_left_arrow_return_projection) (pullback_chi_left_arrow_return_projection_type)) /\
  derivable Σ (j_tm Γ (pullback_chi_left_cylinder_return_projection) (pullback_chi_left_cylinder_return_projection_type)) /\
  derivable Σ (j_tm Γ before_cylinder (maps (cylinder_inputs s W) U)) /\
  derivable Σ (j_tm Γ after_cylinder (maps (cylinder_inputs s W) U)))).
Proof.
  intros registry St Xt tt family.
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Ut & qt & Vt & _ & ut & _).
  destruct (lax_comma_generators_typed Σ Γ v s V U u registry Vt Ut ut) as (Wt & ht & bt & mt).
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Jt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt ft it) as composite_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht ut) as atype.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ true true registry St Xt tt family) as ht_return.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ true false registry St Xt tt family) as r_t.
  pose proof (RightBaseFactorReturn.posted_coordinate_typed Σ Γ W W V U f h u h _
    registry Wt Wt Vt Ut composite_t ht ut ht ht_return) as l_t.
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G
    Σ Γ registry St Xt tt family) as (_ & Et & _ & _ & _ & et & _).
  assert (Tt : derivable Σ (j_tm Γ T star)) by (unfold T, q; destruct total; assumption).
  assert (proj_t : derivable Σ (j_tm Γ q (mapT U T))) by (unfold T, q; destruct total; assumption).
  assert (cmp_t : derivable Σ (j_tm Γ compare
    (eqT (arrv v s W T (PostedLiftReturnBridge.nested W W U T f q a) (PostedLiftReturnBridge.nested W W U T f q b))
      (PostedLiftReturnBridge.arrow2 v s W W U T f q a b m)
      (PostedLiftReturnBridge.returned_on_nested v s W W U T f q a b a b l r m)))).
  { unfold compare, T, q. destruct total.
    - exact (pullback_chi_left_total_return_typed v s S X t G Σ Γ registry St Xt tt family).
    - exact (pullback_chi_left_base_return_typed v s S X t G Σ Γ registry St Xt tt family). }
  pose proof (posted_lift_return_bridge_typed v s W W U T f q a b a b l r m m compare Σ Γ
    registry Wt Wt Ut Tt composite_t proj_t atype bt atype bt l_t r_t mt mt cmp_t) as directed.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Ut composite_t atype) as a't.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Ut composite_t bt) as b't.
  pose proof (pre_lift_cell_typed Σ Γ v s W W U f a b m registry Wt Wt Ut composite_t atype bt mt) as before_t.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W U a b a' b' l r m Wt Ut atype bt a't b't l_t r_t mt) as after_t.
  split.
  { intro which.
    exact (posted_canonical_cylinder_endpoint_typed v s W U T a' b' before after q
      pullback_chi_left_arrow_return_projection which Σ Γ registry Wt Ut Tt a't b't before_t after_t proj_t directed). }
  destruct (endpoints_in_order Σ Γ v W U a' b' a't b't) as [start_t finish_t].
  assert (arrow_type : arrv v s W U a' b' = cellT s W U start finish) by (unfold start, finish; now destruct v).
  change (derivable Σ (j_tm Γ before (arrv v s W U a' b'))) in before_t.
  change (derivable Σ (j_tm Γ after (arrv v s W U a' b'))) in after_t.
  pose proof before_t as directed_before.
  pose proof after_t as directed_after.
  rewrite arrow_type in before_t, after_t.
  destruct (unary_canonical_cylinder_typed Σ Γ s W U start finish before registry Wt Ut start_t finish_t before_t)
    as (bc_t & bs_t & bf_t & _).
  destruct (unary_canonical_cylinder_typed Σ Γ s W U start finish after registry Wt Ut start_t finish_t after_t)
    as (ac_t & as_t & af_t & _).
  split.
  { intros []; split; assumption. }
  split; [exact directed|].
  split.
  - exact (posted_canonical_cylinder_path_typed v s W U T a' b' before after q
    pullback_chi_left_arrow_return_projection Σ Γ registry Wt Ut Tt a't b't directed_before directed_after proj_t directed).
  - exact (conj bc_t ac_t).
Qed.

Theorem pullback_chi_left_cylinder_return_endpoint_typed which Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_left_cylinder_return_endpoint which)
    (pullback_chi_left_cylinder_return_endpoint_type which)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (left_return_projection_data_typed Σ Γ registry St Xt tt family) which).
Qed.

Theorem pullback_chi_left_arrow_return_projection_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_left_arrow_return_projection) (pullback_chi_left_arrow_return_projection_type)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (Logic.proj2 (left_return_projection_data_typed Σ Γ registry St Xt tt family)))).
Qed.

Theorem pullback_chi_left_cylinder_return_projection_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_left_cylinder_return_projection) (pullback_chi_left_cylinder_return_projection_type)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (Logic.proj2 (Logic.proj2 (left_return_projection_data_typed Σ Γ registry St Xt tt family))))).
Qed.
End Projections.

Section Mixed.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition mix_U := U S X t G.
Local Definition mix_E := E G.
Local Definition mix_first_input := first_input v s S X t G.
Local Definition mix_second_input := second_input v s S X t G.
Local Definition mix_before_cylinder := before_cylinder v s S X t G.
Local Definition mix_after_cylinder := after_cylinder v s S X t G.
Local Definition p := part_of G 1.
Local Definition sq := gen (pull_sg mix_E S X p t) 3.
Local Definition mixed_route :=
  binary_pullback_square_path_route mix_first_input mix_second_input mix_U mix_E S X ((PullbackChiLeftProjection.e S X t G)) ((Base.q S X t G)) p t sq
    mix_before_cylinder mix_after_cylinder (pullback_chi_left_cylinder_return_projection v s S X t G true)
    (pullback_chi_left_cylinder_return_projection v s S X t G false).
Local Definition mixed_route_type :=
  binary_pullback_square_path_route_type mix_first_input mix_second_input mix_U mix_E S X ((PullbackChiLeftProjection.e S X t G)) ((Base.q S X t G)) p t
    mix_before_cylinder mix_after_cylinder.

Definition pullback_chi_left_cylinder_mixed_type := eqT mixed_route_type (mixed_route true) (mixed_route false).

Theorem pullback_chi_left_cylinder_mixed_type_formed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_ty Γ pullback_chi_left_cylinder_mixed_type).
Proof.
  intros registry St Xt tt family.
  destruct (left_return_projection_data_typed v s S X t G true Σ Γ registry St Xt tt family) as (_ & _ & _ & ep & before_t & after_t).
  destruct (Base.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Ut & _).
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & et & _).
  destruct (pull_second_projection_and_cell_typed Σ Γ mix_E S X p t registry Et St Xt pt tt) as [qt sqt].
  rewrite input_shape in before_t, after_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [mix_first_input;mix_second_input] mix_U)
    (Logic.proj2 (term_presupposition _ _ _ _ registry before_t))) as (_ & _ & inputs).
  pose proof (Forall_inv inputs) as At.
  pose proof (Forall_inv (Forall_inv_tail inputs)) as Bt.
  pose proof (pullback_chi_left_cylinder_return_projection_typed v s S X t G false Σ Γ registry St Xt tt family) as qp.
  rewrite projection_shape in ep, qp.
  pose proof (fun first => binary_pullback_square_path_route_typed mix_first_input mix_second_input mix_U mix_E S X
    (PullbackChiLeftProjection.e S X t G) (Base.q S X t G) p t sq mix_before_cylinder mix_after_cylinder
    (pullback_chi_left_cylinder_return_projection v s S X t G true)
    (pullback_chi_left_cylinder_return_projection v s S X t G false)
    Σ Γ first registry At Bt Ut Et St Xt et qt pt tt sqt before_t after_t ep qp) as route.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry (route true))) as form.
  exact (equality_type_formation_at_last_gap _ _ _ _ _ form (route true) (route false)).
Qed.
End Mixed.
