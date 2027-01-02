(* The base projection of the left directed-arrow return along the actual coordinate βs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CylinderEndpointProjection DirectedPullbackCylinder
  EqualityTelescopeFormation FibrationUnaryWhiskering ProductProjectionTyping Presupposition PullbackFormation
  PullbackLiftTotalArrow PostedCanonicalCylinderPath ResidualFormation ResultTypeFormation TensorUnit UnaryCanonicalCylinder.
From CaTTExp.Derived Require Import ChiRightCoordinatePostcomposition PostedLiftReturnBridge PullbackChiBaseSquares
  PullbackChiLeftBaseReturn FibrationCommaTyping
  PullbackChiLeftProjection PullbackChiInverse PullbackChiRightProjection PullbackChiRoundtripCoordinates RightBaseFactorReturn.
Module Base := PullbackChiBaseSquares.
Local Opaque thenm postc glue pre.
Local Lemma endpoints_in_order Σ Γ v W U a b :
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ (match v with Cocart => a | Cart => b end) (mapT W U)) /\
  derivable Σ (j_tm Γ (match v with Cocart => b | Cart => a end) (mapT W U)).
Proof. destruct v; auto. Qed.

Section Projections.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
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
Local Definition q := Base.q S X t G.
Local Definition compare := pullback_chi_left_base_return v s S X t G.

Definition pullback_chi_left_arrow_return_projection :=
  posted_lift_return_bridge v s W W U S f q a b a b l r m m compare.
Definition pullback_chi_left_arrow_return_projection_type :=
  posted_lift_return_bridge_type v s W W U S f q a b a b l r m m.
Local Definition a' := thenm W W U f a.
Local Definition b' := thenm W W U f b.
Local Definition before := pre_lift_cell v s W W U f a b m.
Local Definition after := PullbackLiftTotalArrow.move_lift_leg v s W U a b a' b' l r m.

Definition pullback_chi_left_cylinder_return_projection :=
  posted_canonical_cylinder_path v s W U S a' b' before after q
    (pullback_chi_left_arrow_return_projection).
Definition pullback_chi_left_cylinder_return_projection_type :=
  posted_canonical_cylinder_path_type v s W U S a' b' before after q.

Local Definition start := match v with Cocart => a' | Cart => b' end.
Local Definition finish := match v with Cocart => b' | Cart => a' end.
Local Definition before_cylinder := unary_cylinder_part s W U start finish before 0.
Local Definition after_cylinder := unary_cylinder_part s W U start finish after 0.

Local Lemma left_return_base_data_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_left_arrow_return_projection) (pullback_chi_left_arrow_return_projection_type)) /\
  derivable Σ (j_tm Γ (pullback_chi_left_cylinder_return_projection) (pullback_chi_left_cylinder_return_projection_type)) /\
  derivable Σ (j_tm Γ before_cylinder (maps (cylinder_inputs s W) U)) /\
  derivable Σ (j_tm Γ after_cylinder (maps (cylinder_inputs s W) U)).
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
  pose proof (pullback_chi_left_base_return_typed v s S X t G Σ Γ registry St Xt tt family) as cmp_t.
  pose proof (posted_lift_return_bridge_typed v s W W U S f q a b a b l r m m compare Σ Γ
    registry Wt Wt Ut St composite_t qt atype bt atype bt l_t r_t mt mt cmp_t) as directed.
  split; [exact directed|].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Ut composite_t atype) as a't.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Ut composite_t bt) as b't.
  pose proof (pre_lift_cell_typed Σ Γ v s W W U f a b m registry Wt Wt Ut composite_t atype bt mt) as before_t.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W U a b a' b' l r m Wt Ut atype bt a't b't l_t r_t mt) as after_t.
  split.
  - exact (posted_canonical_cylinder_path_typed v s W U S a' b' before after q
    (pullback_chi_left_arrow_return_projection) Σ Γ registry Wt Ut St a't b't before_t after_t qt directed).
  - destruct (endpoints_in_order Σ Γ v W U a' b' a't b't) as [start_t finish_t].
    assert (arrow_type : arrv v s W U a' b' = cellT s W U start finish) by (unfold start, finish; now destruct v).
    change (derivable Σ (j_tm Γ before (arrv v s W U a' b'))) in before_t.
    change (derivable Σ (j_tm Γ after (arrv v s W U a' b'))) in after_t.
    rewrite arrow_type in before_t, after_t.
    split.
    + exact (Logic.proj1 (unary_canonical_cylinder_typed Σ Γ s W U start finish before registry Wt Ut start_t finish_t before_t)).
    + exact (Logic.proj1 (unary_canonical_cylinder_typed Σ Γ s W U start finish after registry Wt Ut start_t finish_t after_t)).

Qed.

Theorem pullback_chi_left_arrow_return_projection_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_left_arrow_return_projection) (pullback_chi_left_arrow_return_projection_type)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (left_return_base_data_typed Σ Γ registry St Xt tt family)).
Qed.

Theorem pullback_chi_left_cylinder_return_projection_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_left_cylinder_return_projection) (pullback_chi_left_cylinder_return_projection_type)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (Logic.proj2 (left_return_base_data_typed Σ Γ registry St Xt tt family))).
Qed.
End Projections.
