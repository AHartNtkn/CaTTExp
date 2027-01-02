(* Compare the total coordinate of the projected roundtrip with its original return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping Presupposition ProductProjectionTyping
  PullbackConeComparison ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting ChiCoordinateRouteCongruence ChiRightCoordinatePostcomposition
  PullbackChiBaseSquares PullbackChiLeftProjection PullbackChiRightProjection PullbackChiRightProjectedRoundtripCoordinates PullbackChiRoundtripCoordinates
  RoundtripCoordinatePosting.
Module Proj := PullbackChiRightProjectedRoundtripCoordinates.
Module Raw := PullbackChiRoundtripCoordinates.
Local Opaque thenm pre postc glue.
Section Posting.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Proj.W v s S X t G.
Local Definition J := Proj.J v s S X t G.
Local Definition U := Raw.U S X t G.
Local Definition E := Proj.C v s S X t G false.
Local Definition R := Proj.R v s S X t G.
Local Definition i := Proj.i v s S X t G.
Local Definition f := Proj.f v s S X t G.
Local Definition r := Proj.r v s S X t G.
Local Definition l := Proj.l v s S X t G.
Local Definition p := Proj.p v s S X t G false.
Local Definition y := Proj.y v s S X t G false.
Local Definition z := Proj.z v s S X t G false.
Local Definition beta := Proj.beta_r v s S X t G false.
Local Definition bi := Proj.beta_i v s S X t G false.
Local Definition bf := Proj.beta_f v s S X t G false.
Local Definition isq := Proj.isq v s S X t G.
Local Definition fsq := Proj.fsq v s S X t G.
Local Definition composite := thenm W J W i f.
Local Definition e := PullbackChiRightProjection.e S X t G.
Local Definition at_source := thenm W R E r p.
Local Definition under_source := thenm W W E composite at_source.
Local Definition under_target := thenm W W E composite z.
Local Definition start := thenm W R E (thenm W W R composite r) p.
Local Definition posted_roundtrip :=
  post_chi_coordinate W W U E composite (Raw.r v s S X t G false) e (Raw.r v s S X t G false)
    (pullback_chi_roundtrip_coordinate v s S X t G false false).
Local Definition assoc := assoc3 W W R E composite r p.
Local Definition moved := wh W W E composite at_source z beta.
Local Definition lhs :=
  BaseRoundtripCoordinatePasting.via_base W J W R E i f r l r p z isq fsq beta.
Local Definition middle :=
  BaseRoundtripCoordinatePasting.via_coord W J W R E i f r p z y z bi bf beta.
Definition pullback_chi_right_projected_roundtrip_total_route :=
  EndpointPathNormalForms.three_endpoint_paths W E z under_target under_source start posted_roundtrip moved assoc.
Local Definition posting :=
  roundtrip_coordinate_posting W J W U E i f (Raw.r v s S X t G false)
    (Raw.p v s S X t G false) (Raw.r v s S X t G false) e
    (Raw.inverse_coordinate v s S X t G false) (Raw.forward_coordinate v s S X t G false).
Local Definition transported :=
  chi_coordinate_route_congruence W E start under_source under_target z assoc moved
    (BaseRoundtripCoordinatePasting.coord_return W J W E i f z y z bi bf) posted_roundtrip posting.
Definition pullback_chi_right_projected_roundtrip_total :=
  PullbackConeComparison.square_chain W E start z lhs middle pullback_chi_right_projected_roundtrip_total_route
    (pullback_chi_right_projected_roundtrip_coordinate v s S X t G false) transported.
Definition pullback_chi_right_projected_roundtrip_total_type :=
  eqq W E start z lhs pullback_chi_right_projected_roundtrip_total_route.

Local Lemma posting_shape :
  roundtrip_coordinate_posting_type W J W U E i f (Raw.r v s S X t G false)
    (Raw.p v s S X t G false) (Raw.r v s S X t G false) e
    (Raw.inverse_coordinate v s S X t G false) (Raw.forward_coordinate v s S X t G false) =
  eqq W E under_target z (BaseRoundtripCoordinatePasting.coord_return W J W E i f z y z bi bf) posted_roundtrip.
Proof. unfold E, z, y, bi, bf. reflexivity. Qed.

Theorem pullback_chi_right_projected_roundtrip_total_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_projected_roundtrip_total pullback_chi_right_projected_roundtrip_total_type).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & _ & _ & _ & et & _).
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ registry it))) as (_ & Jt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  destruct (pullback_chi_coordinate_betas_typed v s S X t G Σ Γ false registry St Xt tt family) as [fct ict].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fct)) as fct_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ict)) as ict_type.
  apply typed_cell_endpoints in fct_type as [_ coord_lt].
  apply typed_cell_endpoints in ict_type as [_ coord_rt].
  pose proof (roundtrip_coordinate_posting_typed Σ Γ W J W U E i f (Raw.r v s S X t G false)
    (Raw.p v s S X t G false) (Raw.r v s S X t G false) e
    (Raw.inverse_coordinate v s S X t G false) (Raw.forward_coordinate v s S X t G false)
    Wt Jt Wt Ut Et it ft coord_rt coord_lt coord_rt et ict fct) as posted_t.
  rewrite posting_shape in posted_t.
  pose proof (pullback_chi_right_projected_roundtrip_coordinate_typed v s S X t G false Σ Γ registry St Xt tt family) as cmp.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry cmp)) as cmp_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ cmp_t) as (route_type & lhs_t & middle_t & _).
  apply typed_cell_endpoints in route_type as [start_t zt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted_t)) as posting_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ posting_t) as (_ & _ & beta_posted & _).
  pose proof (chi_coordinate_route_congruence_typed Σ Γ W E start under_source under_target z assoc moved
    (BaseRoundtripCoordinatePasting.coord_return W J W E i f z y z bi bf) posted_roundtrip
    posting Wt Et middle_t beta_posted posted_t) as adjusted.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry adjusted)) as adjust_t.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ adjust_t) as (_ & _ & adjusted_t & _).
  exact (PullbackConeComparison.square_chain_typed Σ Γ W E start z lhs middle pullback_chi_right_projected_roundtrip_total_route
    (pullback_chi_right_projected_roundtrip_coordinate v s S X t G false) transported
    Wt Et start_t zt lhs_t middle_t adjusted_t cmp adjusted).
Qed.
End Posting.
