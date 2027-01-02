(* Paste the left total-arrow endpoint comparisons over the original E projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation CylinderEvaluationPostcomposition LiftArrowTransformEquations
  Presupposition ProductProjectionTyping PullbackChiPrefixProjection ResidualFormation ResultTypeFormation UnaryMapEquations.
From CaTTExp.Derived Require Import ChiPostMapTriple PullbackChiLeftProjection PullbackChiLeftProjectedRoundtrip PullbackChiLeftTotalCoordinateNormalization PullbackChiLeftTotalArrowEndpoints
  PullbackChiRoundtripCoordinates RightBaseArrowEndpointPasting RightTotalArrowEndpointPasting RightTotalArrowSourcePasting.
Module A := PullbackChiLeftTotalArrowEndpoints.
Module L := PullbackChiLeftProjection.
Module P := RightBaseArrowEndpointPasting.
Local Opaque thenm pre postc glue.
Section Endpoints.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := A.W v s S X t G.
Local Definition V := A.V v s S X t G.
Local Definition U := A.U S X t G.
Local Definition E := A.E G.
Local Definition B := A.B v s S X t G.
Local Definition a := L.a' v s S X t G.
Local Definition aE := A.a v s S X t G.
Local Definition e := A.e S X t G.
Local Definition cmp := L.comparison v s S X t G.
Local Definition h := A.h v s S X t G.
Local Definition z := A.z v s S X t G.
Local Definition r := A.composite v s S X t G.
Local Definition leg := A.leg v s S X t G.
Local Definition p := A.comma v s S X t G.
Local Definition pt := gen (A.A.cone v s S X t G true) 2.
Local Definition beta_l := A.comma_beta v s S X t G.
Local Definition beta_r := A.target_beta v s S X t G.
Local Definition comma := pullback_chi_roundtrip_coordinate v s S X t G true true.
Local Definition old_source := thenm W U E (thenm W V U h a) e.
Local Definition wide_source := thenm W V E h aE.
Local Definition source_shift := pullback_chi_source_change W V U E h a aE e cmp.
Local Definition target_shift := reflT (mapT W E) z.
Local Definition flat_source := A.source v s S X t G.
Local Definition flat_target := A.target v s S X t G.
Local Definition under_source := thenm W W E r old_source.
Local Definition under_target := thenm W W E r z.
Local Definition initial_source := RightTotalArrowSourcePasting.before W W B V U E r leg p a e h beta_l aE cmp.
Local Definition initial_target := RightTotalArrowEndpointPasting.before W W B E r leg pt z beta_r.
Local Definition raw_source := A.raw_source v s S X t G.
Local Definition raw_target := A.raw_target v s S X t G.
Local Definition source_normalized := pullback_chi_left_total_arrow_source_path v s S X t G.
Local Definition target_normalized := pullback_chi_left_total_arrow_target_path v s S X t G.
Definition pullback_chi_left_total_source_return_path := base_arrow_source_return_path W W V U E r a e h h comma.
Definition pullback_chi_left_total_target_return_path := A.posted_roundtrip v s S X t G.

Local Definition chain := cylinder_endpoint_chain W E.
Local Definition full_source := chain flat_source wide_source old_source raw_source source_shift.
Local Definition full_target := chain flat_target z z raw_target target_shift.
Local Definition under_source_route := chain flat_source under_source old_source initial_source pullback_chi_left_total_source_return_path.
Local Definition under_target_route := chain flat_target under_target z initial_target pullback_chi_left_total_target_return_path.
Definition pullback_chi_left_total_source_return :=
  P.Replace.replace_endpoint_prefix W E flat_source wide_source old_source under_source_route raw_source
    source_normalized source_shift (pullback_chi_left_total_arrow_source_endpoint v s S X t G)
    (total_arrow_source_pasting W W B V U E r leg p a e h h beta_l comma aE cmp beta_l
      (reflT (eqm W V (thenm W B V leg p) h) beta_l)).
Definition pullback_chi_left_total_target_return :=
  P.Replace.replace_endpoint_prefix W E flat_target z z under_target_route raw_target
    target_normalized target_shift (pullback_chi_left_total_arrow_target_endpoint v s S X t G)
    (total_arrow_target_pasting W W B E r leg pt z z beta_r pullback_chi_left_total_target_return_path beta_r
      (reflT (eqm W E (thenm W B E leg pt) z) beta_r)).
Definition pullback_chi_left_total_source_return_type := eqq W E flat_source old_source under_source_route full_source.
Definition pullback_chi_left_total_target_return_type := eqq W E flat_target z under_target_route full_target.

Local Ltac endpoints registry h lhs rhs :=
  let formed := fresh in
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry h)) as formed;
  apply typed_cell_endpoints in formed as [lhs rhs].

Theorem pullback_chi_left_total_return_paths_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_total_source_return pullback_chi_left_total_source_return_type) /\
  derivable Σ (j_tm Γ pullback_chi_left_total_target_return pullback_chi_left_total_target_return_type).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & a_t & aEt & et & cmpt).
  pose proof (pullback_chi_left_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as actual.
  endpoints registry actual base_t leg_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry leg_t))) as (_ & Bt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  destruct (FibrationCommaTyping.lax_comma_generators_typed Σ Γ v s V E aE registry Vt Et aEt) as (_ & pct & ptt & _).
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (A.H v s S X t G))
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Ht & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Wt ft gt) as rt.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ true true registry St Xt tt family) as comma_t.
  pose proof (pullback_chi_left_total_coordinate_normalization_typed v s S X t G true Σ Γ registry St Xt tt family) as s_v.
  pose proof (pullback_chi_left_total_coordinate_normalization_typed v s S X t G false Σ Γ registry St Xt tt family) as s_e.
  endpoints registry s_v actual_l route_l.
  endpoints registry s_e actual_r route_r.
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ actual_l) as [_ bl_t].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ actual_r) as [_ br_t].
  endpoints registry bl_t pc_t ht.
  endpoints registry br_t pt_t zt.
  pose proof (unary_map_refl_typed _ _ _ _ _ Wt Et zt) as shift_t.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h a aE e cmp registry
    Wt Vt Ut Et ht a_t aEt et cmpt) as source_t.
  pose proof (pullback_chi_left_total_arrow_source_endpoint_typed v s S X t G Σ Γ registry St Xt tt family) as source_eq.
  pose proof (pullback_chi_left_total_arrow_target_endpoint_typed v s S X t G Σ Γ registry St Xt tt family) as target_eq.
  endpoints registry target_eq raw_target_t normalized_target_t.
  destruct (ChiPostMapTriple.triple_inputs _ _ false _ _ _ _ _ _ _ _ _ normalized_target_t)
    as (_ & _ & _ & _ & _ & _ & target_return_t).
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W V (thenm W B V leg p) h beta_l registry bl_t) as same_l.
  pose proof (LiftArrowTransformEquations.map_path_refl_typed Σ Γ W E (thenm W B E leg pt) z beta_r registry br_t) as same_r.
  pose proof (total_arrow_source_pasting_typed Σ Γ W W B V U E r leg p a e h h beta_l comma aE cmp beta_l _
    Wt Wt Bt Vt Ut Et rt leg_t pct a_t et ht ht bl_t comma_t aEt cmpt bl_t same_l) as paste_l.
  pose proof (total_arrow_target_pasting_typed Σ Γ W W B E r leg pt z z beta_r
    pullback_chi_left_total_target_return_path beta_r _ Wt Wt Bt Et rt leg_t ptt zt zt br_t target_return_t br_t same_r) as paste_r.
  split.
  - eapply (P.Replace.replace_endpoint_prefix_typed W E flat_source wide_source old_source under_source_route
      raw_source source_normalized source_shift _ _ Σ Γ registry Wt Et source_eq source_t).
    exact paste_l.
  - exact (P.Replace.replace_endpoint_prefix_typed W E flat_target z z under_target_route
      raw_target target_normalized target_shift _ _ Σ Γ registry Wt Et target_eq shift_t paste_r).
Qed.
End Endpoints.
