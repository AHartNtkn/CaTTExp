(* Normalize the endpoints of the left total-arrow readout at the actual roundtrip coordinates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation ContractionReflexivityTyping EndpointPathNormalForms Presupposition
  ProductProjectionTyping PullbackConeComparison ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import BaseSourceCoordinatePosting ChiCoordinateRouteCongruence
  ChiRightCoordinatePostcomposition LeftConeArrowAtMap PullbackChiLeftRoundtripArrowReadback
  PullbackChiLeftProjectedRoundtrip PullbackChiLeftTotalCoordinateNormalization PullbackChiLeftProjection PullbackChiRoundtripCoordinates
  RoundtripCoordinatePosting.
Module A := PullbackChiLeftRoundtripArrowReadback.
Module N := PullbackChiLeftTotalCoordinateNormalization.
Module Raw := PullbackChiRoundtripCoordinates.
Local Opaque thenm pre postc glue pull_sg Lsg Rsg.
Section Endpoints.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := A.W v s S X t G.
Local Definition B := gen (A.cone v s S X t G true) 0.
Local Definition U := Raw.U S X t G.
Local Definition V := A.V v s S X t G.
Local Definition E := PullbackChiLeftProjection.E G.
Local Definition leg := A.leg v s S X t G true.
Local Definition arrow := A.arrow v s S X t G true.
Local Definition a := A.prefix v s S X t G true.
Local Definition h := A.h v s S X t G.
Local Definition z := A.z_leg v s S X t G true.
Local Definition composite := A.roundtrip v s S X t G.
Local Definition base_map := thenm W W B composite leg.
Local Definition beta := A.projected_return v s S X t G true.
Local Definition comma := gen (A.cone v s S X t G true) 1.
Local Definition comma_beta := N.bp v s S X t G true.
Local Definition raw_source := LeftConeArrowAtMap.f_left v s E V a W h z arrow base_map beta.
Local Definition raw_target := LeftConeArrowAtMap.f_right v s E V a W h z arrow base_map beta.
Local Definition source := thenm W B E base_map (thenm B V E comma a).
Local Definition target := thenm W B E base_map (gen (A.cone v s S X t G true) 2).
Local Definition origin := thenm W V E h a.
Local Definition comma_return := N.on_left v s S X t G true.

Definition pullback_chi_left_total_arrow_source_path := post_chi_coordinate W B V E base_map comma a h comma_return.
Definition pullback_chi_left_total_arrow_source_endpoint :=
  base_source_coordinate_posting W B V E base_map leg comma a h beta comma_beta comma_return
    (pullback_chi_left_total_coordinate_normalization v s S X t G true).
Definition pullback_chi_left_total_arrow_source_endpoint_type :=
  eqq W E source origin raw_source pullback_chi_left_total_arrow_source_path.

Local Definition start := thenm W B E leg (gen (A.cone v s S X t G true) 2).
Local Definition under_start := thenm W W E composite start.
Local Definition under_z := thenm W W E composite z.
Local Definition assoc := assoc3 W W B E composite leg (gen (A.cone v s S X t G true) 2).
Local Definition canonical := N.canonical v s S X t G false.
Local Definition target_beta := N.bp v s S X t G false.
Local Definition moved := wh W W E composite start z target_beta.
Local Definition e := PullbackChiLeftProjection.e S X t G.
Local Definition raw_z := Raw.p v s S X t G false.
Local Definition other_z := Raw.r v s S X t G false.
Local Definition f := Raw.f v s S X t G.
Local Definition g := Raw.g v s S X t G.
Local Definition H := Raw.B v s S X t G.
Local Definition forward := Raw.forward_coordinate v s S X t G false.
Local Definition inverse := Raw.inverse_coordinate v s S X t G false.
Local Definition posted_roundtrip :=
  post_chi_coordinate W W U E composite raw_z e raw_z (pullback_chi_roundtrip_coordinate v s S X t G true false).
Local Definition posting := roundtrip_coordinate_posting W H W U E f g raw_z other_z raw_z e forward inverse.
Definition pullback_chi_left_total_arrow_target_path :=
  three_endpoint_paths W E z under_z under_start target posted_roundtrip moved assoc.
Definition pullback_chi_left_total_arrow_target_endpoint :=
  PullbackConeComparison.square_chain W E target z raw_target (N.on_left v s S X t G false)
    pullback_chi_left_total_arrow_target_path
    (pullback_chi_left_total_coordinate_normalization v s S X t G false)
    (chi_coordinate_route_congruence W E target under_start under_z z assoc moved canonical posted_roundtrip posting).
Definition pullback_chi_left_total_arrow_target_endpoint_type :=
  eqq W E target z raw_target pullback_chi_left_total_arrow_target_path.

Theorem pullback_chi_left_total_arrow_source_endpoint_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_total_arrow_source_endpoint pullback_chi_left_total_arrow_source_endpoint_type).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_left_total_coordinate_normalization_typed v s S X t G true Σ Γ registry St Xt tt family) as normalized.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalized)) as norm_type.
  apply typed_cell_endpoints in norm_type as [actual_v return_v].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ actual_v) as [_ comma_beta_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comma_beta_t)) as beta_type.
  apply typed_cell_endpoints in beta_type as [_ ht].
  pose proof (pullback_chi_left_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as ret.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ret)) as ret_type.
  apply typed_cell_endpoints in ret_type as [base_t leg_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry leg_t))) as (_ & Bt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & Et & Vt & _ & atype & _).
  destruct (FibrationCommaTyping.lax_comma_generators_typed Σ Γ v s V E a registry Vt Et atype) as (_ & comma_t & _).
  exact (base_source_coordinate_posting_typed Σ Γ W B V E base_map leg comma a h beta comma_beta comma_return
    _ Wt Bt Vt Et base_t leg_t comma_t atype ht ret comma_beta_t return_v normalized).
Qed.

Theorem pullback_chi_left_total_arrow_target_endpoint_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_total_arrow_target_endpoint pullback_chi_left_total_arrow_target_endpoint_type).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & _ & _ & _ & et & _).
  pose proof (PullbackChiLeftProjection.pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (PullbackChiInverse.pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Ht & Ws).
  pose proof (Forall_inv Ws) as Wt.
  destruct (pullback_chi_coordinate_betas_typed v s S X t G Σ Γ false registry St Xt tt family) as [fct ict].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fct)) as forward_ty.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ict)) as inverse_ty.
  apply typed_cell_endpoints in forward_ty as [_ raw_zt].
  apply typed_cell_endpoints in inverse_ty as [_ other_zt].
  pose proof (roundtrip_coordinate_posting_typed Σ Γ W H W U E f g raw_z other_z raw_z e forward inverse
    Wt Ht Wt Ut Et ft gt raw_zt other_zt raw_zt et fct ict) as posted_t.
  assert (posted_comp : derivable Σ (j_tm Γ posting (eqq W E under_z z canonical posted_roundtrip)))
    by exact posted_t.
  pose proof (pullback_chi_left_total_coordinate_normalization_typed v s S X t G false Σ Γ registry St Xt tt family) as normalize_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalize_t)) as normalize_type.
  apply typed_cell_endpoints in normalize_type as [actual_t canonical_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry actual_t)) as actual_type.
  apply typed_cell_endpoints in actual_type as [target_t zt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted_comp)) as posted_type.
  apply typed_cell_endpoints in posted_type as [_ posted_path_t].
  pose proof (chi_coordinate_route_congruence_typed Σ Γ W E target under_start under_z z assoc moved canonical posted_roundtrip
    posting Wt Et canonical_t posted_path_t posted_comp) as final_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry final_t)) as final_type.
  apply typed_cell_endpoints in final_type as [_ into_t].
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    Wt Et target_t zt actual_t canonical_t into_t normalize_t final_t).
Qed.
End Endpoints.
