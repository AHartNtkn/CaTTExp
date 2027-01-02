(* Read the corrected total arrow using the two exact restricted coordinate paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation CylinderEvaluationPostcomposition
  DirectedArrowEquality DirectedEndpointTransportLaws LaxCommaProjectionTransport LiftCarrierFormation Presupposition ProductProjectionTyping PullbackConeComparison
  PullbackLiftTotalArrow ResidualFormation ResultTypeFormation TermFormation
  UnaryPathAlgebra UnaryPathUnrebase UnaryPostAssociation.
From CaTTExp.Derived Require Import ChiLeftArrowReadout ChiLeftCoordinates FibrationCommaTyping
  LeftConeArrowAtMap PullbackChiLeftRoundtripArrowReadback PullbackChiLeftProjection
  PullbackChiLeftProjectedRoundtrip PullbackChiLeftTotalReturnCoordinates.
Import ListNotations.
Module A := PullbackChiLeftRoundtripArrowReadback.
Module C := PullbackChiLeftTotalReturnCoordinates.
Module R := LeftConeArrowAtMap.
Module P := PrefixedLeftConeArrow.

Local Opaque thenm postc pre glue PullbackLiftTotalArrow.move_lift_leg.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := A.W v s S X t G.
Local Definition B := gen (A.cone v s S X t G true) 0.
Local Definition V := A.V v s S X t G.
Local Definition E := PullbackChiLeftProjection.E G.
Local Definition a := A.prefix v s S X t G true.
Local Definition h := A.h v s S X t G.
Local Definition z := A.z_leg v s S X t G true.
Local Definition m := A.arrow v s S X t G true.
Local Definition at_source := thenm W W B (A.roundtrip v s S X t G) (A.leg v s S X t G true).
Local Definition leg := A.leg v s S X t G true.
Local Definition source_q := A.source v s S X t G true.
Local Definition target_q := A.target v s S X t G true.
Local Definition origin := thenm W V E h a.
Local Definition source := thenm W B E at_source source_q.
Local Definition target := thenm W B E at_source target_q.
Local Definition lift_source := thenm W B E leg source_q.
Local Definition lift_target := thenm W B E leg target_q.
Local Definition actual := pullback_chi_left_projected_roundtrip v s S X t G.
Local Definition actual_source := R.f_left v s E V a W h z m at_source actual.
Local Definition actual_target := R.f_right v s E V a W h z m at_source actual.
Local Definition beta_source := R.l_g v s E V a W h z m.
Local Definition beta_target := R.r_g v s E V a W h z m.
Local Definition based := pullback_chi_left_total_coordinate_route v s S X t G true.
Local Definition last := pullback_chi_left_total_coordinate_route v s S X t G false.
Local Definition source_compare :=
  unary_post_association_replacement W B V E at_source leg (gen (A.cone v s S X t G true) 1) a actual
    based (pullback_chi_left_total_coordinate_readback v s S X t G true).
Local Definition first := unary_post_association_replacement_route W B V E at_source leg
  (gen (A.cone v s S X t G true) 1) a based.
Local Definition normalize_source := cylinder_endpoint_chain W E source lift_source origin first beta_source.
Local Definition normalize_target := cylinder_endpoint_chain W E target lift_target z last beta_target.
Local Definition first_eq :=
  unary_path_head_congruence W E source lift_source origin
    (R.l_f v s E V a W h z m at_source actual) first beta_source source_compare.
Local Definition last_eq :=
  unary_path_head_congruence W E target lift_target z
    (R.r_f v s E V a W h z m at_source actual) last beta_target
    (pullback_chi_left_total_coordinate_readback v s S X t G false).
Local Definition moved := PullbackLiftTotalArrow.move_lift_leg v s W E origin z source target.
Local Definition previous := R.result v s E V a W h z m at_source actual.
Local Definition prefixed :=
  P.prefixed_left_cone_arrow v s E V a W W (A.roundtrip v s S X t G) h z m.

Definition pullback_chi_left_total_arrow_readout_result := moved normalize_source normalize_target m.
Definition pullback_chi_left_total_arrow_readout_type :=
  eqT (arrv v s W E source target) prefixed pullback_chi_left_total_arrow_readout_result.
Definition pullback_chi_left_total_arrow_readout :=
  directed_arrow_equality_chain v s W E source target prefixed previous pullback_chi_left_total_arrow_readout_result
    (pullback_chi_left_roundtrip_arrow_readback v s S X t G true)
    (directed_endpoint_transport_congruence v s W E origin z source target
      actual_source actual_target normalize_source normalize_target m m first_eq last_eq
      (reflT (arrv v s W E origin z) m)).

Theorem pullback_chi_left_total_arrow_readout_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_total_arrow_readout pullback_chi_left_total_arrow_readout_type).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & Et & Vt & atype & a_t & _).
  pose proof (pullback_chi_left_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as actual_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry actual_t)) as actual_type.
  apply typed_cell_endpoints in actual_type as [at_source_t leg_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry leg_t))) as (_ & Bt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof leg_t as fields.
  change (derivable Σ (j_tm Γ (lft (A.cone v s S X t G true) [m;z;h;W] 0) (mapT W B))) in fields.
  apply term_derivation_iff in fields as (premises & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & _ & args).
  destruct (ChiForwardNaturality.read_left_cone Σ Γ v s E V a W h z m args) as (_ & ht & zt & mt).
  destruct (lax_comma_generators_typed Σ Γ v s V E a registry Vt Et a_t) as (_ & coordinate_t & _).
  destruct (left_cone_arrow_at_map_with_paths_typed v s E V a W h z m at_source actual Σ Γ
    registry Et Vt a_t Wt ht zt mt at_source_t actual_t) as (_ & path_source_t & path_target_t).
  pose proof (pullback_chi_left_total_coordinate_readback_typed v s S X t G true Σ Γ registry St Xt tt family) as based_t.
  pose proof (pullback_chi_left_total_coordinate_readback_typed v s S X t G false Σ Γ registry St Xt tt family) as last_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry based_t)) as based_type.
  apply typed_cell_endpoints in based_type as [_ based_path_t].
  pose proof (unary_post_association_replacement_typed W B V E at_source leg
    (gen (A.cone v s S X t G true) 1) a actual based _ Σ Γ registry Wt Bt Vt Et
    at_source_t leg_t coordinate_t a_t actual_t based_path_t based_t) as first_t.
  assert (normalize_path :
    forall start flat finish p q beta eqpath,
      derivable Σ (j_tm Γ (cylinder_endpoint_chain W E start flat finish p beta) (eqm W E start finish)) ->
      derivable Σ (j_tm Γ eqpath (eqq W E start flat p q)) ->
      derivable Σ (j_tm Γ (unary_path_head_congruence W E start flat finish p q beta eqpath)
        (eqq W E start finish (cylinder_endpoint_chain W E start flat finish p beta)
          (cylinder_endpoint_chain W E start flat finish q beta)))).
  { intros start flat finish p q beta eqpath original_t same_t.
    destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed _ _ _ _ _ _ _ _ _ original_t) as [pt beta_t].
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry same_t)) as same_type.
    apply typed_cell_endpoints in same_type as [_ qt].
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry pt)) as pt_type.
    apply typed_cell_endpoints in pt_type as [start_t flat_t].
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_t)) as beta_type.
    apply typed_cell_endpoints in beta_type as [_ finish_t].
    exact (unary_path_head_congruence_typed _ _ _ _ _ _ _ _ _ _ _
      Wt Et start_t flat_t finish_t pt qt beta_t same_t). }
  pose proof (normalize_path _ _ _ _ _ _ _ path_source_t first_t) as first_eq_t.
  pose proof (normalize_path _ _ _ _ _ _ _ path_target_t last_t) as last_eq_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_eq_t)) as first_eq_type.
  apply typed_cell_endpoints in first_eq_type as [_ new_source_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_eq_t)) as last_eq_type.
  apply typed_cell_endpoints in last_eq_type as [_ new_target_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry new_source_t)) as source_type.
  apply typed_cell_endpoints in source_type as [source_t origin_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry new_target_t)) as target_type.
  apply typed_cell_endpoints in target_type as [target_t _].
  pose proof (directed_endpoint_transport_congruence_typed Σ Γ v s W E origin z source target
    actual_source actual_target normalize_source normalize_target m m first_eq last_eq _
    Wt Et origin_t zt source_t target_t path_source_t path_target_t new_source_t new_target_t mt mt
    first_eq_t last_eq_t (directed_arrow_refl_typed Σ Γ v s W E origin z m registry mt)) as moved_t.
  pose proof (pullback_chi_left_roundtrip_arrow_readback_typed v s S X t G Σ Γ true registry St Xt tt family) as prefix_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E source target
    prefixed previous _ registry prefix_t) as [prefixed_t previous_t].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E source target
    previous pullback_chi_left_total_arrow_readout_result _ registry moved_t) as [_ result_t].
  exact (directed_arrow_equality_chain_typed Σ Γ v s W E source target prefixed previous pullback_chi_left_total_arrow_readout_result _ _
    registry Wt Et source_t target_t prefixed_t previous_t result_t prefix_t moved_t).
Qed.
End Return.
