(* Normalize the two endpoints of the actual projected total-arrow readout. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CylinderEvaluationPostcomposition JudgmentPresentations LiftCarrierFormation Presupposition
  ProductProjectionTyping PullbackConeComparison PullbackEndpointProjectionPasting ResultTypeFormation SphereBridgeTyping UnaryArrowTransport UnaryPathAlgebra.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting BaseSourceCoordinatePosting
  ChiRightCanonicalCoordinate ChiRightCanonicalTotalCoordinate ChiRightCoordinatePostcomposition DirectedArrowAtEqualMap PullbackChiInverseTriangleCoordinates
  PullbackChiRightFirstTotalReadout PullbackChiRightProjectedRoundtrip
  PullbackChiRightProjectedRoundtripCoordinates PullbackChiRightProjectedRoundtripTotal PullbackChiRightProjection.
Module Read := PullbackChiRightFirstTotalReadout.
Module Coord := PullbackChiRightProjectedRoundtripCoordinates.
Module AtMap := DirectedArrowAtEqualMap.
Local Opaque thenm glue postc pre.
Section Endpoints.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Read.W v s S X t G.
Local Definition V := Read.V v s S X t G.
Local Definition E := Read.E G.
Local Definition B := Read.B v s S X t G.
Local Definition f := Read.f v s S X t G.
Local Definition r := Read.leg v s S X t G.
Local Definition p := gen (Read.R v s S X t G) 1.
Local Definition u := Read.u v s S X t G.
Local Definition h := Read.h v s S X t G.
Local Definition z := Read.z v s S X t G.
Local Definition old := Read.old v s S X t G.
Local Definition src := Read.source v s S X t G.
Local Definition dst := Read.target v s S X t G.
Local Definition br := Read.comma_beta v s S X t G.
Local Definition natural_br := Coord.beta_r v s S X t G true.
Local Definition adjust_br := right_canonical_coordinate_comparison v s E X (Read.p G) V u
  (Read.a v s S X t G) (Read.ell v s S X t G) W h z (Read.m v s S X t G) (Read.k v s S X t G) (Read.r v s S X t G).
Local Definition beta := Read.beta v s S X t G.
Local Definition route :=
  BaseRoundtripCoordinatePasting.via_coord W (Coord.J v s S X t G) W B V
    (Coord.i v s S X t G) (Coord.f v s S X t G) r p h (Coord.y v s S X t G true) h
    (Coord.beta_i v s S X t G true) (Coord.beta_f v s S X t G true) natural_br.
Definition pullback_chi_right_total_arrow_source_path := post_chi_coordinate W B V E f p u h route.
Definition pullback_chi_right_total_arrow_target_path := pullback_chi_right_projected_roundtrip_total_route v s S X t G.
Local Definition raw_source := AtMap.ret_l W B E f r src old (Read.source_path v s S X t G) beta.
Local Definition raw_target := AtMap.ret_r W B E f r dst z (Read.total_beta v s S X t G) beta.
Definition pullback_chi_right_total_arrow_source_endpoint_type :=
  eqq W E (Read.result_source v s S X t G) old raw_source pullback_chi_right_total_arrow_source_path.
Definition pullback_chi_right_total_arrow_target_endpoint_type :=
  eqq W E (Read.result_target v s S X t G) z raw_target pullback_chi_right_total_arrow_target_path.
Local Definition right_coordinate := pullback_chi_right_projected_roundtrip_coordinate v s S X t G true.
Local Definition source_coord := thenm W B V f p.
Local Definition target_coord := thenm W B V r p.
Local Definition prefix := PullbackEndpointProjectionPasting.post_path W B V p f r beta.
Local Definition natural_path := cylinder_endpoint_chain W V source_coord target_coord h prefix natural_br.
Local Definition canonical_path := cylinder_endpoint_chain W V source_coord target_coord h prefix br.
Local Definition natural_to_canonical :=
  unary_path_tail_congruence W V source_coord target_coord h prefix natural_br br adjust_br.
Local Definition canonical_to_route :=
  PullbackConeComparison.square_chain W V source_coord h canonical_path natural_path route
    (unary_path_comparison_reverse W V source_coord h natural_path canonical_path natural_to_canonical)
    right_coordinate.
Definition pullback_chi_right_total_arrow_source_endpoint :=
  base_source_coordinate_posting W B V E f r p u h beta br route canonical_to_route.

Local Lemma source_shape :
  base_source_coordinate_posting_type W B V E f r p u h beta br route =
  pullback_chi_right_total_arrow_source_endpoint_type.
Proof. reflexivity. Qed.

Theorem pullback_chi_right_total_arrow_source_endpoint_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_total_arrow_source_endpoint pullback_chi_right_total_arrow_source_endpoint_type).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G true Σ Γ registry St Xt tt family)
    as (Wt & _ & Bt & Vt & _ & _ & rt & pt & _ & ht & _ & _ & natural_t).
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & _ & _ & _ & _ & _ & _ & ut & _).
  pose proof (pullback_chi_right_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as betat.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry betat)) as beta_ty.
  apply typed_cell_endpoints in beta_ty as [ft _].
  pose proof (pullback_chi_right_projected_roundtrip_coordinate_typed v s S X t G true Σ Γ registry St Xt tt family) as compare.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compare)) as compare_ty.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compare_ty) as (route_form & natural_path_t & route_t & _).
  apply typed_cell_endpoints in route_form as [src_t _].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Vt rt pt) as dst_t.
  pose proof (sphere_post_equation_typed Σ Γ W B V f r beta p registry Wt Bt Vt ft rt betat pt) as prefix_t.
  pose proof rt as carrier.
  change (derivable Σ (j_tm Γ (lft (Read.R v s S X t G)
    [Read.r v s S X t G; Read.k v s S X t G; Read.m v s S X t G;z;h;W] 0) (mapT W B))) in carrier.
  apply term_derivation_iff in carrier as (ps & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & signature & fields).
  pose proof (right_canonical_coordinate_comparison_typed v s E X (Read.p G) V u
    (Read.a v s S X t G) (Read.ell v s S X t G) W h z (Read.m v s S X t G) (Read.k v s S X t G) (Read.r v s S X t G)
    Σ Γ registry Vt signature fields) as adj_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry adj_t)) as adj_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ adj_type) as (_ & _ & brt & _).
  pose proof (unary_path_tail_congruence_typed Σ Γ W V source_coord target_coord h prefix natural_br br adjust_br
    Wt Vt src_t dst_t ht prefix_t natural_t brt adj_t) as tail_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry tail_t)) as tail_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ tail_type) as (_ & _ & canonical_path_t & _).
  pose proof (unary_path_comparison_reverse_typed Σ Γ W V source_coord h natural_path canonical_path
    natural_to_canonical Wt Vt src_t ht natural_path_t canonical_path_t tail_t) as backwards.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W V source_coord h canonical_path natural_path route _ _
    Wt Vt src_t ht canonical_path_t natural_path_t route_t backwards compare) as canonical_t.
  rewrite <- source_shape.
  exact (base_source_coordinate_posting_typed Σ Γ W B V E f r p u h beta br route
    _ Wt Bt Vt Et ft rt pt ut ht betat brt route_t canonical_t).
Qed.

Local Definition natural_target := Coord.beta_r v s S X t G false.
Local Definition canonical_target := Read.total_beta v s S X t G.
Local Definition adj_target :=
  right_canonical_total_coordinate v s E X (Read.p G) V u (Read.a v s S X t G) (Read.ell v s S X t G)
    W h z (Read.m v s S X t G) (Read.k v s S X t G) (Read.r v s S X t G).
Local Definition src_tgt := Read.result_target v s S X t G.
Local Definition dst_tgt := thenm W B E r dst.
Local Definition prefix_tgt := PullbackEndpointProjectionPasting.post_path W B E dst f r beta.
Local Definition natural_return :=
  cylinder_endpoint_chain W E src_tgt dst_tgt z prefix_tgt natural_target.
Local Definition computed_compare :=
  unary_path_tail_congruence W E src_tgt dst_tgt z prefix_tgt natural_target canonical_target adj_target.
Definition pullback_chi_right_total_arrow_target_endpoint :=
  PullbackConeComparison.square_chain W E src_tgt z raw_target natural_return pullback_chi_right_total_arrow_target_path
    (unary_path_comparison_reverse W E src_tgt z natural_return raw_target computed_compare)
    (pullback_chi_right_projected_roundtrip_total v s S X t G).

Theorem pullback_chi_right_total_arrow_target_endpoint_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_total_arrow_target_endpoint pullback_chi_right_total_arrow_target_endpoint_type).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiInverseTriangleCoordinates.inverse_triangle_coordinate_data_typed v s S X t G false Σ Γ registry St Xt tt family)
    as (Wt & _ & Bt & Et & _ & _ & rt & dt & _ & zt & _ & _ & natural_t).
  destruct (PullbackChiRightProjection.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & Vt & _).
  pose proof (pullback_chi_right_projected_roundtrip_typed v s S X t G Σ Γ registry St Xt tt family) as ret.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry ret)) as ret_ty.
  apply typed_cell_endpoints in ret_ty as [ft _].
  pose proof rt as carrier.
  change (derivable Σ (j_tm Γ (lft (Read.R v s S X t G)
    [Read.r v s S X t G; Read.k v s S X t G; Read.m v s S X t G;z;h;W] 0) (mapT W B))) in carrier.
  apply term_derivation_iff in carrier as (ps & rule & proofs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule proofs) as (_ & _ & signature & fields).
  pose proof (right_canonical_total_coordinate_typed v s E X (Read.p G) V u
    (Read.a v s S X t G) (Read.ell v s S X t G) W h z (Read.m v s S X t G) (Read.k v s S X t G) (Read.r v s S X t G)
    Σ Γ registry Vt Et signature fields) as adj_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry adj_t)) as adj_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ adj_type) as (_ & _ & canonical_t & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et ft dt) as src_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Bt Et rt dt) as dst_t.
  pose proof (sphere_post_equation_typed Σ Γ W B E f r beta dst registry Wt Bt Et ft rt ret dt) as a_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ W E src_tgt dst_tgt z prefix_tgt natural_target canonical_target adj_target
    Wt Et src_t dst_t zt a_t natural_t canonical_t adj_t) as tailed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry tailed)) as tail_form.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ tail_form) as (_ & natural_ret_t & raw_t & _).
  pose proof (unary_path_comparison_reverse_typed Σ Γ W E src_tgt z natural_return raw_target computed_compare
    Wt Et src_t zt natural_ret_t raw_t tailed) as comparison.
  pose proof (pullback_chi_right_projected_roundtrip_total_typed v s S X t G Σ Γ registry St Xt tt family) as normalized.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalized)) as normalized_form.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ normalized_form) as (_ & _ & normalized_t & _).
  exact (PullbackConeComparison.square_chain_typed Σ Γ W E src_tgt z raw_target natural_return
    pullback_chi_right_total_arrow_target_path _ _ Wt Et src_t zt raw_t natural_ret_t normalized_t comparison normalized).
Qed.
End Endpoints.
