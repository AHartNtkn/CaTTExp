(* Read the forward χ comparison in the restricted directed base cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition PostedSquareReadback ProductProjectionTyping ContractionReflexivityTyping
  Presupposition PullbackConeComparison PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation
  SignatureProjectionTyping SphereBridgeTyping SubstitutionJudgment UnaryPathAlgebra.
From CaTTExp.Derived Require Import ChiRightBaseCoordinate ChiRightCarrierBaseProjection ChiRightCarrierProjections
  PullbackChiForwardCarrierBaseProjection PullbackChiForwardArrowComparison PullbackChiForwardSquare PullbackChiInverseBaseTriangle PullbackChiRightProjection.
Import ChiRightConeCarrierComparison ListNotations.

Local Lemma chain_inputs Σ Γ W X a b c p q :
  derivable Σ (j_tm Γ (cylinder_endpoint_chain W X a b c p q) (eqm W X a c)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) /\ derivable Σ (j_tm Γ q (eqm W X b c)).
Proof.
  intro typed.
  unfold cylinder_endpoint_chain, glue in typed.
  apply SignatureProjectionTyping.typed_coherence_arguments in typed.
  cbn [app rev map] in typed.
  apply arguments_ext_iff in typed as [rest qt].
  apply arguments_ext_iff in rest as [_ pt]. exact (conj pt qt).
Qed.

Local Opaque thenm postc pre glue right_base_cone_naturality right_base_cone right_cone_carrier_comparison.
Module Fwd := PullbackChiForwardCarrierBaseProjection.
Module Base := PullbackChiInverseBaseTriangle.
Section Readout.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Fwd.W v s S X t G.
Local Definition H := gen (Fwd.RE v s S X t G) 0.
Local Definition B := Base.B v s S X t G.
Local Definition forget := Base.forget v s S X t G.
Local Definition E := Fwd.E G.
Local Definition p := Fwd.p G.
Local Definition V := Fwd.V v s S X t G.
Local Definition u := Fwd.u v s S X t G.
Local Definition a := Fwd.a v s S X t G.
Local Definition ell := Fwd.ell v s S X t G.
Local Definition h := Fwd.h v s S X t G.
Local Definition z := Fwd.zE v s S X t G.
Local Definition m0 := Fwd.m v s S X t G.
Local Definition k0 := Fwd.k v s S X t G.
Local Definition r0 := Fwd.r v s S X t G.
Local Definition m1 := Fwd.m' v s S X t G.
Local Definition k1 := Fwd.k' v s S X t G.
Local Definition r1 := Fwd.r' v s S X t G.
Local Definition raw := Fwd.projected v s S X t G.
Local Definition restricted := Fwd.restricted v s S X t G.
Local Definition left := Fwd.left v s S X t G.
Local Definition right := Fwd.right v s S X t G.
Local Definition first := Fwd.first v s S X t G.
Local Definition last := Fwd.last v s S X t G.
Local Definition middle := right_cone_carrier_comparison v s E X p V u a ell W h z m0 k0 r0 m1 k1 r1
  (Fwd.mp v s S X t G) (Fwd.kp v s S X t G) (Fwd.rp v s S X t G).
Local Definition left_base := right_base_cone v s E X p V a W h z k0.
Local Definition right_base := right_base_cone v s E X p V a W h z k1.
Local Definition left_beta := right_base_cone_naturality v s E X p V u a ell W h z m0 k0 r0.
Local Definition right_beta := right_base_cone_naturality v s E X p V u a ell W h z m1 k1 r1.
Local Definition base_path := pullback_chi_forward_carrier_base_path v s S X t G.
Local Definition post_path a b h := PullbackEndpointProjectionPasting.post_path W H B forget a b h.
Local Definition chain := cylinder_endpoint_chain W B.
Local Definition img a := thenm W H B a forget.
Local Definition expanded :=
  chain (img raw) (img left) right_base (post_path raw left first)
    (chain (img left) (img right) right_base (post_path left right middle) right_beta).

Definition pullback_chi_forward_projected_base_path :=
  chain (img raw) (img left) right_base (post_path raw left first)
    (chain (img left) left_base right_base left_beta base_path).
Definition pullback_chi_forward_restricted_base_path :=
  chain (img restricted) (img right) right_base (post_path restricted right last) right_beta.
Local Definition source :=
  chain (img raw) (img restricted) right_base (post_path raw restricted (pullback_chi_forward_square v s S X t G))
    pullback_chi_forward_restricted_base_path.
Definition pullback_chi_forward_base_readout :=
  PullbackConeComparison.square_chain W B (img raw) right_base source expanded pullback_chi_forward_projected_base_path
    (posted_square_readback W H B forget raw left right restricted right_base first middle last right_beta)
    (unary_path_tail_congruence W B (img raw) (img left) right_base (post_path raw left first)
      (chain (img left) (img right) right_base (post_path left right middle) right_beta)
      (chain (img left) left_base right_base left_beta base_path)
      (pullback_chi_forward_carrier_base_projection v s S X t G)).

Theorem pullback_chi_forward_base_readout_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_base_readout
    (eqq W B (img raw) right_base source pullback_chi_forward_projected_base_path)).
Proof.
  intros registry St Xt tt family.
  destruct (Base.base_triangle_data_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ht & Bt & _ & _ & _ & forget_t & _).
  pose proof (pullback_chi_forward_right_readback_typed v s S X t G Σ Γ registry St Xt tt family) as first_t.
  pose proof (pullback_chi_forward_left_readback_typed v s S X t G Σ Γ registry St Xt tt family) as last_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_t)) as first_type.
  apply typed_cell_endpoints in first_type as [raw_t left_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_t)) as last_type.
  apply typed_cell_endpoints in last_type as [restricted_t right_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ registry raw_t))) as (_ & _ & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (pullback_chi_forward_carrier_base_projection_typed v s S X t G Σ Γ registry St Xt tt family) as base_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base_t)) as base_type.
  apply typed_cell_endpoints in base_type as [from_t into_t].
  destruct (chain_inputs _ _ _ _ _ _ _ _ _ from_t) as [middle_post_t right_beta_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry middle_post_t)) as middle_post_type.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ middle_post_type) as (_ & left_map & right_map & _).
  destruct (chain_inputs _ _ _ _ _ _ _ _ _ into_t) as [_ base_path_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry base_path_t)) as base_path_type.
  apply typed_cell_endpoints in base_path_type as [_ right_base_t].
  pose proof (PullbackChiForwardCarrierBaseProjection.forward_middle_typed v s S X t G Σ Γ registry St Xt tt family) as middle_t.
  pose proof (posted_square_readback_typed Σ Γ W H B forget raw left right restricted right_base first middle last right_beta
    Wt Ht Bt forget_t raw_t left_t right_t restricted_t right_base_t first_t middle_t last_t right_beta_t) as readout_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry readout_t)) as readout_type.
  apply typed_cell_endpoints in readout_type as [source_t expanded_t].
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ registry Wt Ht Bt raw_t left_t first_t forget_t)
    as post_first_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ht Bt raw_t forget_t) as raw_post_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ W B _ _ _ _ _ _ _
    Wt Bt raw_post_t left_map right_base_t post_first_t from_t into_t base_t) as last_compare_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_compare_t)) as last_compare_type.
  apply typed_cell_endpoints in last_compare_type as [_ final_t].
  exact (PullbackConeComparison.square_chain_typed Σ Γ W B _ _ _ _ _ _ _
    Wt Bt raw_post_t right_base_t source_t expanded_t final_t readout_t last_compare_t).
Qed.
End Readout.
