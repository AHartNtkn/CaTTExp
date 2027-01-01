(* The two base-cone presentations use the same source transport. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ChiInverseSourceEndpointAlgebra CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition FibrationPremiseTyping FamilyPullbackCommaTyping FibrationUnaryWhiskering InverseReadback
  CanonicalCylinderEndpointCancellation Presupposition ProductProjectionTyping PullbackChiFrame PullbackChiPrefixProjection PullbackFormation PullbackEndpointProjectionPasting ResultTypeFormation ResidualFormation SelfPullSupportingCoherences SolveLeftSquare
  SignatureProjectionTyping SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiBaseTriangleProjection ChiLeftCoordinates FibrationCommaTyping
  ChiRightBaseEndpointNaturality ChiRightCoordinatePostcomposition ChiRightRestrictionTotalCoordinate LeftConeArrowAtMap PullbackChiInverseBaseTriangle PullbackChiInverseLeftNormalization
  PullbackChiInverseTriangleCoordinates PullbackChiInverseTotal PullbackChiInverseTotalTriangle PullbackChiRightProjection.
Import ListNotations.


Local Opaque chi_base_triangle_pasting cone_beta Lsg assoc3 thenm postc glue reverse_map_equality.

Section Source.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition V := PullbackChiRightProjection.V v s S X t G.
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition h := PullbackChiRightProjection.h v s S X t G.
Local Definition a := PullbackChiRightProjection.aE v s S X t G.
Local Definition J := PullbackChiInverseBaseTriangle.J v s S X t G.
Local Definition b := gen (PullbackChiInverseBaseTriangle.L v s S X t G) 1.
Local Definition B_sig := PullbackChiInverseBaseTriangle.B_sig v s S X t G.
Local Definition B := gen B_sig 0.
Local Definition d := gen B_sig 1.
Local Definition inv := PullbackChiInverseBaseTriangle.inv v s S X t G.
Local Definition left := PullbackChiInverseBaseTriangle.left_cone v s S X t G.
Local Definition right := PullbackChiInverseBaseTriangle.right_cone v s S X t G.
Local Definition prefixed := PullbackChiInverseBaseTriangle.prefixed v s S X t G.
Local Definition betaL := PullbackChiInverseBaseTriangle.left_path v s S X t G true.
Local Definition betaR := PullbackChiInverseBaseTriangle.right_path v s S X t G true.
Local Definition trB := pullback_chi_inverse_base_triangle v s S X t G.
Local Definition trV := pullback_chi_inverse_triangle_coordinate v s S X t G true.
Local Definition U := PullbackChiRightProjection.U S X t G.
Local Definition e := PullbackChiRightProjection.e S X t G.
Local Definition A := thenm W U E (PullbackChiRightProjection.ha v s S X t G) e.
Local Definition ell := PullbackChiRightProjection.lift_change v s S X t G.
Local Definition start := thenm W B V prefixed d.
Local Definition post_f := thenm W J V inv (thenm J B V left d).
Local Definition mid := thenm W J V inv b.
Local Definition right_d := thenm W B V right d.
Local Definition prefix :=
  cylinder_endpoint_chain W V start post_f mid
    (assoc3 W J B V inv left d) (wh W J V inv (thenm J B V left d) b betaL).
Local Definition full :=
  cylinder_endpoint_chain W V start right_d h (PullbackEndpointProjectionPasting.post_path W B V d prefixed right trB) betaR.

Local Lemma endpoint_shape :
  pullback_chi_inverse_base_endpoint_type v s S X t G true =
  eqq W V start h full (cylinder_endpoint_chain W V start mid h prefix trV).
Proof.
  unfold pullback_chi_inverse_base_endpoint_type, chi_base_triangle_projection_type.
  reflexivity.
Qed.

Local Definition path_normalization :=
  solve_left W V start mid h prefix full trV (pullback_chi_inverse_base_endpoint v s S X t G true).

Definition pullback_chi_inverse_source_alignment :=
  normalized_source_alignment W J B V E X inv left right d b h a p A ell betaL betaR trB trV path_normalization.
Definition pullback_chi_inverse_source_alignment_type :=
  normalized_source_alignment_type W J B V E X inv left right d b h a p A ell betaL betaR trB trV.

Theorem pullback_chi_inverse_source_alignment_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_source_alignment pullback_chi_inverse_source_alignment_type).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  pose proof (field 2 ltac:(cbv; lia)) as a_type.
  destruct (family_pullback_comma_typed Σ Γ v s E S X p t checked Et St Xt pt tt)
    as (Vt & Tt & _ & _ & h0t & _ & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Tt Et h0t a_type) as atype.
  pose proof (thenm_typed _ _ _ _ _ _ _ Vt Et Xt atype pt) as ut.
  destruct (lax_comma_generators_typed Σ Γ v s V X (thenm V E X a p) checked Vt Xt ut)
    as (Bt & dt & _ & _).
  destruct (lax_comma_generators_typed Σ Γ v s V E a checked Vt Et atype) as (Jt & bt & _ & _).
  destruct (pullback_chi_inverse_base_triangle_typed v s S X t G Σ Γ checked St Xt tt family)
    as [trBt _].
  pose proof (pullback_chi_inverse_base_endpoint_typed v s S X t G true Σ Γ checked St Xt tt family) as ep.
  rewrite endpoint_shape in ep.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ep)) as ep_type.
  apply typed_cell_endpoints in ep_type as [full_t concat].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W V start mid h prefix trV concat) as [prefix_t trVt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked prefix_t)) as prefix_type.
  apply typed_cell_endpoints in prefix_type as [start_t mid_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked trVt)) as trV_type.
  apply typed_cell_endpoints in trV_type as [_ ht].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked trBt)) as trB_type.
  apply typed_cell_endpoints in trB_type as [prefixed_t right_t].
  pose proof (pullback_chi_inverse_total_typed v s S X t G Σ Γ checked St Xt tt family) as inv_t.
  change (derivable Σ (j_tm Γ inv (mapT W J))) in inv_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ checked inv_t))) as (_ & _ & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (SolveLeftSquare.solve_left_typed Σ Γ W V start mid h prefix full trV _
    checked Wt Vt start_t mid_t ht prefix_t full_t trVt ep) as normalized.
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (Ut & _ & pulled_alpha_type & _ & target_compare).
  pose proof (pull_first_projection_typed Σ Γ E S X p t checked Et St Xt pt tt) as et.
  pose proof (pullback_chi_source_change_typed Σ Γ W V U E h
    (PullbackChiRightProjection.a' v s S X t G) a e
    (PullbackChiRightProjection.target_beta v s S X t G)
    checked Wt Vt Ut Et ht pulled_alpha_type atype et target_compare) as ellt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ellt)) as ell_type.
  apply typed_cell_endpoints in ell_type as [_ At].
  (* Read the two cone betas directly from the checked lifts. *)
  destruct (pullback_chi_inverse_left_normalization_typed v s S X t G Σ Γ checked St Xt tt family) as (_ & _ & _ & left_t).
  pose proof (Logic.proj1 (left_lift_coordinate_pair_typed v s X V (thenm V E X a p) Σ Γ J b _ _
    checked Vt Xt ut left_t)) as betaLt.
  pose proof (Logic.proj1 (left_lift_coordinate_pair_typed v s X V (thenm V E X a p) Σ Γ W h _ _
    checked Vt Xt ut right_t)) as betaRt.
  exact (normalized_source_alignment_typed Σ Γ W J B V E X inv left right d b h a p A ell betaL betaR trB trV _
    Wt Jt Bt Vt Et Xt inv_t left_t right_t dt bt ht atype pt At ellt betaLt betaRt trBt trVt normalized).
Qed.
End Source.
