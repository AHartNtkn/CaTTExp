(* The two base-cone presentations use the same target transport. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ChiInverseTargetEndpointAlgebra CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition FibrationPremiseTyping InverseReadback
  CanonicalCylinderEndpointCancellation Presupposition PullbackEndpointProjectionPasting ResultTypeFormation ResidualFormation SelfPullSupportingCoherences SolveLeftSquare
  SignatureProjectionTyping SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiBaseTrianglePostcomposition ChiBaseTriangleProjection ChiConeStructures
  ChiRightBaseEndpointNaturality ChiRightCoordinatePostcomposition ChiRightRestrictionTotalCoordinate LeftConeArrowAtMap PullbackChiInverseBaseTriangle PullbackChiInverseLeftNormalization
  PullbackChiInverseTriangleCoordinates PullbackChiInverseTotal PullbackChiInverseTotalTriangle PullbackChiRightProjection.
Import ListNotations.


Local Opaque chi_base_triangle_pasting post_chi_coordinate right_total_beta cone_beta Lsg assoc3 thenm postc glue reverse_map_equality.

Section Target.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition B_sig := PullbackChiInverseBaseTriangle.B_sig v s S X t G.
Local Definition B := gen B_sig 0.
Local Definition J := PullbackChiInverseBaseTriangle.J v s S X t G.
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition inv := PullbackChiInverseBaseTriangle.inv v s S X t G.
Local Definition b := gen (PullbackChiInverseBaseTriangle.L v s S X t G) 2.
Local Definition left := PullbackChiInverseBaseTriangle.left_cone v s S X t G.
Local Definition u := thenm J B X left (gen B_sig 2).
Local Definition prefixed := PullbackChiInverseBaseTriangle.prefixed v s S X t G.
Local Definition D := thenm W B X prefixed (gen B_sig 2).
Local Definition zE := PullbackChiRightProjection.zE v s S X t G.
Local Definition beta := PullbackChiInverseBaseTriangle.left_path v s S X t G false.
Local Definition j := assoc3 W J B X inv left (gen B_sig 2).
Local Definition tr := pullback_chi_inverse_triangle_coordinate v s S X t G false.
Local Definition trX := chi_base_triangle_pasting W J
  (PullbackChiInverseBaseTriangle.H v s S X t G) X inv
  (PullbackChiInverseBaseTriangle.chi_E v s S X t G)
  (PullbackChiInverseBaseTriangle.projected v s S X t G)
  (PullbackChiInverseBaseTriangle.r_projection v s S X t G false) (thenm J E X b p) (thenm W E X zE p)
  (pullback_chi_inverse_total_triangle v s S X t G)
  (PullbackChiInverseBaseTriangle.canonical_left_coord v s S X t G false)
  (PullbackChiInverseBaseTriangle.canonical_right_coord v s S X t G false).
Local Definition right := PullbackChiInverseBaseTriangle.right_cone v s S X t G.
Local Definition zX := thenm W E X zE p.
Local Definition u_on_f := thenm W J X inv u.
Local Definition r := cylinder_endpoint_chain W X D (thenm W B X right (gen B_sig 2)) zX
  (PullbackEndpointProjectionPasting.post_path W B X (gen B_sig 2) prefixed right
    (pullback_chi_inverse_base_triangle v s S X t G))
  (PullbackChiInverseBaseTriangle.right_path v s S X t G false).

Local Lemma endpoint_shape :
  pullback_chi_inverse_base_endpoint_type v s S X t G false =
  normalized_target_relation W J E X inv p b zE u D beta j trX r.
Proof.
  unfold pullback_chi_inverse_base_endpoint_type, chi_base_triangle_projection_type, normalized_target_relation.
  reflexivity.
Qed.

Local Definition old := thenm W J E inv b.
Local Definition flat := thenm W E X old p.
Local Definition nested := thenm W J X inv (thenm J E X b p).
Local Definition assoc := assoc3 W J E X inv b p.
Local Definition posted := PullbackEndpointProjectionPasting.post_path W E X p old zE tr.
Local Lemma posted_left_coordinate_shape :
  ChiBaseTrianglePostcomposition.left_post (PullbackChiInverseTriangleCoordinates.posting_J v s S X t G)
    (PullbackChiInverseTriangleCoordinates.posting_H v s S X t G) (PullbackChiInverseTriangleCoordinates.posting_E G) X
    (PullbackChiInverseTriangleCoordinates.chi_E v s S X t G)
    (PullbackChiInverseTriangleCoordinates.at_right v s S X t G) (PullbackChiInverseTriangleCoordinates.at_source v s S X t G) (PullbackChiInverseTriangleCoordinates.posting_p G)
    (PullbackChiInverseTriangleCoordinates.betaL v s S X t G false) =
  PullbackChiInverseBaseTriangle.canonical_left_coord v s S X t G false.
Proof.
  unfold ChiBaseTrianglePostcomposition.left_post, PullbackChiInverseBaseTriangle.canonical_left_coord,
    right_base_readback_coordinate, PullbackChiInverseTriangleCoordinates.betaL.
  cbv beta iota zeta.
  reflexivity.
Qed.
Local Lemma posted_right_coordinate_shape :
  ChiBaseTrianglePostcomposition.right_post (PullbackChiInverseTriangleCoordinates.posting_W v s S X t G)
    (PullbackChiInverseTriangleCoordinates.posting_H v s S X t G) (PullbackChiInverseTriangleCoordinates.posting_E G) X
    (PullbackChiInverseTriangleCoordinates.projected v s S X t G)
    (PullbackChiInverseTriangleCoordinates.at_right v s S X t G) (PullbackChiInverseTriangleCoordinates.at_target v s S X t G) (PullbackChiInverseTriangleCoordinates.posting_p G)
    (PullbackChiInverseTriangleCoordinates.betaR v s S X t G false) =
  PullbackChiInverseBaseTriangle.canonical_right_coord v s S X t G false.
Proof.
  unfold ChiBaseTrianglePostcomposition.right_post, PullbackChiInverseBaseTriangle.canonical_right_coord,
    right_base_readback_coordinate, PullbackChiInverseTriangleCoordinates.betaR.
  cbv beta iota zeta.
  reflexivity.
Qed.
Local Lemma posting_shape :
  pullback_chi_inverse_triangle_coordinate_posting_type v s S X t G =
  eqq W X flat zX posted (cylinder_endpoint_chain W X flat nested zX assoc trX).
Proof.
  unfold pullback_chi_inverse_triangle_coordinate_posting_type, chi_base_triangle_postcomposition_type,
    ChiBaseTrianglePostcomposition.posted_path.
  rewrite posted_left_coordinate_shape, posted_right_coordinate_shape.
  reflexivity.
Qed.

Definition pullback_chi_inverse_posted_target_normalization :=
  solve_left W X flat nested zX assoc posted trX
    (pullback_chi_inverse_triangle_coordinate_posting v s S X t G).
Definition pullback_chi_inverse_target_alignment :=
  normalized_target_alignment W J E X inv p b zE u D beta j tr trX r
    pullback_chi_inverse_posted_target_normalization
    (pullback_chi_inverse_base_endpoint v s S X t G false).
Definition pullback_chi_inverse_target_alignment_type :=
  normalized_target_alignment_type W J E X inv p b zE u D beta j tr r.

Theorem pullback_chi_inverse_target_alignment_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_target_alignment pullback_chi_inverse_target_alignment_type).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  destruct (pullback_chi_inverse_left_normalization_typed v s S X t G Σ Γ checked St Xt tt family)
    as (_ & betat & jt & _).
  change (derivable Σ (j_tm Γ beta (eqm J X u (thenm J E X b p)))) in betat.
  change (derivable Σ (j_tm Γ j (eqm W X D u_on_f))) in jt.
  pose proof (pullback_chi_inverse_base_endpoint_typed v s S X t G false Σ Γ checked St Xt tt family) as ep.
  rewrite endpoint_shape in ep.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ep)) as ep_type.
  apply typed_cell_endpoints in ep_type as [rt _].
  destruct (pullback_chi_inverse_triangle_coordinate_posting_typed v s S X t G Σ Γ checked St Xt tt family) as [tr_post bt].
  rewrite posting_shape in tr_post.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked tr_post)) as post_type.
  apply typed_cell_endpoints in post_type as [post_t post_comp].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W X flat nested zX assoc trX post_comp) as [assoc_t trXt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked assoc_t)) as assoc_type.
  apply typed_cell_endpoints in assoc_type as [flat_t nested_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked trXt)) as trX_type.
  apply typed_cell_endpoints in trX_type as [_ zXt].
  pose proof (pullback_chi_inverse_triangle_coordinate_typed v s S X t G false Σ Γ checked St Xt tt family) as trt.
  change (derivable Σ (j_tm Γ tr (eqm W E old zE))) in trt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked trt)) as tr_type.
  apply typed_cell_endpoints in tr_type as [_ zEt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rt)) as r_type.
  apply typed_cell_endpoints in r_type as [Dt _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked betat)) as beta_type.
  apply typed_cell_endpoints in beta_type as [ut _].
  pose proof (pullback_chi_inverse_total_typed v s S X t G Σ Γ checked St Xt tt family) as inv_t.
  change (derivable Σ (j_tm Γ inv (mapT W J))) in inv_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] J)
    (Logic.proj2 (term_presupposition _ _ _ _ checked inv_t))) as (_ & Jt & Ws).
  pose proof (Forall_inv Ws) as Wt.
  change (derivable Σ (j_tm Γ b (mapT J E))) in bt.
  pose proof (solve_left_typed Σ Γ W X flat nested zX assoc posted trX _
    checked Wt Xt flat_t nested_t zXt assoc_t post_t trXt tr_post) as norm.
  exact (normalized_target_alignment_typed Σ Γ W J E X inv p b zE u D beta j tr trX r _ _
    Wt Jt Et Xt inv_t pt bt zEt ut Dt betat jt trt trXt rt norm ep).
Qed.
End Target.
