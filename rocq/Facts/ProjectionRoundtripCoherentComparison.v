(* Compare the normalized left projection with the prewhiskered restricted right return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  Presupposition ProductProjectionTyping ProjectedTriangleHead ProjectedTriangleUnitTail ProjectionRoundtripReturnCoherence
  PrefixedProjectedInverseReturn PullbackConeComparison ResultTypeFormation RoundtripReadback
  SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences SphereBridgeTyping UnaryAdjointTriangle
  UnaryArrowTransport UnaryPathAlgebra.

Local Definition post W X Y a b p h := term (postc (Cel (Hm W X a b) h) Y p).
Local Opaque thenm postc pre glue reverse_map_equality.

Section Comparison.
Context (A B C D f g p q F G first second r : tm).
Local Definition qG := thenm B D C q G.
Local Definition FG := thenm C D C F G.
Local Definition GF := thenm D C D G F.
Local Definition JD := id_ob D.
Local Definition f_q := thenm A B D f q.
Local Definition p_F := thenm A C D p F.
Local Definition gp := thenm B A C g p.
Local Definition roundtrip := thenm A B A f g.
Local Definition start := thenm A A C roundtrip p.
Local Definition start_F := thenm A C D start F.
Local Definition x0 := thenm A B C f qG.
Local Definition pub := ProjectionRoundtripReturnCoherence.prefix_first A B C D f g p q G second.
Local Definition base_assoc := RoundtripReadback.step01 A B C D f q G.
Local Definition start_assoc := assoc3 A B A C f g p.
Local Definition left_head := ProjectionRoundtripReturnCoherence.normalized_head A B C D f g p q F G first second.
Local Definition lhs :=
  projection_roundtrip_normalized_post A B C D f g p q F G first second (unary_right_triangle_at_forward C D F G r).
Local Definition restricted_source := thenm C C D FG F.
Local Definition restricted_group := thenm C D D F GF.
Local Definition restricted_id := thenm C D D F JD.
Local Definition left_nested := thenm A C D p restricted_source.
Local Definition left_group := thenm A C D p restricted_id.
Local Definition right_group := thenm A D D f_q JD.
Local Definition right_at := thenm A D D p_F JD.
Local Definition base_path :=
  cylinder_endpoint_chain C D restricted_source restricted_group restricted_id (assoc3 C D C D F G F)
    (wh C D D F GF JD r).
Local Definition left_tail := wh A C D p restricted_id F (unit_r C D F).
Local Definition middle_left := wh A C D p restricted_source restricted_id base_path.
Local Definition middle_right :=
  let head := cylinder_endpoint_chain A C start x0 (thenm A D C f_q G) pub base_assoc in
  let step := thenm A C D (thenm A D C f_q G) F in
  let grouped := thenm A D D f_q GF in
  cylinder_endpoint_chain A D start_F grouped right_group
    (cylinder_endpoint_chain A D start_F step grouped (post A C D start (thenm A D C f_q G) F head)
      (assoc3 A D C D f_q G F)) (wh A D D f_q GF JD r).
Local Definition square_jump := post A D D f_q p_F JD first.
Local Definition square_assoc := assoc3 A C D D p F JD.
Local Definition square_path := cylinder_endpoint_chain A D right_group right_at left_group square_jump square_assoc.
Local Definition right_tail := cylinder_endpoint_chain A D right_group f_q p_F (unit_r A D f_q) first.
Local Definition rhs_prefix :=
  prefixed_projected_inverse_return A B C D D f q G F JD start gp start_assoc second r.
Definition projection_roundtrip_right_route :=
  cylinder_endpoint_chain A D start_F right_group p_F rhs_prefix right_tail.
Local Definition join := PullbackConeComparison.square_chain A D start_F p_F.
Local Definition chain := cylinder_endpoint_chain A D.

Local Definition regroup_tail :=
  projected_triangle_unit_tail A C D p F restricted_source restricted_group
    (assoc3 C D C D F G F) (wh C D D F GF JD r).
Local Definition left_tail_split := chain left_nested left_group p_F middle_left left_tail.
Local Definition first_left := chain start_F left_nested p_F left_head left_tail_split.
Local Definition left_inner := chain start_F left_nested left_group left_head middle_left.
Local Definition second_left := chain start_F left_group p_F left_inner left_tail.
Local Definition move_across :=
  projected_triangle_head A C D C D f_q p F G F JD start x0 pub base_assoc first r.
Local Definition right_inner := chain start_F right_group left_group middle_right square_path.
Local Definition third_left := chain start_F left_group p_F right_inner left_tail.
Local Definition right_tail_join := chain right_group left_group p_F square_path left_tail.
Local Definition fourth_left := chain start_F right_group p_F middle_right right_tail_join.
Local Definition right_tail_assoc := chain right_group right_at p_F square_jump (chain right_at left_group p_F square_assoc left_tail).
Local Definition tail_coherence :=
  PullbackConeComparison.square_chain A D right_group p_F right_tail_join right_tail_assoc right_tail
    (unary_path_associativity A D right_group right_at left_group p_F square_jump square_assoc left_tail)
    (projected_triangle_square_tail A C D f_q p F first).
Local Definition fifth_left := chain start_F right_group p_F middle_right right_tail.
Local Definition final_prefix_coherence :=
  prefixed_projected_inverse_return_coherence A B C D D f q G F JD start gp start_assoc second r.
Definition projection_roundtrip_right_route_coherence :=
  join lhs second_left projection_roundtrip_right_route
    (join lhs first_left second_left
      (unary_path_tail_congruence A D start_F left_nested p_F left_head (ProjectedTriangleUnitTail.under_left A C D p F restricted_source restricted_group (assoc3 C D C D F G F) (wh C D D F GF JD r)) left_tail_split regroup_tail)
      (unary_path_associativity_reverse A D start_F left_nested left_group p_F left_head middle_left left_tail))
    (join second_left fourth_left projection_roundtrip_right_route
      (join second_left third_left fourth_left
        (unary_path_head_congruence A D start_F left_group p_F left_inner right_inner left_tail move_across)
        (unary_path_associativity A D start_F right_group left_group p_F middle_right square_path left_tail))
      (join fourth_left fifth_left projection_roundtrip_right_route
        (unary_path_tail_congruence A D start_F right_group p_F middle_right right_tail_join right_tail tail_coherence)
        (unary_path_head_congruence A D start_F right_group p_F middle_right rhs_prefix right_tail final_prefix_coherence))).

Theorem projection_roundtrip_right_route_coherence_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ g (mapT B A)) ->
  derivable Σ (j_tm Γ p (mapT A C)) -> derivable Σ (j_tm Γ q (mapT B D)) ->
  derivable Σ (j_tm Γ F (mapT C D)) -> derivable Σ (j_tm Γ G (mapT D C)) ->
  derivable Σ (j_tm Γ first (eqm A D f_q p_F)) ->
  derivable Σ (j_tm Γ second (eqm B C gp qG)) ->
  derivable Σ (j_tm Γ r (eqm D D GF JD)) ->
  derivable Σ (j_tm Γ projection_roundtrip_right_route_coherence (eqq A D start_F p_F lhs projection_roundtrip_right_route)).
Proof.
  intros reg At Bt Ct Dt ft gt pt qt Ft Gt first_t second_t rt.
  pose proof (object_identity_typed _ _ _ Dt) as JDt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt At Ct gt pt) as gpt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt At ft gt) as roundtrip_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At At Ct roundtrip_t pt) as start_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt start_t Ft) as start_Ft.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Dt ft qt) as f_qt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt pt Ft) as p_Ft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Dt Ct qt Gt) as qGt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft qGt) as x0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft gpt) as mid_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Ct f_qt Gt) as x1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Ct p_Ft Gt) as x2t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ct Dt Ct Ft Gt) as FGt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt Ct Dt Gt Ft) as GFt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Ct pt FGt) as x3t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt At Ct ft gt pt) as start_assoc_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt Dt Ct ft qt Gt) as assoc_back.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ At Ct x1t x0t assoc_back) as base_assoc_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg At Bt Ct ft gpt qGt second_t) as second_wh.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct start_t mid_t x0t start_assoc_t second_wh) as pub_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg At Dt Ct f_qt p_Ft first_t Gt) as first_post.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Ct Dt Ct pt Ft Gt) as last_assoc.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct x0t x1t x2t base_assoc_t first_post) as mid_path.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct x0t x2t x3t mid_path last_assoc) as step_path.
  pose proof (cylinder_endpoint_chain_typed _ _ A C _ _ _ _ _ At Ct start_t x0t x3t pub_t step_path) as head_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ct Ct Dt FGt Ft) as restricted_source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ct Dt Dt Ft GFt) as restricted_group_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ct Dt Dt Ft JDt) as restricted_id_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt pt restricted_source_t) as left_nested_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt pt restricted_id_t) as left_group_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Dt f_qt JDt) as right_group_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Dt p_Ft JDt) as right_at_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Ct Dt Ct Dt Ft Gt Ft) as restricted_assoc_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Ct Dt Dt Ft GFt JDt rt) as restricted_wh_t.
  pose proof (cylinder_endpoint_chain_typed _ _ C D _ _ _ _ _
    Ct Dt restricted_source_t restricted_group_t restricted_id_t restricted_assoc_t restricted_wh_t) as base_path_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt pt restricted_source_t restricted_id_t base_path_t) as middle_left_t.
  pose proof (unit_r_typed _ _ _ _ _ Ct Dt Ft) as last_unit_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt pt restricted_id_t Ft last_unit_t) as left_tail_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg At Ct Dt start_t x3t head_t Ft) as posted_head_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt x3t Ft) as head_boundary_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Ct Ct Dt pt FGt Ft) as head_assoc_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt start_Ft head_boundary_t left_nested_t posted_head_t head_assoc_t) as left_head_t.
  pose proof (projected_triangle_unit_tail_typed Σ Γ A C D p F restricted_source restricted_group _ _
    At Ct Dt pt Ft restricted_source_t restricted_group_t restricted_assoc_t restricted_wh_t) as regroup_tail_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ reg regroup_tail_t)) as tail_formed.
  apply typed_cell_endpoints in tail_formed as [left_unsplit_t left_split_t].
  pose proof (projected_triangle_head_typed Σ Γ A C D C D f_q p F G F JD start x0 pub base_assoc first r
    At Ct Dt Ct Dt f_qt pt Ft Gt Ft JDt start_t x0t pub_t base_assoc_t first_t rt) as move_across_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ reg move_across_t)) as move_formed.
  apply typed_cell_endpoints in move_formed as [left_inner_t right_inner_t].
  pose proof (prefixed_projected_inverse_return_coherence_typed Σ Γ A B C D D f q G F JD start gp start_assoc second r
    At Bt Ct Dt Dt ft qt Gt Ft JDt start_t gpt start_assoc_t second_t rt) as final_prefix_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ reg final_prefix_t)) as prefix_formed.
  apply typed_cell_endpoints in prefix_formed as [middle_right_t rhs_prefix_t].
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg At Dt Dt f_qt p_Ft first_t JDt) as jump_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Ct Dt Dt pt Ft JDt) as square_assoc_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt right_group_t right_at_t left_group_t jump_t square_assoc_t) as square_path_t.
  pose proof (projected_triangle_square_tail_typed Σ Γ A C D f_q p F first At Ct Dt f_qt pt Ft first_t) as tail_square_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ reg tail_square_t)) as right_tail_type.
  apply typed_cell_endpoints in right_tail_type as [right_tail_assoc_t right_tail_t].
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt right_group_t left_group_t p_Ft square_path_t left_tail_t) as right_tail_join_t.
  pose proof (unary_path_associativity_typed Σ Γ A D right_group right_at left_group p_F square_jump square_assoc left_tail
    At Dt right_group_t right_at_t left_group_t p_Ft jump_t square_assoc_t left_tail_t) as right_tail_regroup_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt right_group_t p_Ft right_tail_join_t right_tail_assoc_t right_tail_t right_tail_regroup_t tail_square_t) as tail_coherence_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft left_nested_t p_Ft left_head_t left_unsplit_t left_split_t regroup_tail_t) as step0.
  pose proof (unary_path_associativity_reverse_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft left_nested_t left_group_t p_Ft left_head_t middle_left_t left_tail_t) as step1.
  pose proof (unary_path_head_congruence_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft left_group_t p_Ft left_inner_t right_inner_t left_tail_t move_across_t) as step2.
  pose proof (unary_path_associativity_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft right_group_t left_group_t p_Ft middle_right_t square_path_t left_tail_t) as step3.
  pose proof (unary_path_tail_congruence_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft right_group_t p_Ft middle_right_t right_tail_join_t right_tail_t tail_coherence_t) as step4.
  pose proof (unary_path_head_congruence_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft right_group_t p_Ft middle_right_t rhs_prefix_t right_tail_t final_prefix_t) as step5.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt start_Ft left_nested_t p_Ft left_head_t left_unsplit_t) as lhs_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt start_Ft left_nested_t p_Ft left_head_t left_split_t) as left1_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt start_Ft left_group_t p_Ft left_inner_t left_tail_t) as left2_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt start_Ft left_group_t p_Ft right_inner_t left_tail_t) as left3_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt start_Ft right_group_t p_Ft middle_right_t right_tail_join_t) as left4_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt start_Ft right_group_t p_Ft middle_right_t right_tail_t) as left5_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt start_Ft right_group_t p_Ft rhs_prefix_t right_tail_t) as rhs_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft p_Ft lhs_t left1_t left2_t step0 step1) as left_cmp.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft p_Ft left2_t left3_t left4_t step2 step3) as middle_cmp.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft p_Ft left4_t left5_t rhs_t step4 step5) as right_cmp.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft p_Ft left2_t left4_t rhs_t middle_cmp right_cmp) as rest.
  exact (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt start_Ft p_Ft lhs_t left2_t rhs_t left_cmp rest).
Qed.
End Comparison.
