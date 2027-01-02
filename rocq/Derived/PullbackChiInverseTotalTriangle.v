(* The inverse total projection factors back to the original right projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  InverseObjectArrow InverseReadback PullbackFormation Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation
  RoundtripReadback SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiPullbackSection FamilyChiRestrictionCones FamilyChiLeftRestriction
  FamilyChiReverseFromUnrestrictionSection FamilyChiTriangleConclusion PullbackChiInverseTotal PullbackChiRightProjection.
Import FamilyChiRestriction FamilyChiRestrictionCone FamilyChiRestrictionReverse FamilyChiFirstTriangle.
Import ListNotations.

Local Opaque thenm postc pre glue reverse_map_equality.
Section Triangle.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := PullbackChiInverseTotal.W v s S X t G.
Local Definition H := PullbackChiInverseTotal.H v s S X t G.
Local Definition Q := PullbackChiInverseTotal.Q v s S X t G.
Local Definition J := PullbackChiInverseTotal.J v s S X t G.
Local Definition q1 := PullbackChiInverseTotal.q1 v s S X t G.
Local Definition projected := pullback_chi_right_projection v s S X t G.
Local Definition back := family_chi_restriction_reverse v s S X t G.
Local Definition forward := family_chi_restriction_cone v s S X t G.
Local Definition comparison := family_restricted_chi v s S X t G.
Local Definition total_inverse := pullback_chi_inverse_total v s S X t G.
Local Definition into_Q := PullbackChiInverseTotal.into_Q v s S X t G.
Local Definition q_return := PullbackChiInverseTotal.q_return v s S X t G.
Local Definition f_beta := family_chi_restriction_projection v s S X t G.
Local Definition f_beta_inverse := reverse_map_equality J H (thenm J Q H forward q1) comparison f_beta.
Local Definition first := inverse_readback J Q H forward back q1 comparison
  (family_chi_reverse_triangle v s S X t G) f_beta_inverse.
Local Definition first_path := cylinder_endpoint_chain Q H (thenm Q J H back comparison) q1
  (thenm Q H H q1 (id_ob H)) first
  (reverse_map_equality Q H (thenm Q H H q1 (id_ob H)) q1 (unit_r Q H q1)).
Local Definition middle := inverse_readback Q H H q1 into_Q (id_ob H) (thenm Q J H back comparison) q_return first_path.

Definition pullback_chi_inverse_total_triangle :=
  inverse_projected_readback W H Q J H projected into_Q back comparison (id_ob H) projected middle (unit_r W H projected).

Theorem pullback_chi_inverse_total_triangle_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_total_triangle
    (eqm W H (thenm W J H total_inverse comparison) projected)).
Proof.
  intros checked St Xt tt family.
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ checked St Xt tt family)
    as (_ & _ & _ & projection).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ checked projection))) as (_ & Ht & Ws).
  pose proof (Forall_inv Ws) as Wt.
  destruct (PullbackChiInverseTotal.restricted_inverse_frame_typed v s S X t G Σ Γ checked St Xt tt family)
    as (_ & Qt & Jt & q1_type & into_t & backward_type & outer_sect & _).
  destruct (family_chi_restriction_cone_typed v s S X t G Σ Γ checked Xt St tt family)
    as (forward_type & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_type)) as beta_formed.
  apply typed_cell_endpoints in beta_formed as [composite_t comparison_type].
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Jt Ht composite_t comparison_type beta_type) as readback_type.
  pose proof (family_chi_reverse_triangle_typed v s S X t G Σ Γ checked Xt St tt family) as sect.
  pose proof (inverse_readback_typed J Q H forward back q1 comparison _ _ Σ Γ checked Jt Qt Ht forward_type
    backward_type q1_type comparison_type sect readback_type) as first_type.
  pose proof (object_identity_typed _ _ _ Ht) as IH.
  pose proof (thenm_typed _ _ _ _ _ _ _ Qt Ht Ht q1_type IH) as q1_unit.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Qt Ht q1_unit q1_type
    (unit_r_typed _ _ _ _ _ Qt Ht q1_type)) as q1_unit_back.
  pose proof (thenm_typed _ _ _ _ _ _ _ Qt Jt Ht backward_type comparison_type) as back_comp_type.
  pose proof (cylinder_endpoint_chain_typed _ _ Q H (thenm Q J H back comparison) q1
    (thenm Q H H q1 (id_ob H)) _ _ Qt Ht back_comp_type q1_type q1_unit first_type q1_unit_back) as path_type.
  pose proof (inverse_readback_typed Q H H q1 into_Q (id_ob H) (thenm Q J H back comparison) _ _
    Σ Γ checked Qt Ht Ht q1_type into_t IH back_comp_type outer_sect path_type) as middle_type.
  exact (inverse_projected_readback_typed W H Q J H projected into_Q back comparison (id_ob H) projected _ _
    Σ Γ checked Wt Ht Qt Jt Ht projection into_t backward_type comparison_type IH projection middle_type
    (unit_r_typed _ _ _ _ _ Wt Ht projection)).
Qed.
Local Definition reverse_restricted := restricted_chi_inverse v s S X t G.
Local Definition q_section := PullbackChiInverseTotal.q_section v s S X t G.
Local Definition after_proj := thenm Q H J q1 reverse_restricted.
Local Definition back_at_projection :=
  inverse_readback H Q J into_Q q1 back reverse_restricted q_section (reflT (mapT H J) reverse_restricted).
Local Definition before_proj := thenm J Q H forward q1.
Local Definition y0 := thenm J H J comparison reverse_restricted.
Local Definition y1 := thenm J H J before_proj reverse_restricted.
Local Definition y2 := thenm J Q J forward after_proj.
Local Definition y3 := thenm J Q J forward back.
Local Definition y4 := id_ob J.
Local Definition step01 :=
  term (postc (Cel (Hm J H comparison before_proj) f_beta_inverse) J reverse_restricted).

Definition restricted_chi_first_inverse_triangle :=
  cylinder_endpoint_chain J J y0 y2 y4
    (cylinder_endpoint_chain J J y0 y1 y2 step01 (assoc3 J Q H J forward q1 reverse_restricted))
    (cylinder_endpoint_chain J J y2 y3 y4 (wh J Q J forward after_proj back back_at_projection)
      (family_chi_first_triangle v s S X t G)).

Theorem restricted_chi_first_inverse_triangle_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ restricted_chi_first_inverse_triangle (eqm J J y0 y4)).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiInverseTotal.restricted_inverse_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ht & Qt & Jt & q1_t & into_t & back_t & _ & section_t).
  destruct (family_chi_restriction_cone_typed v s S X t G Σ Γ registry Xt St tt family)
    as (forward_t & beta_t & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry beta_t)) as beta_type.
  apply typed_cell_endpoints in beta_type as [before_t comparison_t].
  pose proof (reverse_map_equality_typed Σ Γ J H before_proj comparison f_beta Jt Ht before_t comparison_t beta_t)
    as beta_back.
  pose proof (restricted_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inverse_t.
  pose proof (unary_map_refl_typed Σ Γ H J reverse_restricted Ht Jt inverse_t) as inverse_id.
  pose proof (inverse_readback_typed H Q J into_Q q1 back reverse_restricted q_section _ Σ Γ registry
    Ht Qt Jt into_t q1_t back_t inverse_t section_t inverse_id) as back_at_projection_t.
  pose proof (thenm_typed Σ Γ Q H J q1 reverse_restricted Qt Ht Jt q1_t inverse_t) as after_t.
  pose proof (thenm_typed Σ Γ J H J comparison reverse_restricted Jt Ht Jt comparison_t inverse_t) as y0t.
  pose proof (thenm_typed Σ Γ J H J before_proj reverse_restricted Jt Ht Jt before_t inverse_t) as y1t.
  pose proof (thenm_typed Σ Γ J Q J forward after_proj Jt Qt Jt forward_t after_t) as y2t.
  pose proof (thenm_typed Σ Γ J Q J forward back Jt Qt Jt forward_t back_t) as y3t.
  pose proof (object_identity_typed Σ Γ J Jt) as y4t.
  pose proof (sphere_post_equation_typed Σ Γ J H J comparison before_proj f_beta_inverse reverse_restricted
    registry Jt Ht Jt comparison_t before_t beta_back inverse_t) as step01t.
  pose proof (assoc3_typed Σ Γ J Q H J forward q1 reverse_restricted Jt Qt Ht Jt forward_t q1_t inverse_t) as step12t.
  pose proof (wh_typed Σ Γ J Q J forward after_proj back back_at_projection
    registry Jt Qt Jt forward_t after_t back_t back_at_projection_t) as step23t.
  pose proof (family_chi_first_triangle_typed v s S X t G Σ Γ registry Xt St tt family) as step34t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ J J y0 y1 y2 _ _ Jt Jt y0t y1t y2t step01t step12t) as step02t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ J J y2 y3 y4 _ _ Jt Jt y2t y3t y4t step23t step34t) as step24t.
  exact (cylinder_endpoint_chain_typed Σ Γ J J y0 y2 y4 _ _ Jt Jt y0t y2t y4t step02t step24t).
Qed.
End Triangle.
