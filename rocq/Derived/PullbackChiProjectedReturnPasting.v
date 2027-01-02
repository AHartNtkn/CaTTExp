(* The actual projected left return is induced by the inverse agreement and forward square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  InverseComparisonRouteCoherence PrefixedProjectedInverseReturn PrefixedProjectedInverseUnit
  Presupposition ProductProjectionTyping ProjectionRoundtripCoherentComparison PullbackChiFrame PullbackConeComparison
  ResultTypeFormation SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences SphereBridgeTyping
  UnaryAdjointTriangle UnaryPathAlgebra UnaryWhiskPathCongruence.
From CaTTExp.Facts Require DisplaySignatureFields.
From CaTTExp.Derived Require Import FamilyChiLeftRestriction FamilyChiRestrictionCones PullbackChiForwardSquare
  PullbackChiInverse PullbackChiInverseLeftProjection PullbackChiInverseTotal PullbackChiInverseTotalTriangle
  PullbackChiInverseReturnCoherence PullbackChiRestrictedAdjoint
  PullbackChiLeftProjectedRoundtrip PullbackChiLeftProjectedReturnCoherence PullbackChiLeftProjection PullbackChiRightProjection.
Import ListNotations.

Local Opaque thenm postc pre glue pull_sg Rsg Lsg.
Section Roundtrip.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition A := gen (pulled_chi_left v s S X t G) 0.
Local Definition B := gen (pulled_chi_right v s S X t G) 0.
Local Definition C := gen (pulled_chi_restricted_left v s S X t G) 0.
Local Definition D := gen (pulled_chi_restricted_right v s S X t G) 0.
Local Definition fwd := pulled_chi_forward v s S X t G.
Local Definition inv := pullback_chi_inverse v s S X t G.
Local Definition fwd_E := family_restricted_chi v s S X t G.
Local Definition inv_E := restricted_chi_inverse v s S X t G.
Local Definition pi_L := pullback_chi_left_projection v s S X t G.
Local Definition pi_R := pullback_chi_right_projection v s S X t G.
Local Definition projected_inverse := thenm B A C inv pi_L.
Local Definition projected_then_inverse := thenm B D C pi_R inv_E.
Local Definition inverse_total := pullback_chi_inverse_total v s S X t G.
Local Definition inverse_association :=
  assoc3 B D (PullbackChiInverseTotal.Q v s S X t G) C pi_R
    (PullbackChiInverseTotal.into_Q v s S X t G) (PullbackChiInverseTotal.backward v s S X t G).
Local Definition inverse_square := cylinder_endpoint_chain B C projected_inverse inverse_total projected_then_inverse
  (pullback_chi_inverse_left_square v s S X t G) inverse_association.

Local Definition r := restricted_chi_right_inverse_triangle v s S X t G.
Local Definition square := pullback_chi_forward_square v s S X t G.
Local Definition source := thenm A A C (thenm A B A fwd inv) pi_L.
Local Definition posted :=
  term (postc (Cel (Hm A C source pi_L) (pullback_chi_left_projected_roundtrip v s S X t G)) D fwd_E).
Local Definition chain := cylinder_endpoint_chain A D.
Local Definition left_map := thenm A C D source fwd_E.
Local Definition right_map := thenm A C D pi_L fwd_E.
Local Definition gp := thenm B A C inv pi_L.
Local Definition f_q := thenm A B D fwd pi_R.
Local Definition qG := thenm B D C pi_R inv_E.
Local Definition I := id_ob D.
Local Definition pK := thenm B C D gp fwd_E.
Local Definition f_pK := thenm A B D fwd pK.
Local Definition q_I := thenm B D D pi_R I.
Local Definition fp := thenm A B C fwd gp.
Local Definition fp_K := thenm A C D fp fwd_E.
Local Definition post_E Z a b h := term (postc (Cel (Hm Z C a b) h) D fwd_E).
Local Definition left_square := pullback_chi_inverse_left_square v s S X t G.
Local Definition prefix := chain left_map fp_K f_pK
  (post_E A source fp (assoc3 A B A C fwd inv pi_L)) (assoc3 A B C D fwd gp fwd_E).
Local Definition right_head :=
  PrefixedProjectedInverseReturn.after_inverse B C D D pi_R inv_E fwd_E I gp inverse_square r.
Local Definition unit_step :=
  prefixed_projected_inverse_unit A B D fwd pi_R pK left_map right_map prefix right_head square.
Local Definition inverse_raw := pullback_chi_inverse_total_triangle v s S X t G.
Local Definition inverse_normal := pullback_chi_inverse_total_return_normalized v s S X t G.
Local Definition before := thenm B C D inverse_total fwd_E.
Local Definition post_left_square := post_E B gp inverse_total left_square.
Local Definition inverse_route_raw := cylinder_endpoint_chain B D pK before pi_R post_left_square inverse_raw.
Local Definition inverse_route_with_normalized :=
  cylinder_endpoint_chain B D pK before pi_R post_left_square inverse_normal.
Local Definition inverse_route_glued := cylinder_endpoint_chain B D pK q_I pi_R right_head (unit_r B D pi_R).
Local Definition reshape_inverse :=
  inverse_comparison_route_coherence B C D D pi_R inv_E fwd_E I gp inverse_total pi_R left_square inverse_association r
    (unit_r B D pi_R).
Local Definition compare_inverse_total :=
  unary_path_tail_congruence B D pK before pi_R post_left_square inverse_raw inverse_normal
    (pullback_chi_inverse_total_return_coherence v s S X t G).
Local Definition inverse_route_coherence :=
  unary_path_comparison_reverse B D pK pi_R inverse_route_raw inverse_route_glued
    (PullbackConeComparison.square_chain B D pK pi_R inverse_route_raw inverse_route_with_normalized inverse_route_glued
      compare_inverse_total reshape_inverse).
Local Definition prefix_inverse := wh A B D fwd pK pi_R inverse_route_raw.
Local Definition prefix_glued := wh A B D fwd pK pi_R inverse_route_glued.
Local Definition prefix_coherence :=
  unary_pre_path_congruence A B D pK pi_R fwd inverse_route_glued inverse_route_raw inverse_route_coherence.
Local Definition glued_prefix := chain left_map f_pK f_q prefix prefix_glued.
Local Definition raw_prefix := chain left_map f_pK f_q prefix prefix_inverse.
Local Definition glued_route := chain left_map f_q right_map glued_prefix square.
Definition pullback_chi_projected_return_route := chain left_map f_q right_map raw_prefix square.
Local Definition glue_to_raw :=
  unary_path_head_congruence A D left_map f_q right_map glued_prefix raw_prefix square
    (unary_path_tail_congruence A D left_map f_pK f_q prefix prefix_glued prefix_inverse prefix_coherence).
Local Definition across :=
  projection_roundtrip_right_route_coherence A B C D fwd inv pi_L pi_R fwd_E inv_E square inverse_square r.
Local Definition normal :=
  pullback_chi_left_projected_return_normalized v s S X t G.
Local Definition right_route :=
  projection_roundtrip_right_route A B C D fwd inv pi_L pi_R fwd_E inv_E square inverse_square r.
Local Definition join := PullbackConeComparison.square_chain A D left_map right_map.
Definition pullback_chi_projected_return_pasting :=
  join posted right_route pullback_chi_projected_return_route
    (join posted normal right_route (pullback_chi_left_projected_return_coherence v s S X t G) across)
    (join right_route glued_route pullback_chi_projected_return_route unit_step glue_to_raw).

Theorem pullback_chi_projected_return_pasting_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_projected_return_pasting
    (eqq A D (thenm A C D source fwd_E) (thenm A C D pi_L fwd_E) posted
      pullback_chi_projected_return_route)).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_forward_square_typed v s S X t G Σ Γ registry St Xt tt family) as forward_square.
  pose proof (pullback_chi_inverse_left_square_typed v s S X t G Σ Γ registry St Xt tt family) as inverse_left.
  pose proof (pullback_chi_inverse_total_associate_typed v s S X t G Σ Γ registry St Xt tt family) as associate.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inv_t.
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as fwd_t.
  pose proof (pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as pi_L_t.
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & pi_R_t).
  pose proof (restricted_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inv_E_t.
  destruct (FamilyChiRestrictionCone.family_chi_restriction_cone_typed v s S X t G Σ Γ registry Xt St tt family)
    as (_ & forward_beta & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forward_beta)) as forward_beta_type.
  apply typed_cell_endpoints in forward_beta_type as [_ fwd_E_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inv_t)) as inv_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inv_E_t)) as inverse_E_type.
  destruct (DisplaySignatureFields.unary_map_objects Σ Γ B A inv_type) as [Bt At].
  destruct (DisplaySignatureFields.unary_map_objects Σ Γ D C inverse_E_type) as [Dt Ct].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse_left)) as inverse_left_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry associate)) as associate_type.
  apply typed_cell_endpoints in inverse_left_type as [projected_inverse_t inverse_total_t].
  apply typed_cell_endpoints in associate_type as [_ projected_then_inverse_t].
  pose proof (cylinder_endpoint_chain_typed Σ Γ B C projected_inverse inverse_total projected_then_inverse _ _
    Bt Ct projected_inverse_t inverse_total_t projected_then_inverse_t inverse_left associate) as inverse_square_t.
  pose proof (restricted_chi_right_inverse_triangle_typed v s S X t G Σ Γ registry St Xt tt family) as rt.
  pose proof (object_identity_typed _ _ _ Dt) as It.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt At Ct inv_t pi_L_t) as gpt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt At fwd_t inv_t) as roundtrip_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At At Ct roundtrip_t pi_L_t) as source_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct fwd_t gpt) as fpt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Dt fwd_t pi_R_t) as f_qt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt pi_L_t fwd_E_t) as right_map_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt source_t fwd_E_t) as left_map_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Ct Dt gpt fwd_E_t) as pKt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt fpt fwd_E_t) as fp_Kt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Dt fwd_t pKt) as f_pKt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Dt Dt pi_R_t It) as q_It.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt At Ct fwd_t inv_t pi_L_t) as start_assoc_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ registry At Ct Dt source_t fpt start_assoc_t fwd_E_t) as post_start_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt Ct Dt fwd_t gpt fwd_E_t) as inside_assoc_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt left_map_t fp_Kt f_pKt post_start_t inside_assoc_t) as prefix_t.
  pose proof (projection_roundtrip_right_route_coherence_typed A B C D fwd inv pi_L pi_R fwd_E inv_E square inverse_square r
    Σ Γ registry At Bt Ct Dt fwd_t inv_t pi_L_t pi_R_t fwd_E_t inv_E_t forward_square inverse_square_t rt) as across_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ registry Bt Ct Dt gpt inverse_total_t inverse_left fwd_E_t) as post_left_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Ct Dt inverse_total_t fwd_E_t) as before_t.
  pose proof (pullback_chi_inverse_total_triangle_typed v s S X t G Σ Γ registry St Xt tt family) as inverse_raw_t.
  pose proof (pullback_chi_inverse_total_return_coherence_typed v s S X t G Σ Γ registry St Xt tt family) as compare_right_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry compare_right_t)) as inverse_normal_type.
  apply typed_cell_endpoints in inverse_normal_type as [_ inverse_normal_t].
  pose proof (unit_r_typed _ _ _ _ _ Bt Dt pi_R_t) as unit_Rt.
  pose proof (inverse_comparison_route_coherence_typed Σ Γ B C D D pi_R inv_E fwd_E I gp inverse_total pi_R
    left_square inverse_association r (unit_r B D pi_R) Bt Ct Dt Dt pi_R_t inv_E_t fwd_E_t It gpt inverse_total_t pi_R_t
    inverse_left associate rt unit_Rt) as reshape_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry reshape_t)) as reshape_boundaries.
  apply typed_cell_endpoints in reshape_boundaries as [inverse_route_with_normalized_t inverse_route_glued_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry across_t)) as across_boundary.
  apply typed_cell_endpoints in across_boundary as [_ right_route_t].
  pose proof (cylinder_endpoint_chain_typed _ _ B D _ _ _ _ _
    Bt Dt pKt before_t pi_R_t post_left_t inverse_raw_t) as inverse_route_raw_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ B D _ _ _ _ _ _ _
    Bt Dt pKt before_t pi_R_t post_left_t inverse_raw_t inverse_normal_t compare_right_t) as compare_inverse_total_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ B D _ _ _ _ _ _ _
    Bt Dt pKt pi_R_t inverse_route_raw_t inverse_route_with_normalized_t inverse_route_glued_t compare_inverse_total_t reshape_t) as inverse_route_compare_t.
  pose proof (unary_path_comparison_reverse_typed Σ Γ B D _ _ _ _ _ Bt Dt pKt pi_R_t
    inverse_route_raw_t inverse_route_glued_t inverse_route_compare_t) as inverse_route_coherence_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry At Bt Dt fwd_t pKt pi_R_t inverse_route_glued_t) as prefix_glued_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry At Bt Dt fwd_t pKt pi_R_t inverse_route_raw_t) as prefix_inverse_t.
  pose proof (unary_pre_path_congruence_typed Σ Γ A B D _ _ fwd _ _ _
    At Bt Dt pKt pi_R_t fwd_t inverse_route_glued_t inverse_route_raw_t inverse_route_coherence_t) as prefix_coherence_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt left_map_t f_pKt f_qt prefix_t prefix_glued_t) as glued_prefix_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt left_map_t f_pKt f_qt prefix_t prefix_inverse_t) as raw_prefix_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt left_map_t f_qt right_map_t glued_prefix_t forward_square) as glued_route_t.
  pose proof (cylinder_endpoint_chain_typed _ _ A D _ _ _ _ _
    At Dt left_map_t f_qt right_map_t raw_prefix_t forward_square) as raw_route_t.
  pose proof (unary_path_tail_congruence_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt left_map_t f_pKt f_qt prefix_t prefix_glued_t prefix_inverse_t prefix_coherence_t) as tail_change.
  pose proof (unary_path_head_congruence_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt left_map_t f_qt right_map_t glued_prefix_t raw_prefix_t forward_square tail_change) as glue_to_raw_t.
  pose proof (pullback_chi_left_projected_return_coherence_typed v s S X t G Σ Γ registry St Xt tt family) as normalized_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry normalized_t)) as normalized_type.
  apply typed_cell_endpoints in normalized_type as [posted_t normal_t].
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt left_map_t right_map_t posted_t normal_t right_route_t normalized_t across_t) as through_square_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rt)) as restricted_right_type.
  apply typed_cell_endpoints in restricted_right_type as [ret_src _].
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Dt Ct pi_R_t inv_E_t) as qGt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Ct Dt qGt fwd_E_t) as qG_Ft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Dt Dt pi_R_t ret_src) as q_GFt.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ registry Bt Ct Dt gpt qGt inverse_square_t fwd_E_t) as inverse_square_post_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Bt Dt Ct Dt pi_R_t inv_E_t fwd_E_t) as ret_assoc_t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry Bt Dt Dt pi_R_t ret_src It rt) as ret_wh_t.
  pose proof (cylinder_endpoint_chain_typed _ _ B D _ _ _ _ _
    Bt Dt pKt qG_Ft q_GFt inverse_square_post_t ret_assoc_t) as right_head_prefix_t.
  pose proof (cylinder_endpoint_chain_typed _ _ B D _ _ _ _ _
    Bt Dt pKt q_GFt q_It right_head_prefix_t ret_wh_t) as right_head_t.
  pose proof (prefixed_projected_inverse_unit_typed Σ Γ A B D fwd pi_R pK left_map right_map prefix right_head square
    At Bt Dt fwd_t pi_R_t pKt left_map_t right_map_t prefix_t right_head_t forward_square) as unit_step_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt left_map_t right_map_t right_route_t glued_route_t raw_route_t unit_step_t glue_to_raw_t) as raw_step_t.
  exact (PullbackConeComparison.square_chain_typed Σ Γ A D _ _ _ _ _ _ _
    At Dt left_map_t right_map_t posted_t right_route_t raw_route_t through_square_t raw_step_t).
Qed.
End Roundtrip.
