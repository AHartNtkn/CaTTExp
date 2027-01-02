(* The inverse-forward composite fixes the restricted right cone projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition Presupposition ProductProjectionTyping PullbackChiFrame
  ResultTypeFormation ResidualFormation RoundtripReadback SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport.
From CaTTExp.Derived Require Import PullbackChiForwardSquare PullbackChiInverse PullbackChiInverseLeftProjection
  PullbackChiInverseTotal PullbackChiInverseTotalTriangle PullbackChiLeftProjection PullbackChiRightProjection
  FamilyChiLeftRestriction FamilyChiRestrictionCones.
From CaTTExp.Facts Require DisplaySignatureFields.
Import ListNotations.

Local Opaque thenm postc pre glue pull_sg Rsg Lsg.

Section Roundtrip.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition A := gen (pulled_chi_right v s S X t G) 0.
Local Definition B := gen (pulled_chi_left v s S X t G) 0.
Local Definition C := gen (pulled_chi_restricted_right v s S X t G) 0.
Local Definition D := gen (pulled_chi_restricted_left v s S X t G) 0.
Local Definition inv := pullback_chi_inverse v s S X t G.
Local Definition fwd := pulled_chi_forward v s S X t G.
Local Definition fwd_E := family_restricted_chi v s S X t G.
Local Definition inv_E := pullback_chi_inverse_total v s S X t G.
Local Definition pi_L := pullback_chi_left_projection v s S X t G.
Local Definition pi_R := pullback_chi_right_projection v s S X t G.
Local Definition projected_fwd := thenm B D C pi_L fwd_E.
Local Definition projected_inv := thenm A B D inv pi_L.
Local Definition x0 := thenm A B C inv projected_fwd.
Local Definition x1 := thenm A D C projected_inv fwd_E.
Local Definition x2 := thenm A D C inv_E fwd_E.
Local Definition step01 := reverse_map_equality A C x1 x0 (assoc3 A B D C inv pi_L fwd_E).
Local Definition step12 :=
  term (postc (Cel (Hm A D projected_inv inv_E) (pullback_chi_inverse_left_square v s S X t G)) C fwd_E).
Local Definition first :=
  cylinder_endpoint_chain A C x0 x2 pi_R
    (cylinder_endpoint_chain A C x0 x1 x2 step01 step12)
    (pullback_chi_inverse_total_triangle v s S X t G).

Definition pullback_chi_right_projected_roundtrip :=
  roundtrip_readback A B C inv fwd pi_R projected_fwd first (pullback_chi_forward_square v s S X t G).
Definition pullback_chi_right_projected_roundtrip_type :=
  eqm A C (thenm A A C (thenm A B A inv fwd) pi_R) pi_R.

Theorem pullback_chi_right_projected_roundtrip_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_right_projected_roundtrip pullback_chi_right_projected_roundtrip_type).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_forward_square_typed v s S X t G Σ Γ registry St Xt tt family) as forward_square.
  pose proof (pullback_chi_inverse_left_square_typed v s S X t G Σ Γ registry St Xt tt family) as inverse_square.
  pose proof (pullback_chi_inverse_total_triangle_typed v s S X t G Σ Γ registry St Xt tt family) as triangle.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inv_t.
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as fwd_t.
  pose proof (pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as pi_L_t.
  destruct (FamilyChiRestrictionCone.family_chi_restriction_cone_typed v s S X t G Σ Γ registry Xt St tt family)
    as (_ & forward_beta & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forward_beta)) as forward_beta_type.
  apply typed_cell_endpoints in forward_beta_type as [_ fwd_E_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inv_t)) as inv_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fwd_E_t)) as forward_E_type.
  destruct (DisplaySignatureFields.unary_map_objects Σ Γ A B inv_type) as [At Bt].
  destruct (DisplaySignatureFields.unary_map_objects Σ Γ D C forward_E_type) as [Dt Ct].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forward_square)) as forward_square_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse_square)) as inverse_square_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry triangle)) as triangle_type.
  apply typed_cell_endpoints in forward_square_type as [_ projected_fwd_t].
  apply typed_cell_endpoints in inverse_square_type as [projected_inv_t inv_E_t].
  apply typed_cell_endpoints in triangle_type as [x2t pi_R_t].
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct inv_t projected_fwd_t) as x0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Ct projected_inv_t fwd_E_t) as x1t.
  pose proof (assoc3_typed Σ Γ A B D C inv pi_L fwd_E At Bt Dt Ct inv_t pi_L_t fwd_E_t) as assoc.
  pose proof (reverse_map_equality_typed Σ Γ A C x1 x0 _ At Ct x1t x0t assoc) as step01t.
  pose proof (sphere_post_equation_typed Σ Γ A D C projected_inv inv_E _ fwd_E
    registry At Dt Ct projected_inv_t inv_E_t inverse_square fwd_E_t) as step12t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ A C x0 x1 x2 _ _ At Ct x0t x1t x2t step01t step12t) as path.
  pose proof (cylinder_endpoint_chain_typed Σ Γ A C x0 x2 pi_R _ _ At Ct x0t x2t pi_R_t path triangle) as first_t.
  exact (roundtrip_readback_typed A B C inv fwd pi_R projected_fwd first _ Σ Γ
    registry At Bt Ct inv_t fwd_t pi_R_t projected_fwd_t first_t forward_square).
Qed.
End Roundtrip.
