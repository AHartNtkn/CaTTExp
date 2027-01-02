(* The forward-inverse composite fixes the restricted left cone projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  Presupposition ProductProjectionTyping PullbackChiFrame ResultTypeFormation RoundtripReadback.
From CaTTExp.Facts Require DisplaySignatureFields.
From CaTTExp.Derived Require Import FamilyChiLeftRestriction FamilyChiRestrictionCones PullbackChiForwardSquare
  PullbackChiInverse PullbackChiInverseLeftProjection PullbackChiInverseTotal PullbackChiInverseTotalTriangle
  PullbackChiLeftProjection PullbackChiRightProjection.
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

Definition pullback_chi_left_projected_roundtrip :=
  projection_roundtrip A B C D fwd inv pi_L pi_R fwd_E inv_E
    (pullback_chi_forward_square v s S X t G) inverse_square (restricted_chi_first_inverse_triangle v s S X t G).
Definition pullback_chi_left_projected_roundtrip_type :=
  eqm A C (thenm A A C (thenm A B A fwd inv) pi_L) pi_L.

Theorem pullback_chi_left_projected_roundtrip_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_left_projected_roundtrip pullback_chi_left_projected_roundtrip_type).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_forward_square_typed v s S X t G Σ Γ registry St Xt tt family) as forward_square.
  pose proof (pullback_chi_inverse_left_square_typed v s S X t G Σ Γ registry St Xt tt family) as inverse_left.
  pose proof (pullback_chi_inverse_total_associate_typed v s S X t G Σ Γ registry St Xt tt family) as associate.
  pose proof (restricted_chi_first_inverse_triangle_typed v s S X t G Σ Γ registry St Xt tt family) as triangle.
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
  exact (projection_roundtrip_typed A B C D fwd inv pi_L pi_R fwd_E inv_E _ _ _ Σ Γ
    registry At Bt Ct Dt fwd_t inv_t pi_L_t pi_R_t fwd_E_t inv_E_t forward_square inverse_square_t triangle).
Qed.
End Roundtrip.
