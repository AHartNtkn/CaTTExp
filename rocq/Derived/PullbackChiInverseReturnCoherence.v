(* The path in the inverse arrow agreement is induced by the restricted right return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import InverseProjectedReturnCoherence Presupposition
  ProductProjectionTyping ResidualFormation ResultTypeFormation SelfPullProjectionCoherences.
From CaTTExp.Derived Require Import FamilyChiLeftRestriction FamilyChiRestrictionCones
  PullbackChiInverseTotal PullbackChiInverseTotalTriangle PullbackChiRestrictedAdjoint PullbackChiRightProjection.
Import FamilyChiRestriction FamilyChiRestrictionCone ListNotations.
Local Opaque thenm postc pre glue.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := PullbackChiInverseTotal.W v s S X t G.
Local Definition H := PullbackChiInverseTotal.H v s S X t G.
Local Definition Q := PullbackChiInverseTotal.Q v s S X t G.
Local Definition J := PullbackChiInverseTotal.J v s S X t G.
Local Definition projected := pullback_chi_right_projection v s S X t G.
Local Definition into_Q := PullbackChiInverseTotal.into_Q v s S X t G.
Local Definition back := PullbackChiInverseTotal.backward v s S X t G.
Local Definition f := family_restricted_chi v s S X t G.
Local Definition inv := pullback_chi_inverse_total v s S X t G.
Local Definition middle := PullbackChiInverseTotalTriangle.middle v s S X t G.
Local Definition original := pullback_chi_inverse_total_triangle v s S X t G.
Local Definition r := restricted_chi_right_inverse_triangle v s S X t G.
Local Definition beta := unit_r W H projected.
Local Definition id := id_ob H.
Definition pullback_chi_inverse_total_return_normalized :=
  inverse_projected_restricted_return W H Q J H projected into_Q back f id projected middle beta.
Definition pullback_chi_inverse_total_return_coherence :=
  inverse_projected_return_coherence W H Q J H projected into_Q back f id projected middle beta.

Theorem pullback_chi_inverse_total_return_coherence_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_total_return_coherence
    (eqq W H (thenm W J H inv f) projected original pullback_chi_inverse_total_return_normalized)).
Proof.
  intros checked St Xt tt family.
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ checked St Xt tt family)
    as (_ & _ & _ & projection).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ checked projection))) as (_ & Ht & Ws).
  pose proof (Forall_inv Ws) as Wt.
  destruct (PullbackChiInverseTotal.restricted_inverse_frame_typed v s S X t G Σ Γ checked St Xt tt family)
    as (_ & Qt & Jt & _ & into_t & back_t & _).
  destruct (family_chi_restriction_cone_typed v s S X t G Σ Γ checked Xt St tt family)
    as (_ & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_type)) as beta_formed.
  apply typed_cell_endpoints in beta_formed as [_ ft].
  pose proof (object_identity_typed _ _ _ Ht) as id_t.
  exact (inverse_projected_return_coherence_typed Σ Γ W H Q J H
    projected into_Q back f id projected middle beta Wt Ht Qt Jt Ht projection into_t back_t ft
    id_t projection (PullbackChiRestrictedAdjoint.middle_typed v s S X t G Σ Γ checked St Xt tt family)
    (unit_r_typed _ _ _ _ _ Wt Ht projection)).
Qed.
End Return.
