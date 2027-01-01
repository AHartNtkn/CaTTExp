(* The total-leg inverse of the pullback comparison comes from the original inverse. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import InverseObjectArrow PullbackChiFrame Presupposition ProductProjectionTyping
  ResidualFormation ResultTypeFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiPullbackComparisons FamilyChiRestrictionCones PullbackChiRightProjection.
Import FamilyChiRestriction FamilyChiRestrictionReverse.
Import ListNotations.

Local Opaque thenm postc pre glue reverse_map_equality.
Section InverseTotal.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition J_sig := pulled_chi_restricted_left v s S X t G.
Local Definition H := restricted_family_chi_right v s S X t G.
Local Definition Q := gen (family_chi_restriction_pullback v s S X t G) 0.
Local Definition J := gen J_sig 0.
Local Definition eqQ := ChiPullbackObjectEquality.chosen_chi_pullback_object_equality v s X G
  H (family_chi_right_restriction v s S X t G).
Local Definition into_Q := inverse_object_arrow Q H eqQ.
Local Definition projected := pullback_chi_right_projection v s S X t G.
Local Definition backward := family_chi_restriction_reverse v s S X t G.

Definition pullback_chi_inverse_total := thenm W Q J (thenm W H Q projected into_Q) backward.

Local Definition q1 := gen (family_chi_restriction_pullback v s S X t G) 1.
Local Definition q_return :=
  inverse_object_arrow_triangle false Q H eqQ q1
    (ChiPullbackMapComparison.chosen_chi_pullback_map_comparison v s X G H
      (family_chi_right_restriction v s S X t G)).

Theorem pullback_chi_inverse_total_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_total (mapT W J)).
Proof.
  intros checked St Xt tt family.
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ checked St Xt tt family)
    as (_ & _ & _ & projected_type).
  destruct (family_chi_restriction_pullback_typed v s S X t G Σ Γ checked Xt St tt family)
    as (_ & c_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked c_type)) as equality_type.
  change (derivable Σ (j_ty Γ (eqT star Q H))) in equality_type.
  apply typed_cell_endpoints in equality_type as [Qt Ht].
  pose proof (inverse_object_arrow_typed Σ Γ Q H eqQ Qt Ht c_type) as into_Q_type.
  destruct (family_chi_restriction_reverse_typed v s S X t G Σ Γ checked Xt St tt family) as [_ backward_type].
  change (derivable Σ (j_tm Γ projected (mapT W H))) in projected_type.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ checked projected_type))) as (_ & _ & Ws).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [Q] J)
    (Logic.proj2 (term_presupposition _ _ _ _ checked backward_type))) as (_ & Jt & _).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (thenm_typed Σ Γ W H Q projected into_Q Wt Ht Qt projected_type into_Q_type) as into_type.
  exact (thenm_typed Σ Γ W Q J _ backward Wt Qt Jt into_type backward_type).
Qed.
End InverseTotal.
