(* The total-leg inverse of the pullback comparison comes from the original inverse. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import InverseObjectArrow PullbackChiFrame PullbackFormation Presupposition ProductProjectionTyping
  SelfPullSupportingCoherences
  ResidualFormation ResultTypeFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiPullbackComparisons ChiPullbackSection FamilyChiRestrictionCones PullbackChiRightProjection.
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
Local Definition q_comparison :=
  ChiPullbackMapComparison.chosen_chi_pullback_map_comparison v s X G H
    (family_chi_right_restriction v s S X t G).

Local Definition q_return := inverse_object_arrow_triangle false Q H eqQ q1 q_comparison.
Local Definition q_section := inverse_object_arrow_triangle true Q H eqQ q1 q_comparison.
Definition restricted_chi_inverse := thenm H Q J into_Q backward.

Local Lemma restricted_inverse_frame_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ H star) /\ derivable Σ (j_tm Γ Q star) /\ derivable Σ (j_tm Γ J star) /\
  derivable Σ (j_tm Γ q1 (mapT Q H)) /\ derivable Σ (j_tm Γ into_Q (mapT H Q)) /\
  derivable Σ (j_tm Γ backward (mapT Q J)) /\
  derivable Σ (j_tm Γ q_return (eqm H H (thenm H Q H into_Q q1) (id_ob H))) /\
  derivable Σ (j_tm Γ q_section (eqm Q Q (thenm Q H Q q1 into_Q) (id_ob Q))).
Proof.
  intros checked St Xt tt family.
  destruct (family_chi_restriction_pullback_typed v s S X t G Σ Γ checked Xt St tt family)
    as (restriction & eqQt & identifies).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked eqQt)) as equality_type.
  change (derivable Σ (j_ty Γ (eqT star Q H))) in equality_type.
  apply typed_cell_endpoints in equality_type as [Qt Ht].
  pose proof (inverse_object_arrow_typed Σ Γ Q H eqQ Qt Ht eqQt) as into_t.
  destruct (family_chi_restriction_reverse_typed v s S X t G Σ Γ checked Xt St tt family) as [_ backward_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [Q] J)
    (Logic.proj2 (term_presupposition _ _ _ _ checked backward_t))) as (_ & Jt & _).
  destruct (chosen_chi_inverse_data_typed v s X G Σ Γ checked Xt family)
    as (Lt & Rt & ft & _).
  pose proof (pull_first_projection_typed Σ Γ H (chosen_chi_left v s X G) (chosen_chi_right v s X G)
    (family_chi_right_restriction v s S X t G) (chosen_chi_forward v s X G)
    checked Ht Lt Rt restriction ft) as q1_t.
  pose proof (inverse_object_arrow_triangle_typed Σ Γ false Q H eqQ q1 q_comparison Qt Ht eqQt q1_t identifies) as return_t.
  pose proof (inverse_object_arrow_triangle_typed Σ Γ true Q H eqQ q1 q_comparison Qt Ht eqQt q1_t identifies) as section_t.
  repeat split; assumption.
Qed.

Theorem restricted_chi_inverse_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ restricted_chi_inverse (mapT H J)).
Proof.
  intros checked St Xt tt family.
  destruct (restricted_inverse_frame_typed Σ Γ checked St Xt tt family) as
    (Ht & Qt & Jt & _ & into_t & back_t & _).
  exact (thenm_typed Σ Γ H Q J into_Q backward Ht Qt Jt into_t back_t).
Qed.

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
  destruct (restricted_inverse_frame_typed Σ Γ checked St Xt tt family) as
    (Ht & Qt & Jt & _ & into_Q_type & backward_type & _).
  change (derivable Σ (j_tm Γ projected (mapT W H))) in projected_type.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ checked projected_type))) as (_ & _ & Ws).
  pose proof (Forall_inv Ws) as Wt.
  pose proof (thenm_typed Σ Γ W H Q projected into_Q Wt Ht Qt projected_type into_Q_type) as into_type.
  exact (thenm_typed Σ Γ W Q J _ backward Wt Qt Jt into_type backward_type).
Qed.
Theorem pullback_chi_inverse_total_associate_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (assoc3 W H Q J projected into_Q backward)
    (eqm W J pullback_chi_inverse_total (thenm W H J projected restricted_chi_inverse))).
Proof.
  intros checked St Xt tt family.
  destruct (restricted_inverse_frame_typed Σ Γ checked St Xt tt family) as
    (Ht & Qt & Jt & _ & into_t & back_t & _).
  destruct (pullback_chi_right_projection_coordinates_typed v s S X t G Σ Γ checked St Xt tt family)
    as (_ & _ & _ & projected_t).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] H)
    (Logic.proj2 (term_presupposition _ _ _ _ checked projected_t))) as (_ & _ & Ws).
  exact (assoc3_typed Σ Γ W H Q J projected into_Q backward (Forall_inv Ws) Ht Qt Jt projected_t into_t back_t).
Qed.
End InverseTotal.
