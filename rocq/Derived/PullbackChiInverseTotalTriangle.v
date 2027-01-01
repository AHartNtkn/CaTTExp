(* The inverse total projection factors back to the original right projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  InverseObjectArrow InverseReadback PullbackFormation Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation
  SelfPullProjectionCoherences UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiPullbackSection FamilyChiRestrictionCones FamilyChiLeftRestriction
  FamilyChiReverseFromUnrestrictionSection PullbackChiInverseTotal PullbackChiRightProjection.
Import FamilyChiRestriction FamilyChiRestrictionCone FamilyChiRestrictionReverse.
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
  destruct (family_chi_restriction_pullback_typed v s S X t G Σ Γ checked Xt St tt family)
    as (restriction & equality & identifies).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked equality)) as QtHt.
  change (derivable Σ (j_ty Γ (eqT star Q H))) in QtHt.
  apply typed_cell_endpoints in QtHt as [Qt _].
  pose proof (inverse_object_arrow_typed Σ Γ Q H _ Qt Ht equality) as into_t.
  destruct (family_chi_restriction_reverse_typed v s S X t G Σ Γ checked Xt St tt family)
    as [_ backward_type].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [Q] J)
    (Logic.proj2 (term_presupposition _ _ _ _ checked backward_type))) as (_ & Jt & _).
  destruct (family_chi_restriction_cone_typed v s S X t G Σ Γ checked Xt St tt family)
    as (forward_type & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_type)) as beta_formed.
  apply typed_cell_endpoints in beta_formed as [composite_t comparison_type].
  destruct (ChiPullbackSection.chosen_chi_inverse_data_typed v s X G Σ Γ checked Xt family)
    as (Lt & Rt & ft & _).
  pose proof (PullbackFormation.pull_first_projection_typed Σ Γ H (ChiPullbackSection.chosen_chi_left v s X G) (ChiPullbackSection.chosen_chi_right v s X G)
    (family_chi_right_restriction v s S X t G) (ChiPullbackSection.chosen_chi_forward v s X G)
    checked Ht Lt Rt restriction ft) as q1_type.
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
  pose proof (inverse_object_arrow_triangle_typed Σ Γ false Q H _ q1 _ Qt Ht equality q1_type identifies) as outer_sect.
  pose proof (inverse_readback_typed Q H H q1 into_Q (id_ob H) (thenm Q J H back comparison) _ _
    Σ Γ checked Qt Ht Ht q1_type into_t IH back_comp_type outer_sect path_type) as middle_type.
  exact (inverse_projected_readback_typed W H Q J H projected into_Q back comparison (id_ob H) projected _ _
    Σ Γ checked Wt Ht Qt Jt Ht projection into_t backward_type comparison_type IH projection middle_type
    (unit_r_typed _ _ _ _ _ Wt Ht projection)).
Qed.
End Triangle.
