(* Coherent inverse paths for the comparison of the restricted χ cones. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition ProductProjectionTyping ResultTypeFormation UnaryAdjointTriangle.
From CaTTExp.Derived Require Import FamilyChiRestrictionCones FamilyChiLeftRestriction PullbackChiInverseTotal PullbackChiInverseTotalTriangle.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  InverseReadback SelfPullProjectionCoherences SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport.
From CaTTExp.Derived Require Import FamilyChiReverseFromUnrestrictionSection.
Import FamilyChiRestriction FamilyChiRestrictionCone FamilyChiRestrictionReverse ListNotations.

Local Opaque thenm postc.
Section Triangle.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition J := PullbackChiInverseTotal.J v s S X t G.
Local Definition H := PullbackChiInverseTotal.H v s S X t G.
Local Definition Q := PullbackChiInverseTotal.Q v s S X t G.
Local Definition q1 := PullbackChiInverseTotal.q1 v s S X t G.
Local Definition into_Q := PullbackChiInverseTotal.into_Q v s S X t G.
Local Definition back := family_chi_restriction_reverse v s S X t G.
Local Definition forward := family_chi_restriction_cone v s S X t G.
Local Definition comparison := family_restricted_chi v s S X t G.
Local Definition f_beta := family_chi_restriction_projection v s S X t G.
Local Definition f_beta_inverse := PullbackChiInverseTotalTriangle.f_beta_inverse v s S X t G.
Local Definition first := PullbackChiInverseTotalTriangle.first v s S X t G.
Local Definition first_path := PullbackChiInverseTotalTriangle.first_path v s S X t G.
Local Definition middle := PullbackChiInverseTotalTriangle.middle v s S X t G.

Local Lemma middle_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ middle
    (eqm H H (thenm H Q H into_Q (thenm Q J H back comparison)) (id_ob H))).
Proof.
  intros checked St Xt tt family.
  destruct (PullbackChiInverseTotal.restricted_inverse_frame_typed v s S X t G Σ Γ checked St Xt tt family)
    as (Ht & Qt & Jt & q1_type & into_t & backward_type & outer_sect & _).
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
  exact (inverse_readback_typed Q H H q1 into_Q (id_ob H) (thenm Q J H back comparison) _ _
    Σ Γ checked Qt Ht Ht q1_type into_t IH back_comp_type outer_sect path_type).
Qed.

Definition restricted_chi_right_inverse_triangle :=
  cylinder_endpoint_chain H H (thenm H J H (restricted_chi_inverse v s S X t G) comparison)
    (thenm H Q H into_Q (thenm Q J H back comparison)) (id_ob H)
    (assoc3 H Q J H into_Q back comparison) middle.

Theorem restricted_chi_right_inverse_triangle_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ restricted_chi_right_inverse_triangle
    (eqm H H (thenm H J H (restricted_chi_inverse v s S X t G) comparison) (id_ob H))).
Proof.
  intros checked St Xt tt family.
  destruct (PullbackChiInverseTotal.restricted_inverse_frame_typed v s S X t G Σ Γ checked St Xt tt family)
    as (Ht & Qt & Jt & q1_type & into_t & backward_type & outer_sect & _).
  destruct (family_chi_restriction_cone_typed v s S X t G Σ Γ checked Xt St tt family)
    as (forward_type & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_type)) as beta_formed.
  apply typed_cell_endpoints in beta_formed as [composite_t comparison_type].
  pose proof (object_identity_typed _ _ _ Ht) as IH.
  pose proof (thenm_typed _ _ _ _ _ _ _ Qt Jt Ht backward_type comparison_type) as back_comp_type.
  pose proof (middle_typed Σ Γ checked St Xt tt family) as middle_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Qt Jt into_t backward_type) as inverse_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Jt Ht inverse_t comparison_type) as lhs_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ht Qt Ht into_t back_comp_type) as rhs_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Ht Qt Jt Ht into_t backward_type comparison_type) as step_t.
  exact (cylinder_endpoint_chain_typed _ _ H H _ _ _ _ _ Ht Ht lhs_t rhs_t IH step_t middle_type).
Qed.
Local Definition f := family_restricted_chi v s S X t G.
Local Definition g := restricted_chi_inverse v s S X t G.
Local Definition l := restricted_chi_first_inverse_triangle v s S X t G.
Local Definition r := restricted_chi_right_inverse_triangle.
Local Definition gf := thenm J H J f g.
Local Definition I := id_ob J.

Definition pullback_chi_restricted_left_return := unary_adjoint_left_triangle J H f g l r.
Definition pullback_chi_restricted_left_return_agreement := unary_adjoint_left_triangle_agreement J H f g l r.

Theorem pullback_chi_restricted_left_return_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_restricted_left_return (eqm J J gf I)) /\
  derivable Σ (j_tm Γ pullback_chi_restricted_left_return_agreement
    (eqq J H (thenm J J H gf f) (thenm J J H I f)
      (term (postc (Cel (Hm J J gf I) pullback_chi_restricted_left_return) H f))
      (unary_right_triangle_at_forward J H f g r))).
Proof.
  intros reg St Xt tt family.
  destruct (PullbackChiInverseTotal.restricted_inverse_frame_typed v s S X t G Σ Γ reg St Xt tt family) as (Ht & _ & Jt & _).
  destruct (family_chi_restriction_cone_typed v s S X t G Σ Γ reg Xt St tt family) as (_ & beta_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ reg beta_type)) as beta_formed.
  apply typed_cell_endpoints in beta_formed as [_ ft].
  pose proof (restricted_chi_inverse_typed v s S X t G Σ Γ reg St Xt tt family) as gt.
  pose proof (restricted_chi_first_inverse_triangle_typed v s S X t G Σ Γ reg St Xt tt family) as lt.
  pose proof (restricted_chi_right_inverse_triangle_typed Σ Γ reg St Xt tt family) as rt.
  exact (unary_adjoint_left_triangle_typed J H f g l r Σ Γ reg Jt Ht ft gt lt rt).
Qed.
End Triangle.
