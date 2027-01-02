(* Read the actual return comparison in the right cone of directed base arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CylinderEvaluationPostcomposition InverseBaseReturnPasting Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation
  UnaryWhiskPathCongruence.
From CaTTExp.Derived Require Import PullbackChiInverseBaseTriangle PullbackChiInverseLeftProjection PullbackChiInverseTotalTriangle PullbackChiProjectedReturnPasting.
Import ListNotations.

Local Opaque thenm postc pre glue.
Section Base.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition A := PullbackChiProjectedReturnPasting.A v s S X t G.
Local Definition H := PullbackChiInverseBaseTriangle.H v s S X t G.
Local Definition C := PullbackChiInverseBaseTriangle.B v s S X t G.
Local Definition forget := PullbackChiInverseBaseTriangle.forget v s S X t G.
Local Definition left_map := PullbackChiProjectedReturnPasting.left_map v s S X t G.
Local Definition right_map := PullbackChiProjectedReturnPasting.right_map v s S X t G.
Local Definition posted := PullbackChiProjectedReturnPasting.posted v s S X t G.
Local Definition route := pullback_chi_projected_return_route v s S X t G.
Definition pullback_chi_projected_return_base :=
  unary_post_path_congruence A H C left_map right_map forget posted route
    (pullback_chi_projected_return_pasting v s S X t G).

Theorem pullback_chi_projected_return_base_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_projected_return_base
    (eqq A C (thenm A H C left_map forget) (thenm A H C right_map forget)
      (term (postc (Cel (Hm A H left_map right_map) posted) C forget))
      (term (postc (Cel (Hm A H left_map right_map) route) C forget)))).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiInverseBaseTriangle.base_triangle_data_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ht & Ct & _ & _ & _ & forget_t & _).
  pose proof (pullback_chi_projected_return_pasting_typed v s S X t G Σ Γ registry St Xt tt family) as comparison.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as comparison_type.
  apply typed_cell_endpoints in comparison_type as [posted_t route_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry posted_t)) as posted_type.
  apply typed_cell_endpoints in posted_type as [left_t right_t].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] H)
    (Logic.proj2 (term_presupposition _ _ _ _ registry left_t))) as (_ & _ & As).
  pose proof (Forall_inv As) as At.
  exact (unary_post_path_congruence_typed Σ Γ A H C left_map right_map forget posted route _
    At Ht Ct left_t right_t forget_t posted_t route_t comparison).
Qed.
End Base.

Module FromAgreement.
Module Base := PullbackChiInverseBaseTriangle.
Section Return.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Base.W v s S X t G.
Local Definition A := PullbackChiProjectedReturnPasting.A v s S X t G.
Local Definition J := Base.J v s S X t G.
Local Definition H := Base.H v s S X t G.
Local Definition B := Base.B v s S X t G.
Local Definition a := PullbackChiProjectedReturnPasting.gp v s S X t G.
Local Definition b := Base.inv v s S X t G.
Local Definition f := Base.chi_E v s S X t G.
Local Definition projected := Base.projected v s S X t G.
Local Definition forget := Base.forget v s S X t G.
Local Definition at_left := Base.left_cone v s S X t G.
Local Definition at_right := Base.right_cone v s S X t G.
Local Definition square := pullback_chi_inverse_left_square v s S X t G.
Local Definition triangle := pullback_chi_inverse_total_triangle v s S X t G.
Local Definition lb := Base.left_beta v s S X t G.
Local Definition rb := Base.right_beta v s S X t G.
Local Definition left := thenm W J B a at_left.
Local Definition via_projected :=
  inverse_base_return_from_projected W J H B a b f projected forget at_left at_right square triangle lb rb.
Local Definition via_agreement :=
  cylinder_endpoint_chain W B left (thenm W J B b at_left) at_right
    (term (postc (Cel (Hm W J a b) square) B at_left))
    (pullback_chi_inverse_base_triangle v s S X t G).
Definition pullback_chi_inverse_base_return_pasting :=
  inverse_base_return_pasting W J H B a b f projected forget at_left at_right square triangle lb rb.

Theorem pullback_chi_inverse_base_return_pasting_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_base_return_pasting (eqq W B left at_right via_projected via_agreement)).
Proof.
  intros registry St Xt tt family.
  destruct (Base.base_triangle_data_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & _ & _ & _ & Wt & Jt & Ht & Bt & inv_t & chi_t & projected_t & forget_t & left_t & right_t & tr & lbt & rbt).
  pose proof (pullback_chi_inverse_left_square_typed v s S X t G Σ Γ registry St Xt tt family) as square_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry square_t)) as square_type.
  apply typed_cell_endpoints in square_type as [atype _].
  exact (inverse_base_return_pasting_typed Σ Γ W J H B a b f projected forget at_left at_right square triangle lb rb
    Wt Jt Ht Bt atype inv_t chi_t projected_t forget_t left_t right_t square_t tr lbt rbt).
Qed.
End Return.
End FromAgreement.
