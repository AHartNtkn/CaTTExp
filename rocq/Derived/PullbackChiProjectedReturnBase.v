(* Read the actual return comparison in the right cone of directed base arrows. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation
  UnaryWhiskPathCongruence.
From CaTTExp.Derived Require Import PullbackChiInverseBaseTriangle PullbackChiProjectedReturnPasting.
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
