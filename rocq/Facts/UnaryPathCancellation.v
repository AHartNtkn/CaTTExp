(* Compare path prefixes after cancelling a common last path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  PullbackConeComparison UnaryArrowTransport UnaryLiftPathAlgebra UnaryPathAlgebra.

Section Cancel.
Context (W X a b c p q r same : tm).
Local Definition chain := cylinder_endpoint_chain W X.
Local Definition reverse := reverse_map_equality W X.
Local Definition append_p := chain a b c p r.
Local Definition append_q := chain a b c q r.
Local Definition rev := reverse b c r.
Local Definition return_p := chain a c b append_p rev.
Local Definition return_q := chain a c b append_q rev.
Local Definition p_cancel := unary_path_cancel_tail W X a b c p r.
Local Definition q_cancel := unary_path_cancel_tail W X a b c q r.
Local Definition start := unary_path_comparison_reverse W X a b return_p p p_cancel.
Local Definition middle := unary_path_head_congruence W X a c b append_p append_q rev same.
Definition unary_path_compare_prefix :=
  PullbackConeComparison.square_chain W X a b p return_q q
    (PullbackConeComparison.square_chain W X a b p return_p return_q start middle) q_cancel.

Theorem unary_path_compare_prefix_typed Σ Γ :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ p (eqm W X a b)) -> derivable Σ (j_tm Γ q (eqm W X a b)) ->
  derivable Σ (j_tm Γ r (eqm W X b c)) ->
  derivable Σ (j_tm Γ same (eqq W X a c append_p append_q)) ->
  derivable Σ (j_tm Γ unary_path_compare_prefix (eqq W X a b p q)).
Proof.
  intros Wt Xt atype btype ctype pt qt rt samet.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype btype ctype pt rt) as append_pt.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype btype ctype qt rt) as append_qt.
  pose proof (reverse_map_equality_typed Σ Γ W X b c r Wt Xt btype ctype rt) as revt.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype ctype btype append_pt revt) as return_pt.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype ctype btype append_qt revt) as return_qt.
  pose proof (unary_path_cancel_tail_typed Σ Γ W X a b c p r Wt Xt atype btype ctype pt rt) as p_cancelt.
  pose proof (unary_path_cancel_tail_typed Σ Γ W X a b c q r Wt Xt atype btype ctype qt rt) as q_cancelt.
  pose proof (unary_path_comparison_reverse_typed Σ Γ W X a b _ _ _ Wt Xt atype btype return_pt pt p_cancelt) as startt.
  pose proof (unary_path_head_congruence_typed Σ Γ W X a c b _ _ _ _ Wt Xt atype ctype btype append_pt append_qt revt samet) as middlet.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W X a b _ _ _ _ _
    Wt Xt atype btype pt return_pt return_qt startt middlet) as head.
  exact (PullbackConeComparison.square_chain_typed Σ Γ W X a b _ _ _ _ _
    Wt Xt atype btype pt return_qt qt head q_cancelt).
Qed.
End Cancel.
