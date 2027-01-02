(* Paste naturality squares between paths of unary maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  PullbackConeComparison SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport UnaryPathAlgebra.

Local Definition chain := cylinder_endpoint_chain.
Local Definition compare := PullbackConeComparison.square_chain.

Section Paste.
Context (W X a b c d e f mu nu alpha beta gamma delta h p q : tm).
Local Definition left0 := chain W X a b f mu (chain W X b d f nu delta).
Local Definition left1 := chain W X a d f (chain W X a b d mu nu) delta.
Local Definition middle0 := chain W X a d f (chain W X a c d alpha beta) delta.
Local Definition middle1 := chain W X a c f alpha (chain W X c d f beta delta).
Local Definition right0 := chain W X a c f alpha (chain W X c e f gamma h).
Local Definition right1 := chain W X a e f (chain W X a c e alpha gamma) h.
Local Definition p0 := unary_path_associativity_reverse W X a b d f mu nu delta.
Local Definition p1 := unary_path_head_congruence W X a d f
  (chain W X a b d mu nu) (chain W X a c d alpha beta) delta p.
Local Definition p2 := unary_path_associativity W X a c d f alpha beta delta.
Local Definition p3 := unary_path_tail_congruence W X a c f alpha
  (chain W X c d f beta delta) (chain W X c e f gamma h) q.
Local Definition p4 := unary_path_associativity_reverse W X a c e f alpha gamma h.
Definition unary_path_square_paste :=
  compare W X a f left0 middle0 right1
    (compare W X a f left0 left1 middle0 p0 p1)
    (compare W X a f middle0 middle1 right1 p2 (compare W X a f middle1 right0 right1 p3 p4)).

Theorem unary_path_square_paste_typed Σ Γ :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ e (mapT W X)) -> derivable Σ (j_tm Γ f (mapT W X)) ->
  derivable Σ (j_tm Γ mu (eqm W X a b)) -> derivable Σ (j_tm Γ nu (eqm W X b d)) ->
  derivable Σ (j_tm Γ alpha (eqm W X a c)) -> derivable Σ (j_tm Γ beta (eqm W X c d)) ->
  derivable Σ (j_tm Γ gamma (eqm W X c e)) -> derivable Σ (j_tm Γ delta (eqm W X d f)) ->
  derivable Σ (j_tm Γ h (eqm W X e f)) ->
  derivable Σ (j_tm Γ p (eqq W X a d (chain W X a b d mu nu) (chain W X a c d alpha beta))) ->
  derivable Σ (j_tm Γ q (eqq W X c f (chain W X c d f beta delta) (chain W X c e f gamma h))) ->
  derivable Σ (j_tm Γ unary_path_square_paste (eqq W X a f left0 right1)).
Proof.
  intros Wt Xt atype btype ctype dt et ft mut nut alphat betat gammat deltat ht pt qt.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt btype dt ft nut deltat) as bd.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt ctype dt ft betat deltat) as cd.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt ctype et ft gammat ht) as ce.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype btype dt mut nut) as ab.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype ctype dt alphat betat) as ac.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype ctype et alphat gammat) as ac'.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype btype ft mut bd) as left0t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype dt ft ab deltat) as left1t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype dt ft ac deltat) as middle0t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype ctype ft alphat cd) as middle1t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype ctype ft alphat ce) as right0t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ W X _ _ _ _ _ Wt Xt atype et ft ac' ht) as right1t.
  pose proof (unary_path_associativity_reverse_typed Σ Γ W X a b d f mu nu delta
    Wt Xt atype btype dt ft mut nut deltat) as p0t.
  pose proof (unary_path_head_congruence_typed Σ Γ W X a d f _ _ delta p
    Wt Xt atype dt ft ab ac deltat pt) as p1t.
  pose proof (unary_path_associativity_typed Σ Γ W X a c d f alpha beta delta
    Wt Xt atype ctype dt ft alphat betat deltat) as p2t.
  pose proof (unary_path_tail_congruence_typed Σ Γ W X a c f alpha _ _ q
    Wt Xt atype ctype ft alphat cd ce qt) as p3t.
  pose proof (unary_path_associativity_reverse_typed Σ Γ W X a c e f alpha gamma h
    Wt Xt atype ctype et ft alphat gammat ht) as p4t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W X a f _ _ _
    _ _ Wt Xt atype ft left0t left1t middle0t p0t p1t) as left_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W X a f _ _ _
    _ _ Wt Xt atype ft middle1t right0t right1t p3t p4t) as right_t.
  pose proof (PullbackConeComparison.square_chain_typed Σ Γ W X a f _ _ _
    _ _ Wt Xt atype ft middle0t middle1t right1t p2t right_t) as tail_t.
  exact (PullbackConeComparison.square_chain_typed Σ Γ W X a f _ _ _
    _ _ Wt Xt atype ft left0t middle0t right1t left_t tail_t).
Qed.
End Paste.
