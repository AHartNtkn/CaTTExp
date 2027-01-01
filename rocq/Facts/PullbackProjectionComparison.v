(* Comparison of a pullback lift with a map satisfying the projected square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PullbackConeComparison PullbackConeProjectionAgreement.
Import ListNotations.

Definition pullback_comparison_from_commuting_projections E S X p t W a b z k left right h :=
  pullback_cone_from_projections E S X p t W a b z k left right
    (pullback_cone_projection_agreement E S X p t W a b z k left right h).

Theorem pullback_comparison_from_commuting_projections_typed
  Σ Γ E S X p t W a b z k left right h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W S)) ->
  derivable Σ (j_tm Γ z (eqm W X (thenm W E X a p) (thenm W S X b t))) ->
  let P := pull_sg E S X p t in let U := gen P 0 in
  derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ left (eqm W E (thenm W U E k (gen P 1)) a)) ->
  derivable Σ (j_tm Γ right (eqm W S (thenm W U S k (gen P 2)) b)) ->
  derivable Σ (j_tm Γ h (pullback_cone_projection_commutes E S X p t W a b z k left right)) ->
  derivable Σ (j_tm Γ
    (pullback_comparison_from_commuting_projections E S X p t W a b z k left right h)
    (eqm W U (into_pull E S X p t W a b z) k)).
Proof.
  intros checked E_typed S_typed X_typed p_typed t_typed W_typed a_typed b_typed z_typed
    P U k_typed left_typed right_typed h_typed.
  exact (pullback_cone_from_projections_typed E S X p t W a b z k left right
    Σ Γ _ checked E_typed S_typed X_typed p_typed t_typed W_typed a_typed b_typed z_typed
    k_typed left_typed right_typed
    (pullback_cone_projection_agreement_typed E S X p t W a b z k left right h
      Σ Γ checked E_typed S_typed X_typed p_typed t_typed W_typed a_typed b_typed z_typed
      k_typed left_typed right_typed h_typed)).
Qed.
