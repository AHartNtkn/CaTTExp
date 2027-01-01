(* The pullback comparison at a map to its total object. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ProductProjectionTyping SelfPullCellCoherences
  SelfPullPasteFormation SelfPullSupportingCoherences.
Definition pullback_square_at W B E S X k e q p t square :=
  let ep := thenm B E X e p in let qt := thenm B S X q t in
  let image_E := thenm W E X (thenm W B E k e) p in
  let image_S := thenm W S X (thenm W B S k q) t in
  three (mH W X) image_E (thenm W B X k ep) (thenm W B X k qt) image_S
    (assoc3 W B E X k e p) (wh W B X k ep qt square) (assoc3 W B S X k q t).

Lemma pullback_square_at_typed Σ Γ W B E S X k e q p t square :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ k (mapT W B)) ->
  derivable Σ (j_tm Γ e (mapT B E)) -> derivable Σ (j_tm Γ q (mapT B S)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ square (eqm B X (thenm B E X e p) (thenm B S X q t))) ->
  derivable Σ (j_tm Γ (pullback_square_at W B E S X k e q p t square)
    (eqm W X (thenm W E X (thenm W B E k e) p) (thenm W S X (thenm W B S k q) t))).
Proof.
  intros registry W_type B_type E_type S_type X_type k_type e_type q_type p_type t_type square_type.
  pose proof (thenm_typed Σ Γ W B E k e W_type B_type E_type k_type e_type) as leg_E_type.
  pose proof (thenm_typed Σ Γ W B S k q W_type B_type S_type k_type q_type) as leg_S_type.
  pose proof (thenm_typed Σ Γ B E X e p B_type E_type X_type e_type p_type) as e_X_type.
  pose proof (thenm_typed Σ Γ B S X q t B_type S_type X_type q_type t_type) as q_X_type.
  unfold pullback_square_at. cbv zeta.
  apply three_typed; try assumption.
  - exact (thenm_typed Σ Γ W E X (thenm W B E k e) p W_type E_type X_type leg_E_type p_type).
  - exact (thenm_typed Σ Γ W B X k (thenm B E X e p) W_type B_type X_type k_type e_X_type).
  - exact (thenm_typed Σ Γ W B X k (thenm B S X q t) W_type B_type X_type k_type q_X_type).
  - exact (thenm_typed Σ Γ W S X (thenm W B S k q) t W_type S_type X_type leg_S_type t_type).
  - now apply assoc3_typed.
  - now apply wh_typed.
  - now apply assoc3_typed.
Qed.
