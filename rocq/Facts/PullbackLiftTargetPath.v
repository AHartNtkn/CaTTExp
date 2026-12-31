(* Expanding the target comparison supplied to the pullback lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FamilyPullbackLifts
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Definition pullback_lift_target_pasted_path W T E X h a p b d o k :=
  let B := thenm W E X (thenm W T E h a) p in
  let B' := thenm W T X h (thenm T E X a p) in
  let F := thenm W T X h b in
  glue (mH W X) [B; B'; F; d]
    [(0, 1, assoc3 W T E X h a p); (1, 2, wh W T X h (thenm T E X a p) b o); (2, 3, k)] 0 3.

Definition pullback_lift_target_pasted_path_type W T E X h a p b d o k :=
  eqq W X (thenm W E X (thenm W T E h a) p) d
    (FamilyPullbackLifts.lift_comparison W T E X h a p b d o k)
    (pullback_lift_target_pasted_path W T E X h a p b d o k).

Definition pullback_lift_target_pasted_path_comparison W T E X h a p b d o k :=
  gencoh FamilyPullbackLifts.lift_comparison_parameters
    (pullback_lift_target_pasted_path_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W; T; E; X; h; a; p; b; d; o; k].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem pullback_lift_target_pasted_path_comparison_typed Σ Γ W T E X h a p b d o k :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ b (mapT T X)) ->
  derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ o (eqm T X (thenm T E X a p) b)) ->
  derivable Σ (j_tm Γ k (eqm W X (thenm W T X h b) d)) ->
  derivable Σ (j_tm Γ (pullback_lift_target_pasted_path_comparison W T E X h a p b d o k)
    (pullback_lift_target_pasted_path_type W T E X h a p b d o k)).
Proof.
  intros W_type T_type E_type X_type h_type a_type p_type b_type d_type o_type k_type.
  set (D := tel_ctx FamilyPullbackLifts.lift_comparison_parameters).
  set (C := pullback_lift_target_pasted_path_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [k; o; d; b; p; a; h; X; E; T; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 38 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 26). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.
