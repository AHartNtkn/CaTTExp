(* The single-end lift comparisons expressed by transport at both endpoints. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FamilyPullbackLifts LiftBaseEquation
  Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition source_parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); arrv variance side (v 0) (v 1) (v 3) (v 4)].

Definition lift_source_normalization_type variance side W X a b c k z :=
  eqT (arrv variance side W X a c) (FamilyPullbackLifts.change_arrow_source variance side W X a b c k z)
    (PullbackLiftTotalArrow.move_lift_leg variance side W X b c a c k (reflT (mapT W X) c) z).

Definition lift_source_normalization variance side W X a b c k z :=
  gencoh (source_parameters variance side)
    (lift_source_normalization_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W; X; a; b; c; k; z].

Definition lift_target_normalization_type variance side W X a b c k z :=
  eqT (arrv variance side W X a b) (lift_base_arrow variance side W X a b c k z)
    (PullbackLiftTotalArrow.move_lift_leg variance side W X a c a b (reflT (mapT W X) a) k z).

Definition lift_target_normalization variance side W X a b c k z :=
  gencoh (LiftBaseEquation.base_arrow_parameters variance side)
    (lift_target_normalization_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W; X; a; b; c; k; z].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem lift_source_normalization_typed Σ Γ variance side W X a b c k z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ k (eqm W X a b)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X b c)) ->
  derivable Σ (j_tm Γ (lift_source_normalization variance side W X a b c k z)
    (lift_source_normalization_type variance side W X a b c k z)).
Proof.
  intros W_type X_type a_type b_type c_type k_type z_type.
  set (D := tel_ctx (source_parameters variance side)).
  set (C := lift_source_normalization_type variance side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [z; k; c; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 32 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (lift_source_normalization_type variance side W X a b c k z) with (C[^ args])
    by (now destruct variance, side).
  replace (lift_source_normalization variance side W X a b c k z) with (coh D C args)
    by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 21). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Theorem lift_target_normalization_typed Σ Γ variance side W X a b c k z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ k (eqm W X b c)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a c)) ->
  derivable Σ (j_tm Γ (lift_target_normalization variance side W X a b c k z)
    (lift_target_normalization_type variance side W X a b c k z)).
Proof.
  intros W_type X_type a_type b_type c_type k_type z_type.
  set (D := tel_ctx (LiftBaseEquation.base_arrow_parameters variance side)).
  set (C := lift_target_normalization_type variance side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [z; k; c; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 32 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (lift_target_normalization_type variance side W X a b c k z) with (C[^ args])
    by (now destruct variance, side).
  replace (lift_target_normalization variance side W X a b c k z) with (coh D C args)
    by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 21). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
