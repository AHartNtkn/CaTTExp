(* Transporting first the source and then the target gives simultaneous transport. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition PullbackLiftTotalArrow
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3); arrv variance side (v 0) (v 1) (v 2) (v 3)].

Definition single_end_transports_type variance side W X a b A B l r z :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X in
  eqT (arrv variance side W X A B)
    (move A b A B (reflT (mapT W X) A) r (move a b A b l (reflT (mapT W X) b) z))
    (move a b A B l r z).

Definition single_end_transports variance side W X a b A B l r z :=
  gencoh (parameters variance side)
    (single_end_transports_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; X; a; b; A; B; l; r; z].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem single_end_transports_typed Σ Γ variance side W X a b A B l r z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ (single_end_transports variance side W X a b A B l r z)
    (single_end_transports_type variance side W X a b A B l r z)).
Proof.
  intros W_type X_type a_type b_type A_type B_type l_type r_type z_type.
  set (D := tel_ctx (parameters variance side)).
  set (C := single_end_transports_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [z; r; l; B; A; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 34 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (single_end_transports_type variance side W X a b A B l r z) with (C[^ args]) by (now destruct variance, side).
  replace (single_end_transports variance side W X a b A B l r z) with (coh D C args) by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 24). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
