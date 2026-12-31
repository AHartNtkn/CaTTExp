(* Unary endpoint transport respects equations of its arrow and both paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition PullbackLiftTotalArrow
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance side :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3);
   eqm (v 0) (v 1) (v 4) (v 2); eqm (v 0) (v 1) (v 5) (v 3);
   arrv variance side (v 0) (v 1) (v 2) (v 3); arrv variance side (v 0) (v 1) (v 2) (v 3);
   eqq (v 0) (v 1) (v 4) (v 2) (v 6) (v 8); eqq (v 0) (v 1) (v 5) (v 3) (v 7) (v 9);
   eqT (arrv variance side (v 0) (v 1) (v 2) (v 3)) (v 10) (v 11)].

Definition directed_endpoint_transport_congruence_type variance side W X a b A B l r l' r' z z' :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X a b A B in
  eqT (arrv variance side W X A B) (move l r z) (move l' r' z').

Definition directed_endpoint_transport_congruence variance side W X a b A B l r l' r' z z' kl kr kz :=
  gencoh (parameters variance side)
    (directed_endpoint_transport_congruence_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W; X; a; b; A; B; l; r; l'; r'; z; z'; kl; kr; kz].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem directed_endpoint_transport_congruence_typed Σ Γ variance side W X a b A B l r l' r' z z' kl kr kz :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ r (eqm W X B b)) ->
  derivable Σ (j_tm Γ l' (eqm W X A a)) -> derivable Σ (j_tm Γ r' (eqm W X B b)) ->
  derivable Σ (j_tm Γ z (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ z' (arrv variance side W X a b)) ->
  derivable Σ (j_tm Γ kl (eqq W X A a l l')) -> derivable Σ (j_tm Γ kr (eqq W X B b r r')) ->
  derivable Σ (j_tm Γ kz (eqT (arrv variance side W X a b) z z')) ->
  derivable Σ (j_tm Γ (directed_endpoint_transport_congruence variance side W X a b A B l r l' r' z z' kl kr kz)
    (directed_endpoint_transport_congruence_type variance side W X a b A B l r l' r' z z')).
Proof.
  intros W_type X_type a_type b_type A_type B_type l_type r_type l'_type r'_type z_type z'_type kl_type kr_type kz_type.
  set (D := tel_ctx (parameters variance side)).
  set (C := directed_endpoint_transport_congruence_type variance side (v 14) (v 13) (v 12) (v 11)
    (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)).
  set (args := [kz; kr; kl; z'; z; r'; l'; r; l; B; A; b; a; X; W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 [] _ empty_context). destruct variance, side; vm_compute; reflexivity. }
  replace (directed_endpoint_transport_congruence_type variance side W X a b A B l r l' r' z z')
    with (C[^ args]) by (now destruct variance, side).
  replace (directed_endpoint_transport_congruence variance side W X a b A B l r l' r' z z' kl kr kz)
    with (coh D C args) by (now destruct variance, side).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 26). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
