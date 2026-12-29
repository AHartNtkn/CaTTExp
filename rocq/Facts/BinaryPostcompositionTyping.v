(* Typing the postcomposition of a binary multimap by a unary map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution Presupposition RunSound
  SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition postcomposition_context : list ty :=
  [maps [var 2] (var 1); maps [var 3;var 2] (var 1); star;star;star;star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma postcomposition_template Σ :
  derivable Σ (j_tm postcomposition_context
    (term (postc (map_cel [var 5;var 4] (var 3) (var 1)) (var 2) (var 0)))
    (maps [var 5;var 4] (var 2))).
Proof.
  change Σ with ([] ++ Σ).
  apply derivable_registry_extension.
  apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem binary_postcomposition_typed Σ Γ A B C Z p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ p (maps [A;B] C)) ->
  derivable Σ (j_tm Γ q (maps [C] Z)) ->
  derivable Σ (j_tm Γ (term (postc (map_cel [A;B] C p) Z q)) (maps [A;B] Z)).
Proof.
  intros registry A_typed B_typed C_typed Z_typed p_typed q_typed.
  pose proof (postcomposition_template Σ) as template.
  assert (args : derivable Σ (j_sub Γ [q;p;Z;C;B;A] postcomposition_context)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ A star A_typed). }
  exact (substitute_complete_term Σ registry _ _ _ _ _ args template).
Qed.
