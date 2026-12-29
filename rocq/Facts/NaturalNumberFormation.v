(* Formation of the natural-number signature used by the filler operation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution RunSound SignatureProjectionTyping
  SubstitutionJudgment TermFormation.
Import ListNotations.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma N_template_typed : derivable [] (j_tm [] N_ star).
Proof. apply (run_sound [] 18 [] _ empty_context). vm_compute. reflexivity. Qed.

Theorem N_typed Σ Γ : definitions_ok Σ -> derivable Σ (j_ctx Γ) -> derivable Σ (j_tm Γ N_ star).
Proof.
  intros checked formed.
  pose proof (derivable_registry_extension [] Σ _ N_template_typed) as template.
  exact (substitute_complete_term Σ checked [] Γ [] N_ star
    (Logic.proj2 (substitution_empty_iff Σ Γ) formed) template).
Qed.

Theorem nat_signature_formed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_ctx Γ) -> first_signature_over Σ Γ (entries nat_sg).
Proof.
  intros checked formed. apply (generated_signature_over Σ Γ nat_sg 0 star).
  now apply N_typed.
Qed.

Theorem nat_generators_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_ctx Γ) ->
  derivable Σ (j_tm Γ N_ star) /\ derivable Σ (j_tm Γ zero (maps [top] N_)) /\
  derivable Σ (j_tm Γ suc (maps [N_] N_)).
Proof.
  intros checked formed.
  pose proof (generated_structure_typed Σ Γ First _ (nat_signature_formed Σ Γ checked formed)) as typed.
  change (derivable Σ (j_args Γ [suc; zero; N_]
    [maps [var 1] (var 1); maps [top] (var 0); star])) in typed.
  apply arguments_ext_iff in typed as [typed suc_typed].
  apply arguments_ext_iff in typed as [typed zero_typed].
  apply arguments_ext_iff in typed as [_ N_typed].
  exact (conj N_typed (conj zero_typed suc_typed)).
Qed.

Lemma zero_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_ctx Γ) -> derivable Σ (j_tm Γ zero (maps [top] N_)).
Proof. intros checked formed. exact (Logic.proj1 (Logic.proj2 (nat_generators_typed Σ Γ checked formed))). Qed.

Lemma suc_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_ctx Γ) -> derivable Σ (j_tm Γ suc (maps [N_] N_)).
Proof. intros checked formed. exact (Logic.proj2 (Logic.proj2 (nat_generators_typed Σ Γ checked formed))). Qed.
