(* The coherence and operation rows have an unchanged, closed arity. *)
From CaTTExp.Kernel Require Import Scope.
From CaTTExp.Facts Require Import RenamingSyntax FiniteSubstitution SubstitutionJudgment
  RuleResultScope SymbolScope TypingScope.

Local Lemma ren_ty_args_closed ρ s A : scoped_ty (length s) A ->
  ren_ty ρ (A[^ s]) = A[^ ren_args ρ s].
Proof.
  intros scope. rewrite ren_ty_args.
  assert (fixed : ren_ty (up_ren (length s) ρ) A = A).
  { rewrite ren_ty_as_sub. transitivity (sub_ty var A).
    - apply (sub_ty_agree _ _ _ _ scope). intros i bound. now rewrite up_ren_below.
    - apply sub_ty_identity. intros i. reflexivity. }
  now rewrite fixed.
Qed.

Local Lemma renamed_substitution_length Σ Δ ρ s Θ :
  derivable Σ (j_sub Δ (ren_args ρ s) Θ) -> length s = length Θ.
Proof.
  intros sub. rewrite <- (ren_args_length ρ s). now apply substitution_length in sub.
Qed.

Lemma rename_coherence_row Σ Δ ρ Θ A s : definitions_ok Σ ->
  derivable Σ (j_ty Θ A) -> derivable Σ (j_side (s_coherent Θ A)) ->
  derivable Σ (j_sub Δ (ren_args ρ s) Θ) ->
  derivable Σ (j_tm Δ (ren ρ (coh Θ A s)) (ren_ty ρ (A[^ s]))).
Proof.
  intros defined formed side args.
  pose proof (renamed_substitution_length _ _ _ _ _ args) as size.
  rewrite ren_ty_args_closed by
    (rewrite size; exact (Logic.proj2 (checked_type_scope Σ defined Θ A formed))).
  change (derivable Σ (j_tm Δ (coh Θ A (ren_args ρ s)) (A[^ ren_args ρ s]))).
  eapply derive; [apply r_tm; reflexivity | now repeat constructor].
Qed.

Local Lemma symbol_scope Σ h Θ A : definitions_ok Σ -> symbol Σ h = Some (Θ, A) ->
  scoped_ty (length Θ) A.
Proof.
  intros defined row. unfold symbol in row.
  destruct (h <? symbol_count) eqn:primitive.
  - apply Nat.ltb_lt in primitive. injection row as stored.
    pose proof (kernel_symbols_scoped h primitive) as scope. now rewrite stored in scope.
  - destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:found; [|discriminate].
    injection row as <- <-.
    pose proof (definitions_ok_scoped_registry scoped_registry_term_results Σ defined) as scope.
    unfold scoped_opaque_registry in scope. rewrite Forall_forall in scope.
    apply scope. now apply nth_error_In in found.
Qed.

Lemma rename_operation_row Σ Δ ρ h Θ A s : definitions_ok Σ ->
  symbol Σ h = Some (Θ, A) -> derivable Σ (j_sub Δ (ren_args ρ s) Θ) ->
  derivable Σ (j_tm Δ (ren ρ (op h s)) (ren_ty ρ (A[^ s]))).
Proof.
  intros defined row args.
  pose proof (renamed_substitution_length _ _ _ _ _ args) as size.
  rewrite ren_ty_args_closed by (rewrite size; exact (symbol_scope _ _ _ _ defined row)).
  change (derivable Σ (j_tm Δ (op h (ren_args ρ s)) (A[^ ren_args ρ s]))).
  eapply derive; [apply r_tm; cbn [rule_tm]; now rewrite row | now repeat constructor].
Qed.
