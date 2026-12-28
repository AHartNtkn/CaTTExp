(* Thm 2 for the types, terms and substitutions of the kernel. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import FiniteSubstitution SubstitutionJudgment TypingScope.

Section TypedLaws.
Context (Σ : list opaque) (defined : definitions_ok Σ).

Theorem typed_substitution_identity Γ :
  derivable Σ (j_ctx Γ) -> derivable Σ (j_sub Γ (ids (length Γ)) Γ).
Proof.
  intros formed. apply substitution_identity; [exact formed|].
  exact (checked_context_scope Σ defined Γ formed).
Qed.

Corollary typed_ty_identity Γ A :
  derivable Σ (j_ty Γ A) -> A[^ ids (length Γ)] = A.
Proof.
  intros typed. apply finite_ty_identity.
  exact (Logic.proj2 (checked_type_scope Σ defined Γ A typed)).
Qed.

Corollary typed_tm_identity Γ t A :
  derivable Σ (j_tm Γ t A) -> t[! ids (length Γ)] = t.
Proof.
  intros typed. apply finite_tm_identity.
  exact (Logic.proj1 (Logic.proj2 (checked_term_scope Σ defined Γ t A typed))).
Qed.

Corollary typed_args_identity Γ ρ Δ :
  derivable Σ (j_sub Γ ρ Δ) -> compose_args ρ (ids (length Γ)) = ρ.
Proof.
  intros typed. apply finite_args_identity.
  destruct (checked_substitution_scope Σ defined Γ ρ Δ typed) as (_ & _ & scoped & _).
  exact scoped.
Qed.

Corollary typed_ty_comp Δ Γ Θ A σ τ :
  derivable Σ (j_ty Δ A) ->
  derivable Σ (j_sub Γ σ Δ) -> derivable Σ (j_sub Θ τ Γ) ->
  A[^ σ][^ τ] = A[^ compose_args σ τ].
Proof.
  intros typed checked _.
  destruct (checked_substitution_scope Σ defined Γ σ Δ checked) as (_ & _ & _ & arity).
  apply finite_ty_comp. rewrite arity.
  exact (Logic.proj2 (checked_type_scope Σ defined Δ A typed)).
Qed.

Corollary typed_tm_comp Δ Γ Θ t A σ τ :
  derivable Σ (j_tm Δ t A) ->
  derivable Σ (j_sub Γ σ Δ) -> derivable Σ (j_sub Θ τ Γ) ->
  t[! σ][! τ] = t[! compose_args σ τ].
Proof.
  intros typed checked _.
  destruct (checked_substitution_scope Σ defined Γ σ Δ checked) as (_ & _ & _ & arity).
  apply finite_tm_comp. rewrite arity.
  exact (Logic.proj1 (Logic.proj2 (checked_term_scope Σ defined Δ t A typed))).
Qed.

Corollary typed_args_comp Δ Γ Θ Ω ρ σ τ :
  derivable Σ (j_sub Γ ρ Δ) -> derivable Σ (j_sub Θ σ Γ) -> derivable Σ (j_sub Ω τ Θ) ->
  compose_args (compose_args ρ σ) τ = compose_args ρ (compose_args σ τ).
Proof.
  intros checked_ρ checked_σ _.
  destruct (checked_substitution_scope Σ defined Θ σ Γ checked_σ) as (_ & _ & _ & arity).
  destruct (checked_substitution_scope Σ defined Γ ρ Δ checked_ρ) as (_ & _ & scoped & _).
  apply finite_args_comp. now rewrite arity.
Qed.

End TypedLaws.
