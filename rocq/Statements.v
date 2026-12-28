(* Statements in notes/conjectures/outbox/complete-rocq-formalization.md. *)
From CaTTExp.Kernel Require Import Rules Scope.

(* Thm 2. Substitution by complete argument lists. The length of σ counts the
   variables it replaces and n counts the variables available after applying τ. *)
Definition Thm2 : Prop :=
  (forall n A, scoped_ty n A -> A[^ ids n] = A) /\
  (forall n u, scoped_tm n u -> u[! ids n] = u) /\
  (forall n ρ, scoped_args n ρ -> compose_args ρ (ids n) = ρ) /\
  (forall n A σ τ, scoped_ty (length σ) A -> scoped_args (length τ) σ -> scoped_args n τ ->
    A[^ σ][^ τ] = A[^ compose_args σ τ]) /\
  (forall n u σ τ, scoped_tm (length σ) u -> scoped_args (length τ) σ -> scoped_args n τ ->
    u[! σ][! τ] = u[! compose_args σ τ]) /\
  (forall n ρ σ τ, scoped_args (length σ) ρ -> scoped_args (length τ) σ -> scoped_args n τ ->
    compose_args (compose_args ρ σ) τ = compose_args ρ (compose_args σ τ)).

(* Thm 5. Uniqueness of types, for any table of opaque definitions. *)
Definition Thm5 : Prop :=
  forall Σ Γ t A B,
    derivable Σ (j_tm Γ t A) ->
    derivable Σ (j_tm Γ t B) ->
    A = B.
