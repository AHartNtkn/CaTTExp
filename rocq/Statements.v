(* Statements in notes/conjectures/outbox/complete-rocq-formalization.md. *)
From CaTTExp.Kernel Require Import Judgments Renaming Scope.

(* Thm 1 for the current judgments. Ambient renamings leave the target of a
   complete substitution fixed. Pasting and context contraction are intrinsic
   to the declaration domain and use a typed permutation of the entire domain.
   In a contraction, the bijection of survivors may change when the order of
   two variable endpoints changes. *)
Definition Thm1 : Prop :=
  (forall Σ, definitions_ok Σ -> forall Γ Δ F ρ,
    typed_renaming Σ Γ Δ ρ ->
    let source := F ++ Γ in
    let target := ren_prefix ρ F ++ Δ in
    let lifted := up_ren (length F) ρ in
    (derivable Σ (j_ctx source) -> derivable Σ (j_ctx target)) /\
    (forall A, derivable Σ (j_ty source A) -> derivable Σ (j_ty target (ren_ty lifted A))) /\
    (forall t A, derivable Σ (j_tm source t A) -> derivable Σ (j_tm target (ren lifted t) (ren_ty lifted A))) /\
    (forall τ T, derivable Σ (j_sub source τ T) -> derivable Σ (j_sub target (ren_args lifted τ) T)) /\
    (forall E T δ, telescope_contracts Σ source E T δ ->
      telescope_contracts Σ target (sub_tel (fun i => var (lifted i)) E) (ren_prefix lifted T) (ren_args lifted δ)) /\
    (forall es, first_signature_over Σ source es ->
      first_signature_over Σ target (entries (sub_sg (fun i => var (lifted i)) (Sg First es)))) /\
    (forall es, last_signature_over Σ source es ->
      last_signature_over Σ target (entries (sub_sg (fun i => var (lifted i)) (Sg Last es)))) /\
    (forall t Xs Z, multimap_over Σ source t Xs Z ->
      multimap_over Σ target (ren lifted t) (ren_args lifted Xs) (ren lifted Z))) /\
  (forall Σ D E ρ,
    typed_renaming Σ D E ρ ->
    Permutation (map ρ (seq 0 (length D))) (seq 0 (length E)) ->
    pasting (tyat D) (seq 0 (length D)) ->
    pasting (tyat E) (seq 0 (length E))) /\
  (forall Σ D E ρ s,
    definitions_ok Σ -> typed_renaming Σ D E ρ ->
    Permutation (map ρ (seq 0 (length D))) (seq 0 (length E)) ->
    ct D s ->
    exists t ψ, ct E t /\
      (Permutation (map ψ (rest s)) (rest t) /\
       (forall x y, In x (rest s) -> In y (rest s) -> ψ x = ψ y -> x = y)) /\
      (forall x, In x (rest s) -> now E t (ψ x) = ren_ty ψ (now D s x)) /\
      (forall i, i < length D -> ren ψ (kappa s i) = kappa t (ρ i))).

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

(* Thm 3. A typed substitution acts on judgments over its target context.
   A contraction carries both an annotation E and the displayed telescope T. *)
Definition Thm3 : Prop :=
  forall Σ, definitions_ok Σ -> forall Γ Δ σ,
    derivable Σ (j_sub Δ σ Γ) ->
    (forall A, derivable Σ (j_ty Γ A) -> derivable Σ (j_ty Δ (A[^ σ]))) /\
    (forall t A, derivable Σ (j_tm Γ t A) -> derivable Σ (j_tm Δ (t[! σ]) (A[^ σ]))) /\
    (forall t Xs Z, multimap_over Σ Γ t Xs Z ->
      multimap_over Σ Δ (t[! σ]) (sub_args (at_ σ) Xs) (Z[! σ])) /\
    (forall τ Θ, derivable Σ (j_sub Γ τ Θ) -> derivable Σ (j_sub Δ (compose_args τ σ) Θ)) /\
    (forall E T δ, telescope_contracts Σ Γ E T δ ->
      telescope_contracts Σ Δ (sub_tel (at_ σ) E) (sub_ctx (at_ σ) T) (sub_args (at_ σ) δ)) /\
    (forall es, first_signature_over Σ Γ es ->
      first_signature_over Σ Δ (entries (sub_sg (at_ σ) (Sg First es)))) /\
    (forall es, last_signature_over Σ Γ es ->
      last_signature_over Σ Δ (entries (sub_sg (at_ σ) (Sg Last es)))).

(* Thm 5. Uniqueness of types, for any table of opaque definitions. *)
Definition Thm5 : Prop :=
  forall Σ Γ t A B,
    derivable Σ (j_tm Γ t A) ->
    derivable Σ (j_tm Γ t B) ->
    A = B.
