(* Relate checks in survivor names to geometric semantics in compact coordinates. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Checker Require Import CoherenceChoices.
From CaTTExp.Facts Require Import CoherenceDecision ContractedSCEquivariance
  SemanticCoherenceDecision.

Section ContractedDecision.
Context (Σ : list opaque) (D : list ty) (st : state) (A : ty).
Context (checked : definitions_ok Σ) (contracted : ct D st).

Local Abbreviation raw_type := (sub_ty (kappa st) A).
Local Abbreviation accepts := (raw_sc_b (now D st) (rest st) raw_type = true).

Theorem contracted_checker_compact_semantics Γ T (ambient : planar (tyat Γ) T) B :
  Permutation (tree_vars T) (seq 0 (length Γ)) ->
  derivable Σ (j_ty Γ B) -> operation_free_ty B ->
  (SC (now D st) (rest st) raw_type <-> SC (tyat Γ) (seq 0 (length Γ)) B) ->
  (accepts <-> semantic_SC Γ T ambient B).
Proof.
  intros names typed free correspondence.
  rewrite (contracted_raw_sc_b_spec D st A contracted), correspondence.
  exact (kernel_SC_iff_semantic_SC Γ T ambient Σ checked names B typed free).
Qed.

Theorem contracted_checker_semantic_presentation :
  derivable Σ (j_ty D A) -> Forall operation_free_ty D -> operation_free_ty A ->
  exists Γ T (ambient : planar (tyat Γ) T) B ρ,
    Permutation (tree_vars T) (seq 0 (length Γ)) /\
    derivable Σ (j_ty Γ B) /\ operation_free_ty B /\
    raw_type = ren_ty ρ B /\
    (accepts <-> semantic_SC Γ T ambient B).
Proof.
  intros typed free_D free_A.
  destruct (formed_contracted_SC_compact Σ D st A checked contracted typed free_D free_A)
    as (Γ & B & ρ & (T & ambient & names) & typed_B & free_B & image & correspondence).
  exists Γ, T, ambient, B, ρ. repeat split; try assumption.
  all: apply (contracted_checker_compact_semantics Γ T ambient B names typed_B free_B correspondence); assumption.
Qed.

Theorem contracted_checker_renamed_semantics Γ T (ambient : planar (tyat Γ) T) B ρ undo :
  Permutation (tree_vars T) (seq 0 (length Γ)) ->
  derivable Σ (j_ty Γ B) -> operation_free_ty B ->
  raw_type = ren_ty ρ B ->
  (forall i, undo (ρ i) = i) ->
  (forall i, ρ (undo i) = i) ->
  (forall i, In i (seq 0 (length Γ)) -> now D st (ρ i) = ren_ty ρ (tyat Γ i)) ->
  Permutation (map ρ (seq 0 (length Γ))) (rest st) ->
  (accepts <-> semantic_SC Γ T ambient B).
Proof.
  intros names typed free image inverse restore lookup domain.
  apply contracted_checker_compact_semantics; try assumption.
  rewrite image. symmetry.
  apply (SC_rename_equiv _ _ _ _ ρ undo); try assumption.
  exact (ContractedSCEquivariance.typed_free_cell_complete Σ Γ B typed free).
Qed.

Theorem contracted_semantic_presentation_independent
    Γ T (ambient : planar (tyat Γ) T) B
    Δ U (ambient' : planar (tyat Δ) U) C :
  Permutation (tree_vars T) (seq 0 (length Γ)) ->
  derivable Σ (j_ty Γ B) -> operation_free_ty B ->
  (SC (now D st) (rest st) raw_type <-> SC (tyat Γ) (seq 0 (length Γ)) B) ->
  Permutation (tree_vars U) (seq 0 (length Δ)) ->
  derivable Σ (j_ty Δ C) -> operation_free_ty C ->
  (SC (now D st) (rest st) raw_type <-> SC (tyat Δ) (seq 0 (length Δ)) C) ->
  (semantic_SC Γ T ambient B <-> semantic_SC Δ U ambient' C).
Proof.
  intros names typed free correspondence names' typed' free' correspondence'.
  rewrite <- (contracted_checker_compact_semantics Γ T ambient B names typed free correspondence).
  exact (contracted_checker_compact_semantics Δ U ambient' C names' typed' free' correspondence').
Qed.
End ContractedDecision.
