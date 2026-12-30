(* Geometric reflection on the survivor domain used by the coherence rule. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Checker Require Import CoherenceChoices.
From CaTTExp.Facts Require Import CoherenceDecision ContractedSCEquivariance
  NestedGeometricSC NestedGeometricSCDefinitions.

Theorem contracted_checker_nested_geometric_sc Σ D st A :
  definitions_ok Σ -> ct D st ->
  derivable Σ (j_ty D A) -> Forall operation_free_ty D -> operation_free_ty A ->
  exists Γ T (ambient : planar (tyat Γ) T) B ρ,
    Permutation (tree_vars T) (seq 0 (length Γ)) /\
    derivable Σ (j_ty Γ B) /\ operation_free_ty B /\
    sub_ty (kappa st) A = ren_ty ρ B /\
    (raw_sc_b (now D st) (rest st) (sub_ty (kappa st) A) = true <->
      nested_geometric_SC Γ T ambient B).
Proof.
  intros checked contracted formed free_D free_A.
  destruct (formed_contracted_SC_compact Σ D st A checked contracted formed free_D free_A)
    as (Γ & B & ρ & (T & ambient & names) & typed_B & free_B & image & correspondence).
  exists Γ, T, ambient, B, ρ.
  split; [exact names|]. split; [exact typed_B|]. split; [exact free_B|]. split; [exact image|].
  rewrite (contracted_raw_sc_b_spec D st A contracted), correspondence.
  rewrite <- (raw_sc_b_spec (tyat Γ) (seq 0 (length Γ)) B (seq_NoDup _ _))
    by now exists T.
  exact (nested_geometric_sc_b_spec Γ T ambient Σ names checked B typed_B free_B).
Qed.
