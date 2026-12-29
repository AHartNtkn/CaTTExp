(* Eliminate checked opaque definitions from newest to oldest. *)
From CaTTExp.Kernel Require Import OperationHeads Rules Unfolding.
From CaTTExp.Facts Require Import CheckedRegistryHeadBounds TermFormation UnfoldingDerivation
  UnfoldingJudgmentBounds.

Definition registry_unfolding_computations : Prop :=
  forall h b, symbol_count <= h -> not_var b ->
    unfolding_indexed_rows h b /\ unfolding_remaining_contractions h b.

Theorem unfold_checked_registry_from_computations Σ :
  registry_unfolding_computations -> definitions_ok Σ ->
  forall J, derivable Σ J -> derivable [] (unfold_registry Σ J).
Proof.
  intros computations checked.
  induction checked as [|Σ D A t checked IH typed formed nonvariable]; intros J derived.
  - exact derived.
  - rewrite unfold_registry_last. apply IH.
    assert (registered : definitions_ok (Σ ++ [Opaque D A t]))
      by exact (one_more Σ D A t checked typed formed nonvariable).
    assert (newest : symbol_count <= symbol_count + length Σ) by apply Nat.le_add_r.
    assert (cutoff : 1 <= symbol_count + length Σ) by (unfold symbol_count in *; lia).
    destruct (computations (symbol_count + length Σ) t newest nonvariable) as [indexed contractions].
    eapply unfold_derivable_from_rows; [exact nonvariable|exact cutoff|exact checked| |exact indexed|exact contractions|exact derived].
    exact (checked_extension_symbol_action Σ (Opaque D A t) registered).
Qed.

Theorem primitive_judgment_conservative_from_computations Σ J :
  registry_unfolding_computations -> definitions_ok Σ -> judgment_operation_head_bound J <= symbol_count ->
  (derivable Σ J <-> derivable [] J).
Proof.
  intros computations checked primitive. split.
  - intros derived. pose proof (unfold_checked_registry_from_computations Σ computations checked J derived) as expanded.
    now rewrite unfold_registry_preserves_primitive_judgment in expanded.
  - intros primitive_derivation. change (derivable ([] ++ Σ) J).
    now apply derivable_registry_extension.
Qed.
