(* Thm 1 for the current kernel judgments. *)
From CaTTExp.Kernel Require Import Judgments Renaming.
From CaTTExp.Facts Require Import ContractionReindex PastingRenaming.

Theorem pasting_reindex Σ D E ρ :
  typed_renaming Σ D E ρ ->
  Permutation (map ρ (seq 0 (length D))) (seq 0 (length E)) ->
  pasting (tyat D) (seq 0 (length D)) ->
  pasting (tyat E) (seq 0 (length E)).
Proof.
  intros typed domains pasted.
  assert (lookup : forall x, In x (seq 0 (length D)) -> tyat E (ρ x) = ren_ty ρ (tyat D x)).
  { intros x inside. apply in_seq in inside as [_ bound].
    exact (typed_renaming_tyat Σ D E ρ typed x bound). }
  destruct (pasting_rename_on (tyat D) (tyat E) (seq 0 (length D)) ρ pasted lookup)
    as (T & tree & labels).
  exists T. split; [exact tree|exact (Permutation_trans labels domains)].
Qed.
