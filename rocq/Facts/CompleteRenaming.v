(* Thm 1 for the current kernel judgments. *)
From CaTTExp Require Import Statements.
From CaTTExp.Kernel Require Import Judgments Renaming.
From CaTTExp.Facts Require Import ContractionReindex PastingRenaming RenamingSound.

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

Theorem renaming_and_weakening : Thm1.
Proof.
  split; [|split].
  - intros Σ checked Γ Δ F ρ typed.
    destruct (rename_context_indexed_judgments_aligned Σ checked)
      as (derive_image & telescope_image & signature_image & multimap_image).
    split; [intros context; exact (derive_image _ context Γ Δ F ρ eq_refl typed)|].
    split; [intros A type; exact (derive_image _ type Γ Δ F ρ eq_refl typed)|].
    split; [intros t A term; exact (derive_image _ term Γ Δ F ρ eq_refl typed)|].
    split; [intros τ T substitution; exact (derive_image _ substitution Γ Δ F ρ eq_refl typed)|].
    split; [intros E T δ contracted; exact (telescope_image Γ Δ F ρ E T δ typed contracted)|].
    split; [intros es signature; exact (signature_image Γ Δ F ρ First es typed signature)|].
    split; [intros es signature; exact (signature_image Γ Δ F ρ Last es typed signature)|].
    intros t Xs Z multimap. exact (multimap_image Γ Δ F ρ t Xs Z typed multimap).
  - exact pasting_reindex.
  - exact contraction_reindex.
Qed.
