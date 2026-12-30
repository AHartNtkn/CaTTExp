(* Numbered structural theorems for the audit. *)
From CaTTExp Require Import Statements.
From CaTTExp.Kernel Require Import Coherence PastingDeclarations.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionChecks ContractionIdentity
  ContractionPastingOrder ContractionReindex ContractionTypedAgreement FiniteSubstitution
  GlobularPastingRules RenamingSound StructuralStatementProofs.

(* Package the reusable structural proofs against the advertised statements. *)

Theorem renaming_and_weakening : Statements.Thm1.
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

Theorem finite_substitution_laws : Statements.Thm2.
Proof.
  repeat split.
  - exact finite_ty_identity.
  - exact finite_tm_identity.
  - exact finite_args_identity.
  - intros n A σ τ scope _ _. now apply finite_ty_comp.
  - intros n u σ τ scope _ _. now apply finite_tm_comp.
  - intros n ρ σ τ scope _ _. now apply finite_args_comp.
Qed.

Theorem complete_substitution : Statements.Thm3.
Proof.
  intros Σ checked Γ Δ σ typed.
  split; [intros A; exact (substitute_complete_type Σ checked Γ Δ σ A typed)|].
  split; [intros t A; exact (substitute_complete_term Σ checked Γ Δ σ t A typed)|].
  split; [intros t Xs Z; exact (substitute_complete_multimap Σ checked Γ Δ σ t Xs Z typed)|].
  split; [intros τ Θ; exact (substitute_complete_substitution Σ checked Γ Δ σ τ Θ typed)|].
  split; [intros E T δ; exact (substitute_complete_telescope Σ checked Γ Δ σ E T δ typed)|].
  split.
  - intros es. exact (substitute_complete_signature Σ checked Γ Δ σ First es typed).
  - intros es. exact (substitute_complete_signature Σ checked Γ Δ σ Last es typed).
Qed.

Theorem contraction_no_choices : Statements.Thm7.
Proof.
  intros Σ D checked formed. split.
  - intros s t. exact (well_formed_contraction_entries_agree Σ D s t checked formed).
  - split.
    + intros s t first second [contracts_s _] [contracts_t _] first_names first_rules second_names second_rules.
      apply (well_formed_globular_contractions_agree Σ D s t first second checked formed contracts_s contracts_t).
      * apply (Logic.proj2 (globular_pasting_order_iff_named_ps _ _ _ (contracts_rest_nodup D s contracts_s))).
        now split.
      * apply (Logic.proj2 (globular_pasting_order_iff_named_ps _ _ _ (contracts_rest_nodup D t contracts_t))).
        now split.
    + split.
      * intros st names. exact (contraction_presentation_typed Σ D st names checked formed).
      * split.
        -- intros st contracted.
           destruct (Logic.proj2 contracted) as (T & tree & used).
           destruct (contraction_pasting_compact_order D st T tree used) as [reorder _].
           pose proof (planar_contraction_presentation_order Σ D st T checked formed
             (Logic.proj1 contracted) tree) as presentation.
           exists (rev (tree_declarations T)). split; [exact reorder|]. split; [exact presentation|].
           exact (contraction_presentation_typed Σ D st _ checked formed contracted reorder presentation).
        -- intros st names no_equalities. split.
           ++ intros (contracted & reorder & presentation).
              apply (equality_free_contraction D st no_equalities) in contracted as [-> [T [planar_T used]]].
              split; [reflexivity|]. split; [exact reorder|]. split; [exact presentation|].
              exists T. split; [exact planar_T|]. exact (Permutation_trans used reorder).
           ++ intros (-> & reorder & presentation & T & planar_T & used).
              split; [|now split].
              apply (equality_free_contraction D _ no_equalities).
              split; [reflexivity|]. exists T. split; [exact planar_T|].
              exact (Permutation_trans used (Permutation_sym reorder)).
Qed.
