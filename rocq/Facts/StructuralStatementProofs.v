(* Package the reusable structural proofs against the advertised statements. *)
From CaTTExp Require Import Statements.
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations PastingRules Rules Scope.
From CaTTExp.Facts Require Import CompleteRenaming CompleteSubstitution ContractionChecks ContractionEndpointTyping
  ContractionGlobularOrder ContractionIdentity ContractionImageTyping ContractionNameSupport ContractionPastingOrder
  ContractionPastingReindex ContractionRank ContractionReindex ContractionTypedAgreement ContractionTypedSupport
  FiniteSubstitution GlobularPastingRules RenamingSound Substitution SupportedSignatureContractions TypingScope.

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

(* This is precisely the variable dependency condition. The statement uses
   equality of substitutions. The compaction proof computes the finite support. *)
Lemma contraction_presentation_order_iff D st names :
  scoped_ctx 0 D -> scoped_state D st ->
  (contraction_presentation_order D st names <->
    compact_dependency_order (current_dependencies D st) names).
Proof.
  intros context scope. induction names as [|x suffix IH]; [reflexivity|].
  split.
  - intros [head tail]. split; [|now apply IH].
    intros i used. destruct (in_dec Nat.eq_dec i suffix) as [inside|outside]; [exact inside|].
    exfalso. apply (Logic.proj2 (ty_name_detection (length D) (now D st x) i
      (ty_name_bound _ _ _ used))); [|exact used].
    transitivity (sub_ty var (now D st x)).
    + apply head. intros j present. unfold omit_name.
      rewrite (Logic.proj2 (Nat.eqb_neq j i)) by (intros ->; contradiction). reflexivity.
    + apply sub_ty_identity. intros i'. reflexivity.
  - intros [head tail]. split; [|now apply IH].
    intros f g agree. apply (substitute_agree_on_ty_names (length D)); [now apply now_scoped|].
    intros i used. exact (agree i (head i used)).
Qed.

Lemma planar_contraction_presentation_order Σ D st T :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> contracts D st -> planar (now D st) T ->
  contraction_presentation_order D st (rev (tree_declarations T)).
Proof.
  intros checked formed [run _] tree.
  pose proof (checked_context_scope Σ checked D formed) as context.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed context
    (formed_contraction_endpoint_closure Σ D checked formed) run) as [scope _].
  apply (Logic.proj2 (contraction_presentation_order_iff D st (rev (tree_declarations T)) context scope)).
  now apply planar_compact_context_order.
Qed.

Local Lemma contraction_presentation_typed Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> ct D st -> Permutation (rest st) names ->
  contraction_presentation_order D st names ->
  let target := compact_context D st names in
  pasting (tyat target) (seq 0 (length target)) /\
  derivable Σ (j_sub target (compact_arguments D st names) D).
Proof.
  intros checked formed contracted reorder presentation target.
  pose proof (checked_context_scope Σ checked D formed) as context.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed context
    (formed_contraction_endpoint_closure Σ D checked formed) (Logic.proj1 (Logic.proj1 contracted)))
    as [scope _].
  apply (contraction_presentation_order_iff D st names context scope) in presentation.
  split.
  - exact (formed_contraction_compact_pasting Σ D st names checked formed contracted reorder presentation).
  - destruct (supported_type_and_term_substitution Σ checked) as [transport_type transport_term].
    exact (formed_contraction_compact_substitution_from_endpoint_action Σ D st names checked formed
      (declaration_endpoint_action_from_supported_substitution Σ D checked transport_type transport_term)
      contracted reorder presentation).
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
