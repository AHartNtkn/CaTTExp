(* Thm 7. Agreement of contractions, typing, and the equality-free case. *)
From CaTTExp Require Import Statements.
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations PastingRules Rules Scope.
From CaTTExp.Facts Require Import ContractionChecks ContractionEndpointTyping
  ContractionGlobularOrder ContractionIdentity ContractionImageTyping ContractionNameSupport
  ContractionPastingOrder ContractionPastingReindex ContractionRank ContractionTypedAgreement ContractionTypedSupport
  GlobularPastingRules Substitution SupportedSignatureContractions TypingScope.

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

Theorem contraction_no_choices : Thm7.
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
