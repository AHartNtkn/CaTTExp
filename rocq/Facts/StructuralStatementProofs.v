(* The structural theorems for typed substitution and context contraction. *)
From CaTTExp Require Import Statements.
From CaTTExp.Kernel Require Import CompactContext Judgments PastingDeclarations PastingRules
  Renaming Rules Scope.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionChecks ContractionCompactContext
  ContractionIdentity ContractionImageTyping ContractionJoining ContractionNameSupport
  ContractionPastingOrder ContractionRank ContractionReflexivityTyping ContractionReindex
  ContractionSurvivorSupport ContractionTypedAgreement ContractionTypedSupport FiniteSubstitution
  GlobularPastingOrder GlobularPastingRules LocalTypingActions PastingRenaming Presupposition
  RenamingInduction RenamingSound RenamingSyntax Substitution SubstitutionInduction
  SupportedSignatureContractions SupportedSubstitution SupportedSubstitutionRows TypingScope.
Import ListNotations.

(* Thm 7. Two contractions of a formed context have the same ordered
   surviving declarations when the results are globular. *)

Local Lemma globular_order_pasting D xs order :
  globular_pasting_order D xs order -> pasting D xs.
Proof. intros (T & _ & typed & names & _). now exists T. Qed.

Theorem well_formed_globular_contractions_agree Σ D s t order order' :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  contracts D s -> contracts D t ->
  globular_pasting_order (now D s) (rest s) order ->
  globular_pasting_order (now D t) (rest t) order' ->
  order = order' /\
  (forall i, In i order -> now D s i = now D t i) /\
  (forall i, i < length D -> kappa s i = kappa t i).
Proof.
  intros checked formed contracts_s contracts_t first second.
  assert (ct_s : ct D s) by (split; [exact contracts_s|exact (globular_order_pasting _ _ _ first)]).
  assert (ct_t : ct D t) by (split; [exact contracts_t|exact (globular_order_pasting _ _ _ second)]).
  destruct (well_formed_contraction_entries_agree Σ D s t checked formed ct_s ct_t)
    as (names & types & images).
  split.
  - rewrite <- names in second. eapply globular_pasting_order_unique.
    + exact (contracts_rest_nodup D s contracts_s).
    + exact types.
    + exact first.
    + exact second.
  - split; [|exact images].
    intros i inside. apply types. exact (Permutation_in i (globular_pasting_order_permutation _ _ _ first) inside).
Qed.

(* Thm 1 for the current kernel judgments. *)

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

(* A compact contraction target is a pasting context on de Bruijn indices. *)

Local Definition compact_index names x :=
  match surviving_name_index x names with
  | Some i => i
  | None => length names
  end.

Local Lemma compact_index_enumerates names : NoDup names -> map (compact_index names) names = seq 0 (length names).
Proof.
  induction names as [|x names IH]; [reflexivity|].
  intros distinct. apply NoDup_cons_iff in distinct as [fresh distinct].
  change (compact_index (x :: names) x :: map (compact_index (x :: names)) names =
    0 :: seq 1 (length names)).
  assert (at_head : compact_index (x :: names) x = 0).
  { unfold compact_index. cbn [surviving_name_index]. now rewrite Nat.eqb_refl. }
  rewrite at_head, <- (seq_shift (length names) 0), <- (IH distinct), map_map. f_equal.
  apply map_ext_in. intros y inside. unfold compact_index. cbn [surviving_name_index].
  assert (different : (y =? x) = false) by (apply Nat.eqb_neq; intros ->; contradiction).
  destruct (surviving_name_index_exists names y inside) as [i found].
  now rewrite different, found.
Qed.

Local Lemma compact_type_rename names A : sub_ty (compact_name names) A = ren_ty (compact_index names) A.
Proof.
  rewrite ren_ty_as_sub. apply sub_ty_ext. intros x.
  unfold compact_name, compact_index. now destruct (surviving_name_index x names).
Qed.

Theorem formed_contraction_compact_pasting Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> ct D st ->
  Permutation (rest st) names -> compact_dependency_order (current_dependencies D st) names ->
  pasting (tyat (compact_context D st names)) (seq 0 (length (compact_context D st names))).
Proof.
  intros checked formed [(run & finished) pasted] reorder order.
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx
    (formed_contraction_endpoint_closure Σ D checked formed) run) as [scoped _].
  pose proof (Permutation_NoDup reorder (contracts_rest_nodup D st (conj run finished))) as distinct.
  rewrite compact_context_length, <- (compact_index_enumerates names distinct).
  eapply (pasting_rename_on (now D st)).
  - destruct pasted as (T & typed & used). exists T. split; [exact typed|].
    exact (Permutation_trans used reorder).
  - intros x inside. destruct (surviving_name_index_exists names x inside) as [i found].
    unfold compact_index at 1. rewrite found, (compact_type_lookup D st names x i ctx scoped distinct order found).
    apply compact_type_rename.
Qed.

Corollary contraction_pasting_target Σ D st T :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> contracts D st ->
  planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  let target := compact_context D st (rev (tree_declarations T)) in
  pasting (tyat target) (seq 0 (length target)).
Proof.
  intros checked formed contracted typed used target. unfold target.
  destruct (contraction_pasting_compact_order D st T typed used) as [names order].
  apply (formed_contraction_compact_pasting Σ D st); try assumption.
  split; [exact contracted|]. now exists T.
Qed.

(* Extract an endpoint from its declaration and transport it in the
   original declaration's suffix. *)

Local Lemma sub_tm_shift f k t :
  sub f (wk k t) = sub (fun i => f (k + i)) t.
Proof.
  unfold wk. rewrite ren_tm_as_sub. apply sub_tm_comp. reflexivity.
Qed.

Theorem declaration_endpoint_action_from_supported_substitution Σ D :
  definitions_ok Σ ->
  (forall Δ B, derivable Σ (j_ty Δ B) -> supported_substitution_preserves_at Σ (j_ty Δ B)) ->
  (forall Δ t B, derivable Σ (j_tm Δ t B) -> supported_substitution_preserves_at Σ (j_tm Δ t B)) ->
  declaration_endpoint_action Σ D.
Proof.
  intros checked transport_type transport_term Γ f c g A l r t formed target declaration ends assignment.
  unfold tyat in declaration.
  destruct (nth_error D c) as [[|Xs Z|[|] h B a b]|] eqn:found; try discriminate.
  change (cell Eq h (wk_ty (S c) B) (wk (S c) a) (wk (S c) b) =
    cell Eq g A l r) in declaration.
  injection declaration as <- <- <- <-.
  set (Δ := skipn (S c) D).
  pose proof (typed_declaration_suffix Σ D c _ formed found) as typed.
  change (derivable Σ (j_ty Δ (cell Eq h B a b))) in typed.
  destruct (ContractionReflexivityTyping.reflexivity_cell_premises _ _ _ _ _ _ _ typed)
    as (base & left & right & gap).
  pose proof (type_context Σ Δ B base) as suffix.
  pose proof (Logic.proj2 (checked_type_scope Σ checked Δ B base)) as base_scope.
  assert (bound : S c <= length D) by (apply Nat.le_succ_l, nth_error_Some; congruence).
  assert (endpoint : forall v,
    derivable Σ (j_tm Δ v B) ->
    (forall i, In i (endpoint_support D (wk_ty (S c) B) (wk (S c) v)) ->
      derivable Σ (j_tm Γ (f i) (sub_ty f (tyat D i)))) ->
    derivable Σ (j_ty Γ (cell Eq h (sub_ty f (wk_ty (S c) B))
      (sub f (wk (S c) v)) (sub f (wk (S c) v))))).
  { intros v term images.
    destruct (checked_term_scope Σ checked Δ v B term) as [_ [term_scope _]].
    set (W := endpoint_support Δ B v).
    set (f' := fun i => f (S c + i)).
    assert (typed_images : supported_substitution Σ Δ Γ W f').
    { constructor; try assumption.
      - intros i used. apply in_app_or in used as [used|used].
        + exact (ty_name_bound _ _ _ used).
        + exact (tm_name_bound _ _ _ used).
      - exact (formed_derivation_support Σ (j_tm Δ v B) checked term).
      - intros i used. unfold f'.
        assert (lifted : In (S c + i) (endpoint_support D (wk_ty (S c) B) (wk (S c) v))).
        { apply (Logic.proj2 (ContractionTypedSupport.endpoint_support_weakening
            D (S c) B v (S c + i) bound base_scope term_scope)).
          now apply in_map. }
        pose proof (images _ lifted) as image.
        rewrite type_at_suffix, SubstitutionInduction.sub_ty_shift in image.
        exact image. }
    rewrite SubstitutionInduction.sub_ty_shift, !sub_tm_shift. fold f'.
    pose proof (transport_type _ _ base Γ W f' typed_images) as mapped_base.
    pose proof (transport_term _ _ _ term Γ W f' typed_images (fun i used => used)) as mapped_term.
    apply (substitute_cell_row Σ Γ f' Eq h B v v); try assumption.
    apply mapped_base. intros i used. apply in_or_app. now left. }
  destruct ends as [-> | ->]; now apply endpoint.
Qed.

Local Lemma original_equality_gap Σ D c g A l r :
  derivable Σ (j_ctx D) ->
  tyat D c = cell Eq g A l r ->
  side_holds (s_gap Eq g A).
Proof.
  intros formed declaration. unfold tyat in declaration.
  destruct (nth_error D c) as [[|Xs Z|[|] h B a b]|] eqn:found; try discriminate.
  change (cell Eq h (wk_ty (S c) B) (wk (S c) a) (wk (S c) b) =
    cell Eq g A l r) in declaration.
  injection declaration as <- <- <- <-.
  pose proof (typed_declaration_suffix Σ D c _ formed found) as typed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ typed) as (_ & _ & _ & gap).
  unfold wk_ty. now apply rename_gap.
Qed.

Lemma declaration_endpoint_action_for_object_variables Σ D :
  (forall c g A l r t, tyat D c = cell Eq g A l r -> (t = l \/ t = r) ->
    A = star /\ exists i, t = var i) ->
  declaration_endpoint_action Σ D.
Proof.
  intros objects Γ f c g A l r t formed target declaration ends images.
  destruct (objects c g A l r t declaration ends) as [-> [i ->]].
  destruct (original_equality_variable_endpoints Σ D c g star l r formed declaration)
    as [left right].
  assert (at_i : i < length D /\ tyat D i = star).
  { destruct ends as [same|same]; symmetry in same; [exact (left i same)|exact (right i same)]. }
  destruct at_i as [bound type_i].
  assert (used : In i (endpoint_support D star (var i))).
  { apply in_or_app. right. now apply endpoint_variable_name. }
  pose proof (images i used) as image.
  rewrite type_i in image.
  apply (substitute_cell_row Σ Γ f Eq g star (var i) (var i)); try exact image.
  - eapply derive; [apply r_star|now constructor].
  - exact (original_equality_gap Σ D c g star l r formed declaration).
Qed.

Corollary contraction_pasting_substitution_for_object_variables Σ D st T :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  (forall c g A l r t, tyat D c = cell Eq g A l r -> (t = l \/ t = r) ->
    A = star /\ exists i, t = var i) ->
  contracts D st -> planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  let names := rev (tree_declarations T) in
  derivable Σ (j_sub (compact_context D st names) (compact_arguments D st names) D).
Proof.
  intros checked formed objects.
  apply (contraction_pasting_substitution_from_endpoint_action Σ D st T checked formed).
  now apply declaration_endpoint_action_for_object_variables.
Qed.

Corollary contraction_pasting_substitution_from_ambient_transport Σ D st T :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  contracts D st -> planar (now D st) T -> Permutation (tree_vars T) (rest st) ->
  let names := rev (tree_declarations T) in
  derivable Σ (j_sub (compact_context D st names) (compact_arguments D st names) D).
Proof.
  intros checked formed.
  destruct (supported_type_and_term_substitution Σ checked)
    as [transport_type transport_term].
  apply (contraction_pasting_substitution_from_endpoint_action Σ D st T checked formed).
  exact (declaration_endpoint_action_from_supported_substitution Σ D checked transport_type transport_term).
Qed.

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
