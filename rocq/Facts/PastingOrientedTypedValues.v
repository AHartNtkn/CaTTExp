(* Typed operation-free coherence values through object-equality contractions. *)
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules.
From CaTTExp.Facts Require Import AssignedValueRenaming CoherenceDomain CoherenceRankRenaming
  CoherenceValueRenaming ContractedAssignedValues ContractionChecks ContractionCompactContext
  ContractionCompactPresentation ContractionCompactSC ContractionPastingOrder ContractionValueExistence
  PastingDuality PastingDualityGenerators PastingOrientedAnnotations PastingOrientedCoherence
  PastingOrientedContractions PlanarAssignments Presupposition ReflexivityDirected
  RenamingSyntax StructuralStatementProofs Substitution SubstitutionInduction TypedAssignedValues TypedPlanarMapValues
  TypedValueUniqueness TypingScope ValueImageSubstitution.
Import ListNotations.

Local Abbreviation oriented := orient_generator.
Local Abbreviation lookup := orient_lookup.

Fixpoint object_equality_templates t : Prop :=
  match t with
  | var _ => True
  | coh C B s =>
      Forall object_equality_declaration C /\
      fold_right (fun A rest => object_equality_annotations A /\ rest) True C /\
      object_equality_annotations B /\
      fold_right (fun u rest => object_equality_templates u /\ rest) True s
  | _ => False
  end
with object_equality_annotations A : Prop :=
  match A with
  | star => True
  | maps xs y => object_equality_templates y /\
      fold_right (fun t rest => object_equality_templates t /\ rest) True xs
  | cell _ _ B t u =>
      object_equality_annotations B /\ object_equality_templates t /\ object_equality_templates u
  end.

Local Lemma fold_conjunction_forall {T} (P : T -> Prop) xs :
  fold_right (fun t rest => P t /\ rest) True xs <-> Forall P xs.
Proof.
  induction xs as [|x xs IH]; cbn [fold_right].
  - split; [now constructor|tauto].
  - rewrite IH. split; [intros [head tail]; now constructor|now inversion 1].
Qed.

Local Lemma object_equality_coherence_parts C B s :
  object_equality_templates (coh C B s) ->
  Forall object_equality_declaration C /\ Forall object_equality_annotations C /\
    object_equality_annotations B /\ Forall object_equality_templates s.
Proof.
  cbn [object_equality_templates]. now rewrite !fold_conjunction_forall.
Qed.

Section Substitution.
Context (f : nat -> tm) (images : forall x, object_equality_templates (f x)).
Fixpoint object_equality_term_substitution t (free : operation_free t) {struct free} :
  object_equality_templates t -> object_equality_templates (sub f t)
with object_equality_type_substitution A (free : operation_free_ty A) {struct free} :
  object_equality_annotations A -> object_equality_annotations (sub_ty f A).
Proof.
  - destruct free as [x|C B s _ _ args]; [intros _; apply images|].
    cbn [sub tr_tm object_equality_templates]. intros (shapes & context & annotation & terms).
    repeat split; try assumption. clear shapes context annotation.
    induction args as [|t tail head _ IH]; cbn [map fold_right] in *; [exact I|].
    destruct terms as [first rest]. split; [now apply (object_equality_term_substitution t head)|now apply IH].
  - destruct free as [|xs y free_args free_y|k g A t u base left right].
    + exact (fun x => x).
    + cbn [sub_ty tr_ty object_equality_annotations]. intros [output inputs]. split.
      * now apply (object_equality_term_substitution y free_y).
      * clear output. induction free_args as [|t tail head _ IH]; cbn [map fold_right] in *; [exact I|].
        destruct inputs as [first rest]. split; [now apply (object_equality_term_substitution t head)|now apply IH].
    + cbn [sub_ty tr_ty object_equality_annotations]. intros (ty & l & r). repeat split.
      * now apply (object_equality_type_substitution A base).
      * now apply (object_equality_term_substitution t left).
      * now apply (object_equality_term_substitution u right).
Qed.
End Substitution.

Local Lemma object_equality_lookup D x :
  Forall operation_free_ty D -> Forall object_equality_annotations D ->
  object_equality_annotations (tyat D x).
Proof.
  intros free supported. unfold tyat. destruct (nth_error D x) as [A|] eqn:found; [|exact I].
  apply nth_error_In in found. unfold wk_ty. rewrite ren_ty_as_sub.
  apply object_equality_type_substitution; [intros; exact I| |].
  - exact (Logic.proj1 (Forall_forall _ _) free A found).
  - exact (Logic.proj1 (Forall_forall _ _) supported A found).
Qed.

Local Lemma object_equality_contraction_substitutions D st :
  Forall operation_free_ty D ->
  Forall object_equality_annotations D ->
  Forall object_equality_declaration D ->
  contracts D st ->
  forall x, operation_free (kappa st x) /\ object_equality_templates (kappa st x).
Proof.
  intros free supported declarations [run finished].
  assert (preserved : forall from to, steps D from to ->
    (forall x, operation_free (kappa from x) /\ object_equality_templates (kappa from x)) ->
    forall x, operation_free (kappa to x) /\ object_equality_templates (kappa to x)).
  { intros from to path. induction path as [from|from mid to next rest IH]; [tauto|].
    intros state x. apply IH; clear rest IH.
    destruct next as [start c y u g B l r in_c in_y equality ends absent rank order].
    pose proof (PastingOrientedContractions.object_equality_now _ _ _ _ _ _ _ declarations equality) as ->.
    assert (us : operation_free u /\ object_equality_templates u).
    { assert (free_eq : operation_free_ty (cell Eq g star l r)).
      { rewrite <- equality. unfold now.
        apply ContractionValueExistence.operation_free_type_substitution.
        - intros i. exact (Logic.proj1 (state i)).
        - now apply ContractionValueExistence.operation_free_lookup. }
      assert (supported_eq : object_equality_annotations (cell Eq g star l r)).
      { rewrite <- equality. unfold now.
        apply object_equality_type_substitution.
        - intros i. exact (Logic.proj2 (state i)).
        - now apply ContractionValueExistence.operation_free_lookup.
        - now apply object_equality_lookup. }
      inversion free_eq as [| |? ? ? ? ? _ left right]; subst.
      destruct supported_eq as (_ & l_supported & r_supported).
      destruct ends as [[-> _]|[_ ->]]; now split. }
    cbn [kappa]. assert (replacement : forall n,
      operation_free (if n =? y then u else if n =? c then refl_at g star u else var n) /\
      object_equality_templates (if n =? y then u else if n =? c then refl_at g star u else var n)).
    { intros n. split.
      - now apply PastingOrientedContractions.object_replacement_free.
      - destruct (n =? y), (n =? c); try exact I; try exact (Logic.proj2 us).
        change (object_equality_templates (coh [star] (cell Eq g star (var 0) (var 0)) [u])).
        cbn [object_equality_templates object_equality_annotations fold_right].
        repeat split; try solve [repeat constructor]. exact (Logic.proj2 us). }
    intros i. split.
    - apply ContractionValueExistence.operation_free_term_substitution;
        [intros j; exact (Logic.proj1 (replacement j))|exact (Logic.proj1 (state i))].
    - apply object_equality_term_substitution;
        [intros j; exact (Logic.proj2 (replacement j))|exact (Logic.proj1 (state i))|exact (Logic.proj2 (state i))]. }
  exact (preserved _ _ run (fun x => conj (free_var x) I)).
Qed.

Local Lemma orient_value_arguments_complete sym t :
  value_args_complete t -> value_args_complete (orient_free_tm sym t).
Proof.
  revert t. fix go 2. intros t complete.
  destruct complete as [x|C B s width args]; [constructor|].
  cbn [orient_free_tm]. constructor; [now rewrite !length_map|].
  clear width. induction args; cbn [map]; constructor; [now apply go|exact IHargs].
Qed.

Local Lemma orient_generator_renaming sym rho G :
  oriented sym (rename_generator rho G) = rename_generator rho (oriented sym G).
Proof.
  destruct sym.
  - now rewrite !PastingDualityGenerators.total_dual_generator.
  - induction G as [x|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
    cbn [orient_generator rename_generator orient_inputs].
    rewrite map_rev, !map_map. apply f_equal, f_equal.
    induction IH as [|G Gs head _ rest]; cbn [map]; [reflexivity|]. now rewrite head, rest.
Qed.

Local Lemma orient_contracted_endpoint sym Σ C st q t A :
  definitions_ok Σ ->
  ct C st ->
  derivable Σ (j_tm C t A) ->
  operation_free (sub (kappa st) t) ->
  object_equality_templates (sub (kappa st) t) ->
  TypedAssignedValues.lower_term (sub (kappa st) t) q ->
  (forall u, TypedAssignedValues.lower_term u q -> forall Γ B,
    pasting (tyat Γ) (seq 0 (length Γ)) ->
    derivable Σ (j_tm Γ u B) -> operation_free u -> object_equality_templates u ->
    orient_endpoint_values sym (tyat Γ) (seq 0 (length Γ)) u) ->
  orient_endpoint_values sym (now C st) (rest st) (sub (kappa st) t).
Proof.
  intros checked contracted typed raw_free raw_supported smaller IH a known.
  pose proof (term_context Σ C t A typed) as formed.
  destruct (Logic.proj2 contracted) as (T & tree & used).
  destruct (contraction_pasting_compact_order C st T tree used) as [reorder order].
  set (names := rev (tree_declarations T)) in *.
  set (Γ := compact_context C st names).
  set (rho := compact_survivor_renaming names).
  set (u := sub (compact_name names) (sub (kappa st) t)).
  pose proof (typed_contracted_term_in_presentation Σ C st T t A checked
    (Logic.proj1 contracted) tree used typed) as typed_u.
  fold names Γ u in typed_u.
  destruct (checked_term_scope Σ checked C t A typed) as [_ [scope _]].
  assert (compact_images : forall x,
    operation_free (compact_name names x) /\ object_equality_templates (compact_name names x)).
  { intros x. unfold compact_name. destruct (surviving_name_index x names); split; [constructor|exact I|constructor|exact I]. }
  assert (free_u : operation_free u).
  { apply ContractionValueExistence.operation_free_term_substitution; [|exact raw_free].
    intros x. exact (Logic.proj1 (compact_images x)). }
  assert (supported_u : object_equality_templates u).
  { apply object_equality_term_substitution; [|exact raw_free|exact raw_supported].
    intros x. exact (Logic.proj2 (compact_images x)). }
  destruct (formed_contraction_compact_presentation Σ C st names checked formed contracted reorder order)
    as [labels endpoints].
  pose proof (endpoints t scope) as recovered. fold rho u in recovered.
  assert (lower : TypedAssignedValues.lower_term u q).
  { unfold TypedAssignedValues.lower_term. rewrite <- (coherence_term_rank_renaming rho u), <- recovered.
    exact smaller. }
  pose proof (formed_contraction_compact_pasting Σ C st names checked formed contracted reorder order) as pasted.
  fold Γ in pasted.
  destruct (typed_operation_free_assigned_value Σ Γ u _ checked pasted typed_u free_u) as (v & certified & _).
  destruct (IH u lower Γ _ pasted typed_u free_u supported_u _ (assigned_value_is_value _ _ _ _ certified))
    as (w & reflected & related).
  assert (domains : Permutation (map rho (seq 0 (length Γ))) (rest st)).
  { unfold Γ, rho. rewrite compact_context_length, compact_survivor_renaming_enumerates.
    now apply Permutation_sym. }
  assert (agrees : forall i, In i (seq 0 (length Γ)) -> now C st (rho i) = ren_ty rho (tyat Γ i)).
  { unfold Γ, rho. rewrite compact_context_length. intros i inside. apply in_seq in inside as [_ bound].
    exact (labels i bound). }
  pose proof (assigned_value_rename _ _ _ _ _ domains agrees _ _ certified) as renamed.
  rewrite <- recovered in renamed.
  assert (same : Permutation a (map (rename_generator rho) v)).
  { eapply typed_contracted_operation_free_value_unique;
      [exact checked|exact contracted|exact typed|exact raw_free|exact known|].
    now apply assigned_value_is_value. }
  assert (complete : value_args_complete (orient_free_tm sym u)).
  { apply orient_value_arguments_complete. apply (ContractedAssignedValues.formed_args_complete Σ).
    rewrite <- (sub_tm_identity u var (fun _ => eq_refl)).
    eapply TypedValueUniqueness.typed_operation_free_annotations_under_substitution;
      [exact typed_u|exact free_u|intros; constructor]. }
  assert (agrees' : forall i, In i (seq 0 (length Γ)) ->
    lookup sym (now C st) (rho i) = ren_ty rho (lookup sym (tyat Γ) i)).
  { intros i inside. unfold orient_lookup. rewrite agrees by exact inside. apply orient_declaration_renaming. }
  exists (map (rename_generator rho) w). split.
  - rewrite recovered, PastingOrientedContractions.orient_free_term_renaming by exact free_u.
    eapply ContractedAssignedValues.value_domain.
    + intros i inside. exact (Permutation_in i domains inside).
    + exact (Logic.proj1 (CoherenceValueRenaming.rename_values rho) _ _ _ _ reflected complete _ agrees').
  - transitivity (map (oriented sym) (map (rename_generator rho) v)); [now apply Permutation_map|].
    replace (map (oriented sym) (map (rename_generator rho) v))
      with (map (rename_generator rho) (map (oriented sym) v)).
    + now apply Permutation_map.
    + rewrite !map_map. apply map_ext. intro G. symmetry. apply orient_generator_renaming.
Qed.

Theorem orient_object_equality_nested_typed_value sym Σ :
  definitions_ok Σ -> forall t Γ A,
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t -> object_equality_templates t ->
  orient_endpoint_values sym (tyat Γ) (seq 0 (length Γ)) t.
Proof.
  intros checked. refine (well_founded_induction TypedAssignedValues.lower_term_wf
    (fun t => forall Γ A, pasting (tyat Γ) (seq 0 (length Γ)) ->
      derivable Σ (j_tm Γ t A) -> operation_free t -> object_equality_templates t ->
      orient_endpoint_values sym (tyat Γ) (seq 0 (length Γ)) t) _).
  intros t IH Γ A pasted typed free supported raw original.
  destruct free as [x|C B s free_context free_type free_args].
  - exists (map (oriented sym) raw). split; [now apply PastingOrientedAnnotations.orient_variable_value|reflexivity].
  - destruct (TypedAssignedValues.coherence_annotation _ _ _ _ _ _ typed)
      as (_ & annotation & _ & substitution).
    destruct (typed_operation_free_assigned_value Σ Γ (coh C B s) A checked pasted typed
      (free_coh C B s free_context free_type free_args)) as (certified & value & _).
    assert (same : Permutation raw certified).
    { eapply typed_operation_free_value_unique; [exact checked|exact typed|now constructor|exact original|].
      now apply assigned_value_is_value. }
    inversion value as [|C' B' s' st rho v z width contracted witness assignment args]. subst.
    apply object_equality_coherence_parts in supported as
      (declarations & context_supported & type_supported & args_supported).
    pose proof (object_equality_contraction_substitutions C st
      free_context context_supported declarations (Logic.proj1 contracted)) as images.
    assert (endpoint_transport : match sub_ty (kappa st) B with
      | cell _ _ _ t u =>
          orient_endpoint_values sym (now C st) (rest st) t /\
          orient_endpoint_values sym (now C st) (rest st) u
      | _ => True
      end).
    { destruct B as [|Xs Y|k g B t u]; [exact I|exact I|].
      destruct type_supported as (_ & supports_t & supports_u).
      destruct (typed_cell_endpoints Σ C k g B t u annotation) as [typed_t typed_u].
      inversion free_type as [| |? ? ? ? ? _ free_t free_u]; subst.
      destruct (TypedAssignedValues.lower_coherence_endpoints C st k g B t u s contracted)
        as [lower_t lower_u].
      assert (transport : forall e, derivable Σ (j_tm C e B) -> operation_free e ->
        object_equality_templates e -> TypedAssignedValues.lower_term (sub (kappa st) e) (coh C (cell k g B t u) s) ->
        orient_endpoint_values sym (now C st) (rest st) (sub (kappa st) e)).
      { intros e typed_e free_e support_e rank.
        eapply orient_contracted_endpoint;
          [exact checked|exact contracted|exact typed_e| | |exact rank|exact IH].
        - apply ContractionValueExistence.operation_free_term_substitution;
            [intros x; exact (Logic.proj1 (images x))|exact free_e].
        - apply object_equality_term_substitution;
            [intros x; exact (Logic.proj2 (images x))|exact free_e|exact support_e]. }
      exact (conj (transport t typed_t free_t supports_t lower_t)
        (transport u typed_u free_u supports_u lower_u)). }
    assert (bound : match sub_ty (kappa st) B with
      | cell To g Q _ _ => g <= declaration_arity Q
      | _ => True
      end).
    { destruct B as [|Xs Y|[|] g B t u]; try exact I.
      change (g <= declaration_arity (sub_ty (kappa st) B)).
      rewrite PastingOrientedContractions.sub_ty_arity.
      now apply (reflexivity_view_gap_bound Σ C To g B t u). }
    destruct (complete_substitution_action Σ C Γ s substitution) as (_ & _ & argument_types).
    assert (values : forall c, In c (rest st) -> exists w,
      value_of (lookup sym (tyat Γ)) (seq 0 (length Γ))
        (orient_free_tm sym (nth c s (var 0))) w /\
      Permutation (map (oriented sym) (v c)) w).
    { intros c present.
      pose proof (contracts_rest_in_range C st (Logic.proj1 contracted) c present) as bounded.
      assert (within : c < length s) by now rewrite width.
      destruct (nth_error C c) as [D|] eqn:found; [|now apply nth_error_Some in bounded].
      specialize (IH (at_ s c) (TypedAssignedValues.lower_argument C B s c within)
        Γ _ pasted (argument_types c D found)
        (TypedPlanarMapValues.typed_free_argument _ _ _ _ _ substitution free_args bounded)).
      assert (arg_supported : object_equality_templates (at_ s c)).
      { apply (Logic.proj1 (Forall_forall _ _) args_supported), nth_In. exact within. }
      unfold at_ in IH, arg_supported.
      rewrite (nth_indep _ (var (c - length s)) (var 0)) in IH, arg_supported by exact within.
      exact (IH arg_supported _ (assigned_value_is_value _ _ _ _ (args c present))). }
    destruct (orient_object_contracted_coherence_value sym _ _ _ _ _ _ _ _ _
      width free_context free_type declarations contracted witness assignment bound endpoint_transport values)
      as (w & oriented_value & same').
    exists w. split; [exact oriented_value|].
    transitivity (map (oriented sym) (flat_map (image v) z)); [now apply Permutation_map|exact same'].
Qed.
