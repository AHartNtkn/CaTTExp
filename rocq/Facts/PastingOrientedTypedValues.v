(* Typed operation-free coherence values through object-equality contractions. *)
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules.
From CaTTExp.Facts Require Import AssignedValueRenaming CoherenceDomain CoherenceValueRenaming ContractedAssignedValues ContractionChecks
  ContractionCompactPresentation ContractionValueExistence PastingDuality PastingDualityGenerators PastingOrientedAnnotations
  PastingOrientedContractions PlanarAssignments Presupposition ReflexivityDirected
  RenamingSyntax Substitution SubstitutionInduction TypedAssignedValues TypedPlanarMapValues
  TypedValueUniqueness ValueImageSubstitution.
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

Local Lemma orient_contracted_endpoint_with sym f (supported : tm -> Prop) Σ C st t A :
  (forall rho u, operation_free u -> f (ren rho u) = ren rho (f u)) ->
  (forall u, value_args_complete u -> value_args_complete (f u)) ->
  definitions_ok Σ ->
  ct C st ->
  derivable Σ (j_tm C t A) ->
  operation_free (sub (kappa st) t) ->
  (forall names, supported (sub (compact_name names) (sub (kappa st) t))) ->
  (forall u Γ B, (forall q, TypedAssignedValues.lower_term (sub (kappa st) t) q ->
    TypedAssignedValues.lower_term u q) ->
    pasting (tyat Γ) (seq 0 (length Γ)) ->
    derivable Σ (j_tm Γ u B) -> operation_free u -> supported u ->
    oriented_endpoint_values sym f (tyat Γ) (seq 0 (length Γ)) u) ->
  oriented_endpoint_values sym f (now C st) (rest st) (sub (kappa st) t).
Proof.
  intros action_renaming action_complete checked contracted typed raw_free raw_supported evaluated a known.
  destruct (TypedAssignedValues.contracted_endpoint_presentation Σ C st t A checked contracted typed)
    as (names & typed_u & pasted & compact_free & recovered & lower & domains & agrees).
  set (Γ := compact_context C st names) in *.
  set (rho := compact_survivor_renaming names) in *.
  set (u := sub (compact_name names) (sub (kappa st) t)) in *.
  pose proof (compact_free raw_free) as free_u.
  destruct (typed_operation_free_assigned_value Σ Γ u _ checked pasted typed_u free_u) as (v & certified & _).
  destruct (evaluated u Γ _ lower pasted typed_u free_u (raw_supported names) _ (assigned_value_is_value _ _ _ _ certified))
    as (w & reflected & related).
  pose proof (assigned_value_rename _ _ _ _ _ domains agrees _ _ certified) as renamed.
  rewrite <- recovered in renamed.
  assert (same : Permutation a (map (rename_generator rho) v)).
  { eapply typed_contracted_operation_free_value_unique;
      [exact checked|exact contracted|exact typed|exact raw_free|exact known|].
    now apply assigned_value_is_value. }
  assert (complete : value_args_complete (f u)).
  { apply action_complete. apply (ContractedAssignedValues.formed_args_complete Σ).
    rewrite <- (sub_tm_identity u var (fun _ => eq_refl)).
    eapply TypedValueUniqueness.typed_operation_free_annotations_under_substitution;
      [exact typed_u|exact free_u|intros; constructor]. }
  assert (agrees' : forall i, In i (seq 0 (length Γ)) ->
    lookup sym (now C st) (rho i) = ren_ty rho (lookup sym (tyat Γ) i)).
  { intros i inside. unfold orient_lookup. rewrite agrees by exact inside. apply orient_declaration_renaming. }
  exists (map (rename_generator rho) w). split.
  - rewrite recovered, action_renaming by exact free_u.
    eapply ContractedAssignedValues.value_domain.
    + intros i inside. exact (Permutation_in i domains inside).
    + exact (Logic.proj1 (CoherenceValueRenaming.rename_values rho) _ _ _ _ reflected complete _ agrees').
  - transitivity (map (oriented sym) (map (rename_generator rho) v)); [now apply Permutation_map|].
    replace (map (oriented sym) (map (rename_generator rho) v))
      with (map (rename_generator rho) (map (oriented sym) v)).
    + now apply Permutation_map.
    + rewrite !map_map. apply map_ext. intro G. symmetry. apply orient_generator_renaming.
Qed.

Local Definition contracted_endpoint_support (supported : tm -> Prop) B st :=
  match B with
  | cell _ _ _ t u => supported (sub (kappa st) t) /\ supported (sub (kappa st) u)
  | _ => True
  end.

Theorem orient_nested_typed_value_with sym f (supported : tm -> Prop) Σ :
  (forall x, f (var x) = var x) ->
  (forall rho u, operation_free u -> f (ren rho u) = ren rho (f u)) ->
  (forall u, value_args_complete u -> value_args_complete (f u)) ->
  (forall names u, operation_free u -> supported u -> supported (sub (compact_name names) u)) ->
  (forall C B s, supported (coh C B s) -> Forall supported s) ->
  (forall C B s st, Forall operation_free_ty C -> operation_free_ty B -> ct C st -> supported (coh C B s) ->
    contracted_endpoint_support supported B st) ->
  (forall Γ C B s st rho v z A,
    derivable Σ (j_tm Γ (coh C B s) A) ->
    pasting (tyat Γ) (seq 0 (length Γ)) ->
    derivable Σ (j_ty C B) -> derivable Σ (j_sub Γ s C) ->
    length s = length C -> Forall operation_free_ty C -> operation_free_ty B ->
    Forall operation_free s -> supported (coh C B s) -> ct C st ->
    the_cell (now C st) (rest st) (sub_ty (kappa st) B) z ->
    generator_image_assignment (now C st) (rest st) (tyat Γ) (seq 0 (length Γ)) rho v ->
    (forall c, In c (rest st) -> value_of (tyat Γ) (seq 0 (length Γ)) (nth c s (var 0)) (v c)) ->
    (match sub_ty (kappa st) B with
     | cell To g Q _ _ => g <= declaration_arity Q
     | _ => True
     end) ->
    (match sub_ty (kappa st) B with
     | cell _ _ _ t u => oriented_endpoint_values sym f (now C st) (rest st) t /\
         oriented_endpoint_values sym f (now C st) (rest st) u
     | _ => True
     end) ->
    (forall c, c < length C -> oriented_endpoint_values sym f
       (tyat Γ) (seq 0 (length Γ)) (nth c s (var 0))) ->
    oriented_endpoint_values sym f (tyat Γ) (seq 0 (length Γ)) (coh C B s)) ->
  definitions_ok Σ -> forall t Γ A,
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t -> supported t ->
  oriented_endpoint_values sym f (tyat Γ) (seq 0 (length Γ)) t.
Proof.
  intros action_var action_renaming action_complete compact_supported argument_support endpoint_support
    coherence_value checked.
  refine (well_founded_induction TypedAssignedValues.lower_term_wf
    (fun t => forall Γ A, pasting (tyat Γ) (seq 0 (length Γ)) ->
      derivable Σ (j_tm Γ t A) -> operation_free t -> supported t ->
      oriented_endpoint_values sym f (tyat Γ) (seq 0 (length Γ)) t) _).
  intros t IH Γ A pasted typed free support raw original.
  destruct free as [x|C B s free_context free_type free_args].
  - rewrite action_var. exists (map (oriented sym) raw). split; [now apply PastingOrientedAnnotations.orient_variable_value|reflexivity].
  - destruct (TypedAssignedValues.coherence_annotation _ _ _ _ _ _ typed)
      as (_ & annotation & _ & substitution).
    destruct (typed_operation_free_assigned_value Σ Γ (coh C B s) A checked pasted typed
      (free_coh C B s free_context free_type free_args)) as (certified & value & _).
    inversion value as [|C' B' s' st rho v z width contracted witness assignment args]. subst.
    pose proof (argument_support C B s support) as args_supported.
    pose proof (endpoint_support C B s st free_context free_type contracted support) as endpoint_supported.
    assert (endpoint_transport : match sub_ty (kappa st) B with
      | cell _ _ _ t u =>
          oriented_endpoint_values sym f (now C st) (rest st) t /\
          oriented_endpoint_values sym f (now C st) (rest st) u
      | _ => True
      end).
    { destruct B as [|Xs Y|k g B t u]; [exact I|exact I|].
      destruct endpoint_supported as [supports_t supports_u].
      destruct (typed_cell_endpoints Σ C k g B t u annotation) as [typed_t typed_u].
      inversion free_type as [| |? ? ? ? ? _ free_t free_u]; subst.
      destruct (TypedAssignedValues.lower_coherence_endpoints C st k g B t u s contracted)
        as [lower_t lower_u].
      assert (transport : forall e, derivable Σ (j_tm C e B) -> operation_free e ->
        supported (sub (kappa st) e) -> TypedAssignedValues.lower_term (sub (kappa st) e) (coh C (cell k g B t u) s) ->
        oriented_endpoint_values sym f (now C st) (rest st) (sub (kappa st) e)).
      { intros e typed_e free_e support_e rank.
        pose proof (operation_free_contraction_image C st e free_context contracted free_e) as raw_free.
        exact (orient_contracted_endpoint_with sym f supported Σ C st e B action_renaming
          action_complete checked contracted typed_e raw_free
          (fun names => compact_supported names _ raw_free support_e)
          (fun u Γ A lower => IH u (lower _ rank) Γ A)). }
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
    assert (values : forall c, c < length C ->
      oriented_endpoint_values sym f (tyat Γ) (seq 0 (length Γ)) (nth c s (var 0))).
    { intros c bounded.
      assert (within : c < length s) by now rewrite width.
      destruct (nth_error C c) as [D|] eqn:found; [|now apply nth_error_Some in bounded].
      specialize (IH (at_ s c) (TypedAssignedValues.lower_argument C B s c within)
        Γ _ pasted (argument_types c D found)
        (TypedPlanarMapValues.typed_free_argument _ _ _ _ _ substitution free_args bounded)).
      assert (arg_supported : supported (at_ s c)).
      { apply (Logic.proj1 (Forall_forall _ _) args_supported), nth_In. exact within. }
      unfold at_ in IH, arg_supported.
      rewrite (nth_indep _ (var (c - length s)) (var 0)) in IH, arg_supported by exact within.
      exact (IH arg_supported). }
    eapply coherence_value;
      [exact typed|exact pasted|exact annotation|exact substitution|exact width|exact free_context|exact free_type|
       exact free_args|exact support|exact contracted|exact witness|exact assignment| |exact bound|
       exact endpoint_transport|exact values|exact original].
    intros c present. exact (assigned_value_is_value _ _ _ _ (args c present)).
Qed.

Theorem orient_object_equality_nested_typed_value sym Σ :
  definitions_ok Σ -> forall t Γ A,
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t -> object_equality_templates t ->
  orient_endpoint_values sym (tyat Γ) (seq 0 (length Γ)) t.
Proof.
  intros checked. eapply (orient_nested_typed_value_with sym (orient_free_tm sym) object_equality_templates Σ);
    [reflexivity|apply PastingOrientedContractions.orient_free_term_renaming|apply orient_value_arguments_complete| | | | |exact checked].
  - intros names t free supported. apply object_equality_term_substitution; [|exact free|exact supported].
    intros x. unfold compact_name. destruct (surviving_name_index x names); exact I.
  - intros C B s support. apply object_equality_coherence_parts in support as (_ & _ & _ & args).
    exact args.
  - intros C B s st free_context free_type contracted support.
    apply object_equality_coherence_parts in support as (declarations & context_supported & type_supported & _).
    pose proof (object_equality_contraction_substitutions C st
      free_context context_supported declarations (Logic.proj1 contracted)) as images.
    destruct B as [|Xs Y|k g B t u]; [exact I|exact I|].
    destruct type_supported as (_ & left & right).
    inversion free_type as [| |? ? ? ? ? _ free_t free_u]; subst.
    split; apply object_equality_term_substitution;
      [intros i; exact (Logic.proj2 (images i))|exact free_t|exact left|
       intros i; exact (Logic.proj2 (images i))|exact free_u|exact right].
  - intros Γ C B s st rho v z A typed pasted annotation substitution width free_context free_type free_args
      support contracted witness assignment args bound endpoints values raw original.
    apply object_equality_coherence_parts in support as (declarations & _).
    destruct (orient_object_contracted_coherence_value sym _ _ _ _ _ _ _ _ _
      width free_context free_type declarations contracted witness assignment bound endpoints)
      as (w & evaluated & same).
    { intros c present. exact (values c (contracts_rest_in_range _ _ (Logic.proj1 contracted) c present) _ (args c present)). }
    exists w. split; [exact evaluated|].
    transitivity (map (oriented sym) (flat_map (image v) z)); [|exact same].
    apply Permutation_map.
    eapply typed_operation_free_value_unique; [|exact typed|now constructor|exact original|].
    + assumption.
    + eapply value_coh; [exact contracted|exact witness|exact args].
Qed.
