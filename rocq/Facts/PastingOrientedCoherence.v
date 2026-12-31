(* Transport certified and typed coherence values through orientations. *)
From CaTTExp.Kernel Require Import Coherence Rules.
From CaTTExp.Facts Require Import CoherenceDomain CompleteSubstitution ContractionChecks ContractionIdentity
  PastingDuality PastingDualityGenerators PastingDualityUniqueness PastingOrientedAnnotations
  PastingOrientedContractions PastingVariableAnnotations PlanarAssignments Presupposition ReflexivityDirected
  RenamingSyntax Substitution SubstitutionInduction TypedAssignedValues TypedOperationFreeValues TypedPlanarMapValues
  TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Local Abbreviation oriented := orient_generator.
Local Abbreviation lookup := orient_lookup.

Local Lemma value_equal_lookup_on_names D E names :
  (forall c, In c names -> E c = D c) ->
  forall t z, value_of D names t z -> value_of E names t z.
Proof.
  intros agrees t z raw.
  induction raw as
    [D names x present object|D names c xs y present inputs output base directed|
      D names C B s st z v contracted faces args IH].
  - constructor; [exact present|now rewrite agrees].
  - apply (value_var E names c xs y); try assumption; now rewrite agrees.
  - eapply value_coh; [exact contracted|exact faces|]. intros x present. now apply IH.
Qed.

Local Lemma unique_under_iff P Q z :
  (forall w, P w <-> Q w) -> exactly_one P z -> exactly_one Q z.
Proof.
  intros agrees [found unique]. split; [now apply agrees|].
  intros w other. apply unique. now apply agrees.
Qed.

Local Lemma the_cell_equal_lookup_on_names D E names :
  (forall c, In c names -> E c = D c) ->
  forall A z, the_cell D names A z -> the_cell E names A z.
Proof.
  intros agrees A z typed. destruct typed as
    [D names xs y z unique|D names g B t u xs y a b z base left right unique|
      D names g B t u a b left right same].
  - apply Coherence.one_map. eapply unique_under_iff; [|exact unique].
    intro w. split; [now apply PastingDualityUniqueness.identical_map_lookup|].
    apply PastingDualityUniqueness.identical_map_lookup. intros c present. symmetry. now apply agrees.
  - apply (Coherence.one_cell E names g B t u xs y a b); try assumption.
    + now apply (value_equal_lookup_on_names D E names).
    + now apply (value_equal_lookup_on_names D E names).
    + eapply unique_under_iff; [|exact unique].
      intro w. split; [now apply PastingDualityUniqueness.identical_cell_lookup|].
      apply PastingDualityUniqueness.identical_cell_lookup. intros c present. symmetry. now apply agrees.
  - eapply Coherence.one_eq; [| |exact same];
      now apply (value_equal_lookup_on_names D E names).
Qed.

Theorem orient_object_contracted_coherence_value sym D names C B s st rho v z :
  length s = length C ->
  Forall operation_free_ty C -> operation_free_ty B ->
  Forall object_equality_declaration C ->
  ct C st ->
  the_cell (now C st) (rest st) (sub_ty (kappa st) B) z ->
  generator_image_assignment (now C st) (rest st) D names rho v ->
  (match sub_ty (kappa st) B with
   | cell To g A _ _ => g <= declaration_arity A
   | _ => True
   end) ->
  (match sub_ty (kappa st) B with
   | cell _ _ _ t u =>
       orient_endpoint_values sym (now C st) (rest st) t /\
       orient_endpoint_values sym (now C st) (rest st) u
   | _ => True
   end) ->
  (forall c, In c (rest st) -> exists w,
    value_of (orient_lookup sym D) names
      (orient_free_tm sym (nth c s (var 0))) w /\
    Permutation (map (orient_generator sym) (v c)) w) ->
  exists w, value_of (orient_lookup sym D) names (orient_free_tm sym (coh C B s)) w /\
    Permutation (map (orient_generator sym) (flat_map (image v) z)) w.
Proof.
  intros width free_context free_type object_equalities contracted faces assigned bound endpoints values.
  destruct (orient_object_contraction_pasting sym C st free_context object_equalities contracted)
    as (st' & contracted' & state).
  pose proof (Logic.proj1 state) as same_names.
  pose proof (orient_coherence_annotation sym _ _ _ _
    (Logic.proj2 contracted) bound endpoints faces) as reflected.
  assert (lookup' : forall c, In c (rest st) ->
    now (map (orient_free_ty sym) C) st' c = orient_lookup sym (now C st) c).
  { intros c present.
    rewrite (PastingOrientedContractions.oriented_current_type sym C st st' c free_context state).
    apply PastingOrientedContractions.orient_variable_annotation.
    now apply (pasting_lookup_variable_annotations _ _ (Logic.proj2 contracted)). }
  apply (the_cell_equal_lookup_on_names _ _ _ lookup') in reflected.
  rewrite orient_free_type_substitution in reflected by exact free_type.
  replace (sub_ty (fun x => orient_free_tm sym (kappa st x)) (orient_free_ty sym B))
    with (sub_ty (kappa st') (orient_free_ty sym B)) in reflected.
  2:{ apply sub_ty_ext. exact (Logic.proj2 state). }
  destruct (choose_on_names [] _ _ values) as (w & chosen).
  exists (flat_map (image w) (map (orient_generator sym) z)). split.
  - cbn [orient_free_tm]. eapply value_coh; [exact contracted'|now rewrite same_names|].
    intros c present. rewrite same_names in present.
    assert (within : c < length s).
    { rewrite width. exact (contracts_rest_in_range _ _ (Logic.proj1 contracted) c present). }
    rewrite (nth_indep _ (var 0) (orient_free_tm sym (var 0))) by now rewrite length_map.
    rewrite map_nth. exact (Logic.proj1 (chosen c present)).
  - transitivity (flat_map (image (fun c => map (orient_generator sym) (v c))) (map (orient_generator sym) z)).
    + symmetry.
      destruct (ValueImageSubstitution.the_cell_piece_chain _ _ _ _ faces) as (xs & y & shapes).
      exact (PastingOrientedAnnotations.orient_assigned_image sym _ _ _ _ _ _ _ _ _ assigned shapes).
    + eapply image_chain_permutation; [|reflexivity|].
      * exact (Logic.proj2 values_supported _ _ _ _ reflected).
      * intros c present. exact (Logic.proj2 (chosen c present)).
Qed.


Local Lemma equality_free_object_equalities C :
  Forall (fun A => ~ is_eq A) C -> Forall object_equality_declaration C.
Proof.
  apply Forall_impl. intros [|Xs Y|[|] g B t u] valid; try exact I.
  exfalso. now apply valid.
Qed.

Fixpoint equality_free_variable_templates t : Prop :=
  match t with
  | var _ => True
  | coh C B args =>
      Forall (fun A => ~ is_eq A) C /\ variable_annotation B /\
      (fix all terms :=
        match terms with
        | [] => True
        | term :: rest => equality_free_variable_templates term /\ all rest
        end) args
  | _ => False
  end.

Local Lemma equality_free_variable_arguments C B s :
  equality_free_variable_templates (coh C B s) ->
  Forall (fun A => ~ is_eq A) C /\ variable_annotation B /\
    Forall equality_free_variable_templates s.
Proof.
  intros (context & annotation & args). split; [exact context|]. split; [exact annotation|].
  induction s as [|arg rest IH]; [constructor|]. destruct args as [head tail].
  now constructor; [exact head|apply IH].
Qed.

Theorem orient_equality_free_variable_assigned_value sym D names t z :
  assigned_value_of D names t z ->
  equality_free_variable_templates t ->
  exists w, value_of (lookup sym D) names (orient_free_tm sym t) w /\
    Permutation (map (oriented sym) z) w.
Proof.
  induction 1 as [x z raw|C B s st rho v z width contracted faces assignment args IH].
  - intros _. exists (map (oriented sym) z). split; [|reflexivity].
    now apply PastingOrientedAnnotations.orient_variable_value.
  - intros supported. apply equality_free_variable_arguments in supported as
      (without_eq & annotation & arguments).
    pose proof contracted as original_contract.
    apply (equality_free_contraction C st without_eq) in contracted as [-> pasted].
    assert (free_context : Forall operation_free_ty C).
    { eapply Forall_impl; [exact variable_annotation_operation_free|].
      now apply pasting_context_variable_annotations. }
    eapply orient_object_contracted_coherence_value;
      [exact width|exact free_context|now apply variable_annotation_operation_free|
       now apply equality_free_object_equalities|exact original_contract|
       exact faces|exact assignment| | |].
    + cbn [kappa]. rewrite sub_ty_identity by (intros i; reflexivity).
      destruct B as [|Xs Y|[|] g B t u]; try exact I.
      destruct t, u; try contradiction. exact (Logic.proj1 annotation).
    + cbn [kappa]. rewrite sub_ty_identity by (intros i; reflexivity).
      destruct B as [|Xs Y|k g B t u]; [exact I|exact I|].
      destruct t, u; try contradiction.
      split; intros a original; exists (map (oriented sym) a); split; [|reflexivity| |reflexivity];
        now apply PastingOrientedAnnotations.orient_variable_value.
    + intros c present. apply IH; [exact present|].
      eapply Forall_forall; [exact arguments|apply nth_In].
      rewrite width. apply in_seq in present. lia.
Qed.

Fixpoint equality_free_nested_templates t : Prop :=
  match t with
  | var _ => True
  | coh C B args =>
      Forall (fun A => ~ is_eq A) C /\ equality_free_nested_annotations B /\
      (fix all terms :=
        match terms with
        | [] => True
        | term :: rest => equality_free_nested_templates term /\ all rest
        end) args
  | _ => False
  end
with equality_free_nested_annotations A : Prop :=
  match A with
  | star => True
  | maps xs y => equality_free_nested_templates y /\
      (fix all terms :=
        match terms with
        | [] => True
        | term :: rest => equality_free_nested_templates term /\ all rest
        end) xs
  | cell _ _ B t u =>
      equality_free_nested_annotations B /\
      equality_free_nested_templates t /\ equality_free_nested_templates u
  end.

Local Lemma equality_free_nested_arguments C B s :
  equality_free_nested_templates (coh C B s) ->
  Forall (fun A => ~ is_eq A) C /\ equality_free_nested_annotations B /\
    Forall equality_free_nested_templates s.
Proof.
  intros (context & annotation & args). split; [exact context|]. split; [exact annotation|].
  induction s as [|arg rest IH]; [constructor|]. destruct args as [head tail].
  now constructor; [exact head|apply IH].
Qed.

Local Lemma orient_initial_endpoint_values sym C t :
  orient_endpoint_values sym (tyat C) (seq 0 (length C)) t ->
  orient_endpoint_values sym (now C (State var (seq 0 (length C)))) (seq 0 (length C)) t.
Proof.
  intros transport a original.
  apply (value_equal_lookup_on_names _ (tyat C)) in original.
  2:{ intros c _. symmetry. apply ContractionIdentity.initial_lookup. }
  destruct (transport a original) as (w & oriented_value & same).
  exists w. split; [|exact same].
  eapply value_equal_lookup_on_names; [|exact oriented_value].
  intros c _. unfold orient_lookup. now rewrite ContractionIdentity.initial_lookup.
Qed.

Theorem orient_equality_free_nested_typed_value sym Σ :
  definitions_ok Σ -> forall t Γ A,
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t -> equality_free_nested_templates t ->
  orient_endpoint_values sym (tyat Γ) (seq 0 (length Γ)) t.
Proof.
  intros checked. refine (well_founded_induction TypedAssignedValues.lower_term_wf
    (fun t => forall Γ A, pasting (tyat Γ) (seq 0 (length Γ)) ->
      derivable Σ (j_tm Γ t A) -> operation_free t -> equality_free_nested_templates t ->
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
    apply equality_free_nested_arguments in supported as (without_eq & type_supported & args_supported).
    pose proof contracted as original_contract.
    apply (equality_free_contraction C st without_eq) in contracted as [-> diagram].
    set (names := seq 0 (length C)) in *.
    assert (endpoint_transport : match B with
      | cell _ _ _ t u => orient_endpoint_values sym (tyat C) names t /\
          orient_endpoint_values sym (tyat C) names u
      | _ => True
      end).
    { destruct B as [|Xs Y|k g B t u]; [exact I|exact I|].
      destruct type_supported as (_ & supports_t & supports_u).
      destruct (typed_cell_endpoints Σ C k g B t u annotation) as [typed_t typed_u].
      inversion free_type as [| |? ? ? ? ? _ free_t free_u]; subst.
      assert (identity_contract : ct C (State var names)).
      { apply (equality_free_contraction C _ without_eq). now split. }
      destruct (TypedAssignedValues.lower_coherence_endpoints C (State var names) k g B t u s identity_contract)
        as [lower_t lower_u].
      cbn [kappa] in lower_t, lower_u.
      rewrite sub_tm_identity in lower_t, lower_u by (intros i; reflexivity).
      split; [exact (IH t lower_t C B diagram typed_t free_t supports_t)|
        exact (IH u lower_u C B diagram typed_u free_u supports_u)]. }
    assert (bound : match B with | cell To g A _ _ => g <= declaration_arity A | _ => True end).
    { destruct B as [|Xs Y|[|] g B t u]; try exact I.
      now apply (reflexivity_view_gap_bound Σ C To g B t u). }
    destruct (complete_substitution_action Σ C Γ s substitution) as (_ & _ & images).
    assert (values : forall c, In c names -> exists w,
      value_of (lookup sym (tyat Γ)) (seq 0 (length Γ))
        (orient_free_tm sym (nth c s (var 0))) w /\
      Permutation (map (oriented sym) (v c)) w).
    { intros c present. assert (bounded : c < length C) by (apply in_seq in present; lia).
      assert (within : c < length s) by now rewrite width.
      destruct (nth_error C c) as [D|] eqn:found; [|now apply nth_error_Some in bounded].
      specialize (IH (at_ s c) (TypedAssignedValues.lower_argument C B s c within) Γ _ pasted (images c D found)
        (TypedPlanarMapValues.typed_free_argument _ _ _ _ _ substitution free_args bounded)).
      assert (arg_supported : equality_free_nested_templates (at_ s c)).
      { apply (Logic.proj1 (Forall_forall _ _) args_supported), nth_In. exact within. }
      unfold at_ in IH, arg_supported.
      rewrite (nth_indep _ (var (c - length s)) (var 0)) in IH, arg_supported by exact within.
      exact (IH arg_supported _ (assigned_value_is_value _ _ _ _ (args c present))). }
    assert (bound' : match sub_ty (kappa (State var names)) B with
      | cell To g Q _ _ => g <= declaration_arity Q
      | _ => True
      end).
    { cbn [kappa]. now rewrite sub_ty_identity by (intros i; reflexivity). }
    assert (endpoint_transport' : match sub_ty (kappa (State var names)) B with
      | cell _ _ _ t u => orient_endpoint_values sym (now C (State var names)) names t /\
          orient_endpoint_values sym (now C (State var names)) names u
      | _ => True
      end).
    { cbn [kappa]. rewrite sub_ty_identity by (intros i; reflexivity).
      destruct B; try exact I. destruct endpoint_transport as [left right].
      split; now apply orient_initial_endpoint_values. }
    destruct (orient_object_contracted_coherence_value sym _ _ _ _ _ _ _ _ _
      width free_context free_type (equality_free_object_equalities _ without_eq)
      original_contract witness assignment bound' endpoint_transport' values)
      as (w & oriented_value & same').
    exists w. split; [exact oriented_value|].
    transitivity (map (oriented sym) (flat_map (image v) z)); [now apply Permutation_map|exact same'].
Qed.
