(* Transport certified and typed coherence values through orientations. *)
From CaTTExp.Kernel Require Import Coherence Rules.
From CaTTExp.Facts Require Import ContractionIdentity PastingDuality PastingDualityGenerators
  PastingOrientedAnnotations PastingOrientedContractions PastingOrientedTypedValues PastingVariableAnnotations
  PlanarAssignments Presupposition RenamingInduction Substitution.
Import ListNotations.

Local Abbreviation oriented := orient_generator.
Local Abbreviation lookup := orient_lookup.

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

Local Lemma variable_annotation_object_template A :
  variable_annotation A -> object_equality_annotations A.
Proof.
  induction A as [|xs y|k g B IH t u]; [tauto| |].
  - intros (names & output & -> & ->). cbn [object_equality_annotations object_equality_templates].
    induction names; cbn [map fold_right]; tauto.
  - destruct t, u; try contradiction. intros [_ annotated].
    cbn [object_equality_annotations object_equality_templates]. now repeat split; apply IH.
Qed.

Local Definition equality_free_template_conversion J :=
  match J with
  | j_tm _ t _ => equality_free_nested_templates t -> object_equality_templates t
  | j_ty _ A => equality_free_nested_annotations A -> object_equality_annotations A
  | j_args _ s _ | j_sub _ s _ =>
      Forall equality_free_nested_templates s -> Forall object_equality_templates s
  | _ => True
  end.

Local Lemma typed_equality_free_object_templates Σ Γ t A :
  derivable Σ (j_tm Γ t A) -> equality_free_nested_templates t -> object_equality_templates t.
Proof.
  change (derivable Σ (j_tm Γ t A) -> equality_free_template_conversion (j_tm Γ t A)).
  apply (derivable_induction Σ equality_free_template_conversion).
  intros J ps row typed IH.
  destruct row as [| | |Δ xs y|Δ k g B l r| |Δ s C arg B| |Δ u B qs row| |];
    cbn [equality_free_template_conversion equality_free_nested_annotations object_equality_annotations] in *;
    try solve [exact I | tauto].
  - intros [output children]. split.
    + exact (Forall_inv (Forall_inv_tail IH) output).
    + apply PastingOrientedTypedValues.fold_conjunction_forall, Forall_forall.
      intros x inside.
      pose proof (Forall_inv_tail (Forall_inv_tail IH)) as tails.
      specialize (Logic.proj1 (Forall_forall _ _) tails (j_tm Δ x star)
        (in_map (fun t => j_tm Δ t star) xs x inside)) as pointwise.
      apply pointwise.
      change (fold_right (fun t rest => equality_free_nested_templates t /\ rest) True xs) in children.
      apply PastingOrientedTypedValues.fold_conjunction_forall in children.
      exact (Logic.proj1 (Forall_forall _ _) children x inside).
  - intros (base & left & right). split; [exact (Forall_inv IH base)|].
    split; [exact (Forall_inv (Forall_inv_tail IH) left)|].
    exact (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) right).
  - intros _. constructor.
  - intros args. constructor.
    + exact (Forall_inv (Forall_inv_tail IH) (Forall_inv args)).
    + exact (Forall_inv IH (Forall_inv_tail args)).
  - exact (Forall_inv (Forall_inv_tail IH)).
  - intros supported. destruct u as [x|C H s| | | | | | | |]; try contradiction; [exact I|].
    apply rule_tm_iff in row. cbn [rule_tm] in row. injection row as <- <-.
    apply equality_free_nested_arguments in supported as (without_eq & type_supported & args).
    pose proof (derivable_side_holds Σ _ (Forall_inv (Forall_inv_tail typed))) as coherent_term.
    destruct coherent_term as (_ & _ & _ & st & contraction & _).
    apply (equality_free_contraction C st without_eq) in contraction as [_ pasted].
    cbn [object_equality_templates]. rewrite !PastingOrientedTypedValues.fold_conjunction_forall.
    split; [now apply equality_free_object_equalities|].
    split.
    + eapply Forall_impl; [exact variable_annotation_object_template|].
      now apply pasting_context_variable_annotations.
    + split; [exact (Forall_inv IH type_supported)|].
      exact (Forall_inv (Forall_inv_tail (Forall_inv_tail IH)) args).
Qed.

Theorem orient_equality_free_nested_typed_value sym Σ :
  definitions_ok Σ -> forall t Γ A,
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t -> equality_free_nested_templates t ->
  orient_endpoint_values sym (tyat Γ) (seq 0 (length Γ)) t.
Proof.
  intros checked t Γ A pasted typed free supported.
  apply (orient_object_equality_nested_typed_value sym Σ checked t Γ A pasted typed free).
  exact (typed_equality_free_object_templates Σ Γ t A typed supported).
Qed.
