(* Kernel values of typed operation-free terms agree up to permutation. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import CompactContext Rules.
From CaTTExp.Facts Require Import CoherenceDomain ContractionChecks ContractionRank ContractionTypedAgreement ContractionValueExistence
  FiniteSubstitution PlanarMapSubstitution Presupposition SimultaneousWhiskLookup
  Substitution SubstitutionJudgment TypedObjectEqualities TypingScope.
Import ListNotations.

Inductive formed_coherence_terms (Σ : list opaque) : tm -> Prop :=
| formed_value_var x : formed_coherence_terms Σ (var x)
| formed_value_coh Θ B s : derivable Σ (j_ty Θ B) -> coherent Θ B ->
    length s = length Θ ->
    Forall (formed_coherence_terms Σ) s -> formed_coherence_terms Σ (coh Θ B s).

Local Lemma typed_operation_free_annotations_under_substitution Σ Γ t A :
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  forall f, (forall x, x < length Γ -> formed_coherence_terms Σ (f x)) ->
  formed_coherence_terms Σ (sub f t).
Proof.
  refine (typed_operation_free_induction Σ
    (fun Γ t _ => forall f, (forall x, x < length Γ -> formed_coherence_terms Σ (f x)) ->
      formed_coherence_terms Σ (sub f t)) _ _ Γ t A).
  - intros Δ x bound f images. now apply images.
  - intros Δ Θ B s formed coherent_term substitution _ IH f images.
    change (formed_coherence_terms Σ (coh Θ B (map (sub f) s))).
    pose proof (substitution_length Σ Δ s Θ substitution) as width.
    constructor; try assumption; [now rewrite length_map|].
    apply Forall_map, Forall_forall. intros t' present.
    apply In_nth_error in present as (x & found).
    assert (within : x < length Θ) by (rewrite <- width; apply nth_error_Some; now rewrite found).
    destruct (nth_error Θ x) as [D|] eqn:declared; [|now apply nth_error_Some in within].
    assert (argument : at_ s x = t') by (unfold at_; now apply nth_error_nth).
    rewrite <- argument. exact (IH x D declared f images).
Qed.

Local Lemma typed_contracted_term_annotations Σ D st t A :
  definitions_ok Σ -> ct D st -> derivable Σ (j_tm D t A) ->
  operation_free (sub (kappa st) t) ->
  formed_coherence_terms Σ (sub (kappa st) t).
Proof.
  intros checked contracted typed free.
  destruct (typed_contracted_term_presentation Σ D st t A checked contracted typed)
    as (names & B & _ & typed_image & recovered).
  assert (compact_free : operation_free (sub (compact_name names) (sub (kappa st) t))).
  { apply ContractionValueExistence.operation_free_term_substitution; [|exact free].
    intro x. unfold compact_name. destruct (surviving_name_index x names); constructor. }
  rewrite <- recovered.
  eapply typed_operation_free_annotations_under_substitution; [exact typed_image|exact compact_free|].
  intros; constructor.
Qed.

Local Lemma typed_contraction_annotation_images Σ D st :
  definitions_ok Σ -> derivable Σ (j_ctx D) ->
  Forall operation_free_ty D -> ct D st ->
  forall x, x < length D -> formed_coherence_terms Σ (kappa st x).
Proof.
  intros checked formed free_context contracted x bound.
  change (formed_coherence_terms Σ (sub (kappa st) (var x))).
  apply (typed_contracted_term_annotations Σ D st (var x) (tyat D x) checked contracted).
  - destruct (nth_error D x) as [A|] eqn:declared; [|now apply nth_error_Some in bound].
    eapply derive; [apply r_tm|exact (Forall_cons _ formed (Forall_nil _))].
    cbn [rule_tm]. unfold tyat. now rewrite declared.
  - exact (operation_free_contraction_image D st (var x) free_context contracted (free_var x)).
Qed.

Local Definition formed_coherence_endpoints Σ A :=
  match A with
  | cell _ _ _ t u => formed_coherence_terms Σ t /\ formed_coherence_terms Σ u
  | _ => True
  end.

Local Lemma contracted_coherence_endpoints_formed Σ Θ B st :
  definitions_ok Σ -> derivable Σ (j_ty Θ B) -> coherent Θ B ->
  ct Θ st -> formed_coherence_endpoints Σ (sub_ty (kappa st) B).
Proof.
  intros checked typed (_ & free_context & free_type & _) contracted.
  destruct B as [|Xs Z|k g A t u]; try exact I.
  pose proof (type_context Σ Θ _ typed) as formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ typed) as [left right].
  inversion free_type as [| |? ? ? ? ? _ free_left free_right]; subst.
  split; eapply typed_operation_free_annotations_under_substitution;
    [exact left|exact free_left| |exact right|exact free_right|];
    now apply typed_contraction_annotation_images.
Qed.

Local Lemma contracted_types_agree Σ Θ B st st' :
  definitions_ok Σ -> derivable Σ (j_ty Θ B) ->
  ct Θ st -> ct Θ st' ->
  rest st = rest st' /\ sub_ty (kappa st) B = sub_ty (kappa st') B /\
  (forall x, now Θ st x = now Θ st' x).
Proof.
  intros checked typed contracted other.
  destruct (well_formed_contractions_agree Σ Θ st st' checked
    (type_context Σ Θ B typed) contracted other) as [names images].
  split; [exact names|]. split.
  - apply (sub_ty_agree _ (length Θ)).
    + exact (Logic.proj2 (checked_type_scope Σ checked Θ B typed)).
    + exact images.
  - intros x. unfold now. apply (sub_ty_agree _ (length Θ)); [|exact images].
    apply tyat_scoped. exact (checked_context_scope Σ checked Θ (type_context Σ Θ B typed)).
Qed.

Local Theorem formed_kernel_values_unique Σ :
  definitions_ok Σ ->
  (forall D xs t z, value_of D xs t z -> formed_coherence_terms Σ t ->
    forall z', value_of D xs t z' -> Permutation z z') /\
  (forall D xs B z, the_cell D xs B z -> formed_coherence_endpoints Σ B ->
    forall z', the_cell D xs B z' -> Permutation z z').
Proof.
  intros checked. apply value_the_cell_ind.
  - intros D xs X declared object _ z' other. inversion other; subst; [reflexivity|].
    match goal with directed : all_to (D X) |- _ => now rewrite object in directed end.
  - intros D xs c Xs Y declared inputs output base directed _ z' other.
    inversion other; subst.
    + match goal with object : D c = star |- _ => now rewrite object in directed end.
    + match goal with
      | other_base : base_of (view (D c)) = Some (map var ?Xs', var ?Y') |- _ =>
          rewrite base in other_base; injection other_base as inputs_same _;
          apply PlanarMapSubstitution.map_var_names_injective in inputs_same; now subst Xs'
      end.
  - intros D xs Θ B s st z v contracted witness IH_witness args IH_args formed z' other.
    inversion formed as [|? ? ? typed coherent_term width formed_args]; subst.
    inversion other as [| |? ? ? ? ? st' w v' contraction' witness' args']; subst.
    destruct (contracted_types_agree Σ Θ B st st' checked typed contracted contraction') as (names & type & lookup).
    assert (consistent : Permutation z w).
    { apply IH_witness.
      - exact (contracted_coherence_endpoints_formed Σ Θ B st checked typed coherent_term contracted).
      - rewrite names, type.
        eapply the_cell_equal_lookup; [intros x; symmetry; apply lookup|exact witness']. }
    eapply image_chain_permutation; [exact (contracted_cells_supported Θ st B z witness)|exact consistent|].
    intros x present. assert (bound : x < length s).
    { rewrite width. exact (contracts_rest_in_range Θ st (Logic.proj1 contracted) x present). }
    apply IH_args; [exact present| |apply args'; now rewrite <- names].
    rewrite Forall_forall in formed_args. apply formed_args, nth_In, bound.
  - intros D xs Xs Z z [formed unique] _ z' other.
    inversion other; subst.
    match goal with same : map var _ = map var _ |- _ =>
      apply PlanarMapSubstitution.map_var_names_injective in same; subst
    end.
    apply unique. match goal with one : exactly_one _ z' |- _ => exact (Logic.proj1 one) end.
  - intros D xs g A t u Xs Z a b z base left IH_left right IH_right one [formed_left formed_right] z' other.
    inversion other; subst.
    match goal with
    | base' : base_of (view A) = Some (map var ?Xs', var ?Z') |- _ =>
      rewrite base in base'; injection base' as same_inputs same_output;
      apply PlanarMapSubstitution.map_var_names_injective in same_inputs; subst Xs' Z'
    end.
    match goal with
    | left' : value_of D xs t ?a', right' : value_of D xs u ?b',
      witness' : exactly_one (is_cell D xs g Xs Z _ ?a' ?b') z' |- _ =>
      exact (Logic.proj2 (exactly_one_cell_permute_endpoints _ _ _ _ _ _ _ _ _ _ _
        (IH_left formed_left _ left') (IH_right formed_right _ right') one) z' (Logic.proj1 witness'))
    end.
  - intros D xs g A t u a b left IH_left right IH_right equal _ z' other.
    inversion other; reflexivity.
Qed.

Theorem typed_operation_free_value_unique Σ Γ t A D xs z z' :
  definitions_ok Σ -> derivable Σ (j_tm Γ t A) -> operation_free t ->
  value_of D xs t z -> value_of D xs t z' -> Permutation z z'.
Proof.
  intros checked typed free value other.
  apply (Logic.proj1 (formed_kernel_values_unique Σ checked) D xs t z value); [|exact other].
  rewrite <- (sub_tm_identity t var (fun x => eq_refl)).
  eapply typed_operation_free_annotations_under_substitution; [exact typed|exact free|].
  intros; constructor.
Qed.

Theorem typed_coherence_witnesses_agree Σ Θ B st st' z z' :
  definitions_ok Σ -> derivable Σ (j_ty Θ B) -> coherent Θ B ->
  ct Θ st -> ct Θ st' ->
  the_cell (now Θ st) (rest st) (sub_ty (kappa st) B) z ->
  the_cell (now Θ st') (rest st') (sub_ty (kappa st') B) z' ->
  Permutation z z'.
Proof.
  intros checked typed coherent_term first second witness other.
  destruct (contracted_types_agree Σ Θ B st st' checked typed first second)
    as (names & type & lookup).
  eapply (Logic.proj2 (formed_kernel_values_unique Σ checked)); [exact witness| |].
  - exact (contracted_coherence_endpoints_formed Σ Θ B st checked typed coherent_term first).
  - rewrite names, type. eapply the_cell_equal_lookup; [intros x; symmetry; apply lookup|exact other].
Qed.

Theorem typed_contracted_operation_free_value_unique Σ Θ st t A z z' :
  definitions_ok Σ -> ct Θ st -> derivable Σ (j_tm Θ t A) ->
  operation_free (sub (kappa st) t) ->
  value_of (now Θ st) (rest st) (sub (kappa st) t) z ->
  value_of (now Θ st) (rest st) (sub (kappa st) t) z' ->
  Permutation z z'.
Proof.
  intros checked contracted typed free witness other.
  eapply (Logic.proj1 (formed_kernel_values_unique Σ checked)); [exact witness| |exact other].
  exact (typed_contracted_term_annotations Σ Θ st t A checked contracted typed free).
Qed.

Corollary typed_operation_free_contraction_value_unique Σ Θ st t A z z' :
  definitions_ok Σ -> Forall operation_free_ty Θ -> ct Θ st ->
  derivable Σ (j_tm Θ t A) -> operation_free t ->
  value_of (now Θ st) (rest st) (sub (kappa st) t) z ->
  value_of (now Θ st) (rest st) (sub (kappa st) t) z' ->
  Permutation z z'.
Proof.
  intros checked free_context contracted typed free witness other.
  eapply typed_contracted_operation_free_value_unique; try eassumption.
  exact (operation_free_contraction_image Θ st t free_context contracted free).
Qed.
