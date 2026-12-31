(* Transport coherence annotations and values through orientations. *)
From CaTTExp.Kernel Require Import Coherence CompactContext PastingDeclarations Rules.
From CaTTExp.Facts Require Import AssignedValueRenaming CoherenceDomain CoherenceValueRenaming
  ContractedAssignedValues ContractionChecks ContractionCompactPresentation ContractionIdentity
  ContractionValueExistence PastingDuality PastingDualityGenerators PastingDualityUniqueness
  PastingMirrorValues PastingOrientedContractions PastingVariableAnnotations PlanarAssignments Presupposition
  ReflexivityDirected RenamingInduction RenamingSyntax Substitution SubstitutionInduction TypedAssignedValues
  TypedOperationFreeValues TypedPlanarMapValues TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Local Abbreviation oriented := orient_generator.
Local Abbreviation lookup := orient_lookup.

Fixpoint map_annotation_terms (f : tm -> tm) A :=
  match A with
  | star => star
  | maps xs y => maps (map f xs) (f y)
  | cell k g B t u => cell k g (map_annotation_terms f B) (f t) (f u)
  end.

Local Lemma mapped_orient_cell sym f k g B t u :
  B <> star ->
  map_annotation_terms f (orient_declaration sym (cell k g B t u)) =
    cell k (orient_gap sym (declaration_arity B) g) (map_annotation_terms f (orient_declaration sym B))
      (if exchange_faces sym (levels B) then f u else f t)
      (if exchange_faces sym (levels B) then f t else f u).
Proof.
  intros nonobject. rewrite PastingDuality.orient_declaration_cell by exact nonobject.
  now destruct (exchange_faces sym (levels B)).
Qed.

Local Lemma map_fixed_names f xs :
  (forall n, f (var n) = var n) -> map f (map var xs) = map var xs.
Proof. intros fixed. induction xs; cbn [map]; [reflexivity|now rewrite fixed, IHxs]. Qed.

Local Lemma map_annotation_levels f B :
  levels (map_annotation_terms f B) = levels B.
Proof. induction B; cbn [map_annotation_terms levels]; congruence. Qed.

Local Lemma mapped_orient_base sym f B xs y :
  (forall n, f (var n) = var n) ->
  base_of (view B) = Some (map var xs, var y) ->
  base_of (view (map_annotation_terms f (orient_declaration sym B))) =
    Some (map var (orient_inputs sym xs), var y).
Proof.
  intros fixes. induction B as [|Xs Y|k g B IH t u]; [discriminate| |].
  - intros same. injection same as -> ->.
    cbn [orient_declaration map_annotation_terms view base_of].
    now rewrite PastingDualityGenerators.orient_inputs_maps, map_fixed_names, fixes.
  - intro base. change (base_of (view B) = Some (map var xs, var y)) in base.
    destruct B; [discriminate| |]; rewrite mapped_orient_cell by discriminate; now apply IH.
Qed.

Local Lemma orient_free_annotation sym A :
  orient_free_ty sym A = map_annotation_terms (orient_free_tm sym) (orient_declaration sym A).
Proof.
  induction A as [|xs y|k g A IH t u]; [reflexivity| |].
  - cbn [orient_free_ty orient_declaration map_annotation_terms].
    destruct sym; cbn [orient_inputs]; [reflexivity|now rewrite map_rev].
  - destruct A; [reflexivity| |]; rewrite mapped_orient_cell by discriminate;
      now rewrite <- IH.
Qed.

Definition oriented_endpoint_values sym f D names t :=
  forall a, value_of D names t a -> exists a',
  value_of (lookup sym D) names (f t) a' /\ Permutation (map (oriented sym) a) a'.

Definition orient_endpoint_values sym := oriented_endpoint_values sym (orient_free_tm sym).

Theorem orient_coherence_annotation_with sym f D names A z :
  (forall n, f (var n) = var n) ->
  pasting D names ->
  (match A with
   | cell To g B _ _ => g <= declaration_arity B
   | _ => True
   end) ->
  (match A with
   | cell _ _ _ t u => oriented_endpoint_values sym f D names t /\ oriented_endpoint_values sym f D names u
   | _ => True
   end) ->
  the_cell D names A z ->
  the_cell (lookup sym D) names (map_annotation_terms f (orient_declaration sym A)) (map (oriented sym) z).
Proof.
  intros fixes pasted bound endpoints typed. destruct typed as
    [D names xs y z unique | D names g B t u xs y a b z base left right unique |
     D names g B t u a b left right same].
  - cbn [orient_declaration map_annotation_terms].
    rewrite PastingDualityGenerators.orient_inputs_maps, map_fixed_names, fixes by exact fixes.
    apply Coherence.one_map. now apply orient_unique_map.
  - destruct endpoints as [lt rt].
    destruct (lt _ left) as (a' & left' & same_a).
    destruct (rt _ right) as (b' & right' & same_b).
    assert (nonobject : B <> star) by (intros ->; discriminate).
    assert (width : declaration_arity B = length xs).
    { unfold declaration_arity, inputs. now rewrite base, length_map. }
    assert (choice : orient_cell_endpoint sym (S (levels B)) a b =
      (if exchange_faces sym (levels B) then map (oriented sym) b else map (oriented sym) a)).
    { destruct sym; [reflexivity|].
      unfold orient_cell_endpoint, exchange_faces. rewrite Nat.even_succ. now destruct (Nat.odd (levels B)). }
    assert (other : orient_cell_endpoint sym (S (levels B)) b a =
      (if exchange_faces sym (levels B) then map (oriented sym) a else map (oriented sym) b)).
    { destruct sym; [reflexivity|].
      unfold orient_cell_endpoint, exchange_faces. rewrite Nat.even_succ. now destruct (Nat.odd (levels B)). }
    pose proof (orient_unique_cell sym _ _ g xs y (S (levels B)) a b z
      pasted ltac:(now rewrite <- width) unique) as reflected.
    rewrite choice, other in reflected.
    rewrite mapped_orient_cell, width by exact nonobject.
    pose proof (mapped_orient_base sym f B xs y fixes base) as base'.
    destruct (exchange_faces sym (levels B)); eapply Coherence.one_cell;
      [exact base'|exact right'|exact left'| |exact base'|exact left'|exact right'|];
      rewrite map_annotation_levels, PastingDualityGenerators.orient_declaration_levels;
      eapply exactly_one_cell_permute_endpoints; eassumption.
  - destruct endpoints as [lt rt].
    destruct (lt _ left) as (a' & left' & same_a).
    destruct (rt _ right) as (b' & right' & same_b).
    assert (same' : Permutation a' b').
    { transitivity (map (oriented sym) a); [now symmetry|].
      transitivity (map (oriented sym) b); [now apply Permutation_map|exact same_b]. }
    destruct B as [|xs y|k h C l r].
    + cbn [map_annotation_terms orient_declaration]. eapply Coherence.one_eq; eassumption.
    + rewrite mapped_orient_cell by discriminate.
      destruct (exchange_faces sym (levels (maps xs y))); eapply Coherence.one_eq; eauto using Permutation_sym.
    + rewrite mapped_orient_cell by discriminate.
      destruct (exchange_faces sym (levels (cell k h C l r))); eapply Coherence.one_eq; eauto using Permutation_sym.
Qed.

Theorem orient_coherence_annotation sym D names A z :
  pasting D names ->
  (match A with | cell To g B _ _ => g <= declaration_arity B | _ => True end) ->
  (match A with
   | cell _ _ _ t u => orient_endpoint_values sym D names t /\ orient_endpoint_values sym D names u
   | _ => True
   end) ->
  the_cell D names A z ->
  the_cell (lookup sym D) names (orient_free_ty sym A) (map (oriented sym) z).
Proof.
  rewrite orient_free_annotation. apply orient_coherence_annotation_with. reflexivity.
Qed.

Local Lemma orient_variable_value sym D names x a :
  value_of D names (var x) a ->
  value_of (lookup sym D) names (var x) (map (oriented sym) a).
Proof.
  destruct sym; [|apply mirror_variable_value].
  intros typed. inversion typed as [D' names' X member object|D' names' c xs y member inputs output base directed|]; subst.
  - apply value_ob; [exact member|unfold orient_lookup; now rewrite object].
  - rewrite PastingDualityUniqueness.map_pointwise_id by apply PastingDualityGenerators.total_dual_generator.
    apply (value_var (lookup TotalDual D) names x xs y); try assumption.
    + unfold orient_lookup. rewrite PastingDualityGenerators.orient_declaration_base, base. reflexivity.
    + unfold orient_lookup. now apply PastingDualityGenerators.orient_all_to.
Qed.

Local Lemma orient_assigned_image sym D names E target_names rho v z ins y :
  generator_image_assignment D names E target_names rho v ->
  Forall (fun G => piece D names G ins y) z ->
  Permutation (flat_map (image (fun c => map (oriented sym) (v c))) (map (oriented sym) z))
    (map (oriented sym) (flat_map (image v) z)).
Proof.
  destruct sym; intros assignment shapes.
  - rewrite !PastingDualityUniqueness.map_pointwise_id by apply PastingDualityGenerators.total_dual_generator.
    apply CoherenceDomain.flat_map_permutation_on. intros G present.
    eapply image_permutation with (names := names).
    + exact (Logic.proj1 (pieces_supported D names) G ins y
        (Logic.proj1 (Forall_forall _ _) shapes G present)).
    + intros c _. rewrite PastingDualityUniqueness.map_pointwise_id by apply PastingDualityGenerators.total_dual_generator.
      reflexivity.
  - exact (mirror_assigned_image D names E target_names rho v z ins y assignment shapes).
Qed.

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

Theorem orient_contracted_annotation_with sym (action : contraction_orientation sym) C B st st' z :
  Forall operation_free_ty C -> operation_free_ty B ->
  ct C st -> contraction_state_image action st st' ->
  the_cell (lookup sym (now C st)) (rest st)
    (contraction_type action (sub_ty (kappa st) B)) (map (oriented sym) z) ->
  the_cell (now (map (contraction_type action) C) st') (rest st')
    (sub_ty (kappa st') (contraction_type action B)) (map (oriented sym) z).
Proof.
  intros free_context free_type contracted state reflected.
  assert (lookup' : forall c, In c (rest st) ->
    now (map (contraction_type action) C) st' c = lookup sym (now C st) c).
  { intros c present.
    rewrite (contraction_action_lookup action C st st' c free_context state).
    apply contraction_variable_annotation.
    now apply (pasting_lookup_variable_annotations _ _ (Logic.proj2 contracted)). }
  apply (the_cell_equal_lookup_on_names _ _ _ lookup') in reflected.
  rewrite contraction_type_substitution in reflected by exact free_type.
  replace (sub_ty (fun x => contraction_term action (kappa st x)) (contraction_type action B))
    with (sub_ty (kappa st') (contraction_type action B)) in reflected.
  2:{ apply sub_ty_ext. exact (Logic.proj2 state). }
  now rewrite (Logic.proj1 state).

Qed.

Theorem orient_contracted_coherence_value_with sym (action : contraction_orientation sym)
  D names C B s st st' rho v z :
  length s = length C ->
  Forall operation_free_ty C -> operation_free_ty B ->
  ct C st ->
  ct (map (contraction_type action) C) st' -> contraction_state_image action st st' ->
  the_cell (now C st) (rest st) (sub_ty (kappa st) B) z ->
  the_cell (lookup sym (now C st)) (rest st) (contraction_type action (sub_ty (kappa st) B))
    (map (oriented sym) z) ->
  generator_image_assignment (now C st) (rest st) D names rho v ->
  (forall c, In c (rest st) -> exists w,
    value_of (lookup sym D) names (contraction_term action (nth c s (var 0))) w /\
    Permutation (map (oriented sym) (v c)) w) ->
  exists w, value_of (lookup sym D) names (coh (map (contraction_type action) C)
      (contraction_type action B) (map (contraction_term action) s)) w /\
    Permutation (map (oriented sym) (flat_map (image v) z)) w.
Proof.
  intros width free_context free_type contracted contracted' state faces reflected assigned values.
  pose proof (Logic.proj1 state) as same_names.
  pose proof (orient_contracted_annotation_with sym action C B st st' z
    free_context free_type contracted state reflected) as annotation.
  destruct (choose_on_names [] _ _ values) as (w & chosen).
  exists (flat_map (image w) (map (oriented sym) z)). split.
  - eapply value_coh; [exact contracted'|exact annotation|].
    intros c present. rewrite same_names in present.
    assert (within : c < length s).
    { rewrite width. exact (contracts_rest_in_range _ _ (Logic.proj1 contracted) c present). }
    rewrite (nth_indep _ (var 0) (contraction_term action (var 0))) by now rewrite length_map.
    rewrite map_nth. exact (Logic.proj1 (chosen c present)).
  - transitivity (flat_map (image (fun c => map (oriented sym) (v c))) (map (oriented sym) z)).
    + symmetry.
      destruct (ValueImageSubstitution.the_cell_piece_chain _ _ _ _ faces) as (xs & y & shapes).
      exact (orient_assigned_image sym _ _ _ _ _ _ _ _ _ assigned shapes).
    + eapply image_chain_permutation; [|reflexivity|].
      * exact (Logic.proj2 values_supported _ _ _ _ reflected).
      * intros c present. exact (Logic.proj2 (chosen c present)).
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
  exact (orient_contracted_coherence_value_with sym (object_contraction_orientation sym)
    D names C B s st st' rho v z width free_context free_type contracted contracted' state faces
    (orient_coherence_annotation sym _ _ _ _ (Logic.proj2 contracted) bound endpoints faces) assigned values).
Qed.

(* Typed operation-free coherence values through object-equality contractions. *)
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
  - rewrite action_var. exists (map (oriented sym) raw). split; [now apply orient_variable_value|reflexivity].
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

(* Transport certified and typed coherence values through orientations. *)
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
    now apply orient_variable_value.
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
        now apply orient_variable_value.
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
    + apply fold_conjunction_forall, Forall_forall.
      intros x inside.
      pose proof (Forall_inv_tail (Forall_inv_tail IH)) as tails.
      specialize (Logic.proj1 (Forall_forall _ _) tails (j_tm Δ x star)
        (in_map (fun t => j_tm Δ t star) xs x inside)) as pointwise.
      apply pointwise.
      change (fold_right (fun t rest => equality_free_nested_templates t /\ rest) True xs) in children.
      apply fold_conjunction_forall in children.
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
    cbn [object_equality_templates]. rewrite !fold_conjunction_forall.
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
