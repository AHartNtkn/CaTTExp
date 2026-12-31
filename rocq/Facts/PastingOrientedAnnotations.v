(* Transport unique coherence annotations with nonvariable endpoints.
   Endpoint chains can be replaced by permutation-equivalent evaluations
   in the oriented pasting. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain PastingDuality PastingDualityGenerators
  PastingDualityUniqueness PastingMirrorValues PastingOrientedContractions PastingVariableAnnotations
  PlanarAssignments ContractionChecks RenamingSyntax TypedOperationFreeValues ValueImageSubstitution.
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
