(* Transport unique coherence annotations with nonvariable endpoints.
   Endpoint chains can be replaced by permutation-equivalent evaluations
   in the oriented pasting. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain PastingDuality PastingDualityGenerators
  PastingDualityUniqueness PastingMirrorValues PastingOrientedContractions PlanarAssignments.
Import ListNotations.

Local Abbreviation oriented := orient_generator.
Local Abbreviation lookup := orient_lookup.

Local Lemma orient_free_cell sym k g B t u :
  B <> star ->
  orient_free_ty sym (cell k g B t u) =
    cell k (orient_gap sym (declaration_arity B) g) (orient_free_ty sym B)
      (if exchange_faces sym (levels B) then orient_free_tm sym u else orient_free_tm sym t)
      (if exchange_faces sym (levels B) then orient_free_tm sym t else orient_free_tm sym u).
Proof.
  destruct B; [contradiction| |]; cbn [orient_free_ty orient_exchanges];
    destruct (exchange_faces sym _); reflexivity.
Qed.

Local Lemma orient_free_names sym xs :
  map (orient_free_tm sym) (map var xs) = map var xs.
Proof. now induction xs; cbn [map orient_free_tm]; rewrite ?IHxs. Qed.

Local Lemma orient_free_levels sym B :
  levels (orient_free_ty sym B) = levels B.
Proof.
  induction B as [|xs y|k g B IH t u]; [reflexivity|reflexivity|].
  destruct B; [reflexivity| |]; rewrite orient_free_cell by discriminate;
    cbn [levels] in *; now rewrite IH.
Qed.

Local Lemma orient_free_base sym B xs y :
  base_of (view B) = Some (map var xs, var y) ->
  base_of (view (orient_free_ty sym B)) = Some (map var (orient_inputs sym xs), var y).
Proof.
  induction B as [|Xs Y|k g B IH t u]; [discriminate| |].
  - intros same. injection same as -> ->.
    cbn [orient_free_ty view base_of orient_free_tm]. rewrite orient_free_names.
    apply f_equal. f_equal. exact (PastingDualityGenerators.orient_inputs_maps sym xs).
  - intro base. change (base_of (view B) = Some (map var xs, var y)) in base.
    destruct B; [discriminate| |];
      rewrite orient_free_cell by discriminate; now apply IH.
Qed.

Definition orient_endpoint_values sym D names t :=
  forall a, value_of D names t a -> exists a',
  value_of (lookup sym D) names (orient_free_tm sym t) a' /\
  Permutation (map (oriented sym) a) a'.

Theorem orient_coherence_annotation sym D names A z :
  pasting D names ->
  (match A with
   | cell To g B _ _ => g <= declaration_arity B
   | _ => True
   end) ->
  (match A with
   | cell _ _ _ t u => orient_endpoint_values sym D names t /\ orient_endpoint_values sym D names u
   | _ => True
   end) ->
  the_cell D names A z ->
  the_cell (lookup sym D) names (orient_free_ty sym A) (map (oriented sym) z).
Proof.
  intros pasted bound endpoints typed. destruct typed as
    [D names xs y z unique | D names g B t u xs y a b z base left right unique |
     D names g B t u a b left right same].
  - cbn [orient_free_ty orient_free_tm]. rewrite orient_free_names, PastingDualityGenerators.orient_inputs_maps.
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
    rewrite orient_free_cell, width by exact nonobject.
    pose proof (orient_free_base sym B xs y base) as base'.
    destruct (exchange_faces sym (levels B)); eapply Coherence.one_cell;
      [exact base'|exact right'|exact left'| |exact base'|exact left'|exact right'|];
      rewrite orient_free_levels;
      eapply exactly_one_cell_permute_endpoints; eassumption.
  - destruct endpoints as [lt rt].
    destruct (lt _ left) as (a' & left' & same_a).
    destruct (rt _ right) as (b' & right' & same_b).
    assert (same' : Permutation a' b').
    { transitivity (map (oriented sym) a); [now symmetry|].
      transitivity (map (oriented sym) b); [now apply Permutation_map|exact same_b]. }
    destruct B as [|xs y|k h C l r].
    + cbn [orient_free_ty]. eapply Coherence.one_eq; eassumption.
    + rewrite orient_free_cell by discriminate.
      destruct (exchange_faces sym (levels (maps xs y))); eapply Coherence.one_eq; eauto using Permutation_sym.
    + rewrite orient_free_cell by discriminate.
      destruct (exchange_faces sym (levels (cell k h C l r))); eapply Coherence.one_eq; eauto using Permutation_sym.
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
