(* Def 24 on substitution of generator values. The kernel's graft consumes
   its leaf arguments in input order. Reflection reverses both lists. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundarySlots CartesianChoices CoherenceDomain
  GraftBoundary ImageAssociativity PastingDuality PastingDualityGenerators PastingDualityUniqueness PastingMirrorCells.
Import ListNotations.

Local Abbreviation mirror := (orient_generator Mirror).
Local Abbreviation mirror_forest := PastingMirrorCells.mirror_forest.

Local Lemma graft_forest_exact Gs args rest :
  length args = sum leaves Gs ->
  graft_forest Gs (args ++ rest) = (fst (graft_forest Gs args), rest).
Proof.
  intros width.
  assert (filled : Forall (filled_graft (fun _ => star)) Gs).
  { apply Forall_forall. intros G _. apply filled_graft_all. }
  destruct (GraftBoundary.filled_graft_forest _ _ filled _ width) as (Hs & grafted & _).
  pose proof (grafted []) as without_rest. rewrite app_nil_r in without_rest.
  now rewrite without_rest, grafted.
Qed.

Theorem mirror_graft G args :
  length args = leaves G ->
  graft (mirror G) (mirror_forest args) = (mirror (fst (graft G args)), []).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested in args |- *.
  - intros width. destruct args as [|G [|H args]]; try discriminate.
    reflexivity.
  - change (length args = sum leaves Gs ->
      graft (GN c (mirror_forest Gs)) (mirror_forest args) =
      (mirror (fst (graft (GN c Gs) args)), [])).
    assert (forest :
      forall Ks, length Ks = sum leaves Gs ->
      graft_forest (mirror_forest Gs) (mirror_forest Ks) =
        (mirror_forest (fst (graft_forest Gs Ks)), [])).
    { induction IH as [|G Gs local _ tail]; intros Ks width.
      - destruct Ks; [reflexivity|discriminate].
      - change (length Ks = leaves G + sum leaves Gs) in width.
        set (front := firstn (leaves G) Ks).
        set (back := skipn (leaves G) Ks).
        assert (width_front : length front = leaves G).
        { unfold front. rewrite length_firstn. lia. }
        assert (width_back : length back = sum leaves Gs).
        { unfold back. rewrite length_skipn. lia. }
        assert (front_back : front ++ back = Ks) by apply firstn_skipn.
        rewrite <- front_back, PastingMirrorCells.mirror_forest_app.
        change (graft_forest (mirror_forest Gs ++ [mirror G])
          (mirror_forest back ++ mirror_forest front) =
          (mirror_forest (fst (graft_forest (G :: Gs) (front ++ back))), [])).
        rewrite graft_forest_app.
        rewrite (graft_forest_exact (mirror_forest Gs) (mirror_forest back)).
        2: { unfold mirror_forest at 1. rewrite length_rev, length_map,
               PastingMirrorCells.mirror_leaf_sum. exact width_back. }
        rewrite (tail back width_back). cbn [fst graft_forest].
        rewrite (local front width_front), (graft_append_rest G front back width_front).
        destruct (graft_forest Gs back) as [Hs rest]. cbn [fst].
        reflexivity. }
    intros width. cbn [graft]. fold graft_forest.
    rewrite forest by exact width. now destruct (graft_forest Gs args).
Qed.

Local Lemma cartesian_choices_mapped {A B} (f : A -> B) rows :
  cartesian_choices (map (map f) rows) = map (map f) (cartesian_choices rows).
Proof.
  induction rows as [|row rows IH]; [reflexivity|].
  change (flat_map (fun x => map (cons x) (cartesian_choices (map (map f) rows))) (map f row) =
    map (map f) (flat_map (fun x => map (cons x) (cartesian_choices rows)) row)).
  rewrite flat_map_mapped, map_flat_map_choices. apply flat_map_ext. intro x.
  now rewrite IH, !map_map.
Qed.

Local Lemma cartesian_choices_reverse {A} (rows : list (list A)) :
  Permutation (cartesian_choices (rev rows)) (map (@rev A) (cartesian_choices rows)).
Proof.
  induction rows as [|row rows IH]; [reflexivity|].
  cbn [rev]. rewrite cartesian_choices_app.
  etransitivity; [apply Permutation_flat_map; exact IH|].
  rewrite flat_map_mapped.
  change (Permutation
    (flat_map (fun tail => map (app (rev tail)) (cartesian_choices [row]))
      (cartesian_choices rows))
    (map (@rev A) (flat_map (fun x => map (cons x) (cartesian_choices rows)) row))).
  assert (single : cartesian_choices [row] = map (fun x => [x]) row).
  { cbn [cartesian_choices fold_right]. induction row as [|x row IH']; [reflexivity|].
    cbn [flat_map map] in *. now rewrite IH'. }
  rewrite single, map_flat_map_choices.
  transitivity (flat_map (fun tail => flat_map (fun x => [rev tail ++ [x]]) row)
    (cartesian_choices rows)).
  { apply Permutation_refl', flat_map_ext. intro tail.
    rewrite map_map. induction row as [|x row IH']; [reflexivity|].
    cbn [map flat_map]. now rewrite IH'. }
  etransitivity; [apply CartesianChoices.flat_map_swap_choices|].
  apply Permutation_refl', flat_map_ext. intro x. rewrite map_map.
  clear IH. induction (cartesian_choices rows); cbn [map flat_map rev]; [reflexivity|now rewrite IHl].
Qed.

Local Lemma cartesian_choices_mirror rows :
  Permutation (cartesian_choices (rev (map (map mirror) rows)))
    (map mirror_forest (cartesian_choices rows)).
Proof.
  etransitivity; [apply cartesian_choices_reverse|].
  rewrite cartesian_choices_mapped, map_map. reflexivity.
Qed.

Definition mirror_values (v : nat -> list gcell) c := map mirror (v c).

Theorem mirror_image v G :
  image_arity v G ->
  Permutation (image (mirror_values v) (mirror G)) (map mirror (image v G)).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  intros arity. inversion arity as [|? ? host_width children]; subst.
  assert (choices :
    Permutation (cartesian_choices (map (image (mirror_values v)) (mirror_forest Gs)))
      (map mirror_forest (cartesian_choices (map (image v) Gs)))).
  { clear arity host_width.
    unfold mirror_forest at 1. rewrite map_rev, map_map.
    etransitivity; [|apply cartesian_choices_mirror].
    apply CoherenceDomain.image_choices_permutation.
    rewrite map_map.
    assert (rows : Forall2 (@Permutation gcell)
      (map (fun G => image (mirror_values v) (mirror G)) Gs)
      (map (fun G => map mirror (image v G)) Gs)).
    { induction IH as [|G Gs head _ tail]; cbn [map]; [constructor|].
      inversion children as [|? ? good rest]; subst. constructor; [now apply head|now apply tail]. }
    induction rows; cbn [rev]; [constructor|].
    apply Forall2_app; [exact IHrows|]. now constructor. }
  change (Permutation
    (flat_map (fun H => map (fun Ks => fst (graft H Ks))
      (cartesian_choices (map (image (mirror_values v)) (mirror_forest Gs)))) (map mirror (v c)))
    (map mirror (flat_map (fun H => map (fun Ks => fst (graft H Ks))
      (cartesian_choices (map (image v) Gs))) (v c)))).
  rewrite flat_map_mapped, map_flat_map_choices.
  apply CoherenceDomain.flat_map_permutation_on. intros H present.
  transitivity (map (fun Ks => fst (graft (mirror H) Ks))
    (map mirror_forest (cartesian_choices (map (image v) Gs)))).
  { now apply Permutation_map. }
  rewrite !map_map. apply Permutation_refl', map_ext_in. intros Ks chosen.
  rewrite mirror_graft; [reflexivity|].
  rewrite (Logic.proj1 (Forall_forall _ _) host_width H present).
  apply cartesian_choice_length in chosen. now rewrite length_map in chosen.
Qed.

(* A typed assignment supplies the arity premises at every nested graft. *)
Theorem mirror_assigned_image D names E target_names rho v z ins Z :
  generator_image_assignment D names E target_names rho v ->
  Forall (fun G => piece D names G ins Z) z ->
  Permutation
    (flat_map (image (mirror_values v)) (map mirror z))
    (map mirror (flat_map (image v) z)).
Proof.
  intros assignment pieces.
  rewrite flat_map_mapped, map_flat_map_choices.
  apply CoherenceDomain.flat_map_permutation_on. intros G present.
  apply mirror_image.
  apply (Logic.proj1 (piece_has_image_arity _ _ _ _ _ _ assignment) G ins Z).
  exact (Logic.proj1 (Forall_forall _ _) pieces G present).
Qed.

Local Abbreviation reflected := (orient_lookup Mirror).

Theorem mirror_variable_value D names x z :
  value_of D names (var x) z ->
  value_of (reflected D) names (var x) (map mirror z).
Proof.
  intros typed. inversion typed as [D' names' X member object|D' names' c Xs Y member input output base directed|]; subst.
  - apply value_ob; [exact member|unfold orient_lookup; now rewrite object].
  - assert (reflected_base :
      base_of (view (reflected D x)) = Some (map var (rev Xs), var Y)).
    { unfold orient_lookup. rewrite PastingDualityGenerators.orient_declaration_base, base.
      cbn [option_map orient_inputs]. now rewrite map_rev. }
    assert (forest : mirror_forest (map GE Xs) = map GE (rev Xs)).
    { unfold mirror_forest. rewrite map_map. change (rev (map GE Xs) = map GE (rev Xs)).
      now rewrite map_rev. }
    change (value_of (reflected D) names (var x) [GN x (mirror_forest (map GE Xs))]).
    rewrite forest. apply (value_var (reflected D) names x (rev Xs) Y); try assumption.
    + now apply Forall_rev.
    + now apply PastingDualityGenerators.orient_all_to.
Qed.

Theorem mirror_map_coherence D names Xs Z z :
  pasting D names ->
  the_cell D names (maps (map var Xs) (var Z)) z ->
  the_cell (reflected D) names (orient_declaration Mirror (maps (map var Xs) (var Z)))
    (map mirror z).
Proof.
  intros pasted typed. inversion typed as [? ? Ys ? ? unique| |]; subst.
  change (the_cell (reflected D) names (maps (rev (map var Ys)) (var Z)) (map mirror z)).
  rewrite <- map_rev. apply one_map. exact (orient_unique_map Mirror _ _ _ _ _ pasted unique).
Qed.

Theorem mirror_variable_directed_coherence D names g A x y z :
  pasting D names -> g <= declaration_arity A ->
  the_cell D names (cell To g A (var x) (var y)) z ->
  the_cell (reflected D) names (orient_declaration Mirror (cell To g A (var x) (var y)))
    (map mirror z).
Proof.
  intros pasted bound typed.
  inversion typed as [|? ? ? ? ? ? Xs Z a b ? base from to unique|]; subst.
  assert (based : A <> star) by (intros ->; discriminate).
  assert (width : declaration_arity A = length Xs).
  { unfold declaration_arity, inputs. rewrite base. apply length_map. }
  assert (reflected_base :
    base_of (view (orient_declaration Mirror A)) = Some (map var (rev Xs), var Z)).
  { rewrite PastingDualityGenerators.orient_declaration_base, base.
    cbn [option_map orient_inputs]. now rewrite map_rev. }
  pose proof (orient_unique_cell Mirror D names g Xs Z (S (levels A)) a b z
    pasted ltac:(now rewrite <- width) unique) as mirrored.
  unfold orient_cell_endpoint in mirrored. rewrite Nat.even_succ in mirrored.
  cbn [orient_inputs orient_gap] in mirrored.
  rewrite PastingDuality.orient_declaration_cell by exact based.
  rewrite width. cbn [orient_gap exchange_faces].
  apply mirror_variable_value in from, to.
  destruct (Nat.odd (levels A)).
  - eapply one_cell; [exact reflected_base|exact to|exact from|now rewrite PastingDualityGenerators.orient_declaration_levels].
  - eapply one_cell; [exact reflected_base|exact from|exact to|now rewrite PastingDualityGenerators.orient_declaration_levels].
Qed.

Theorem mirror_variable_equality_coherence D names g A x y :
  the_cell D names (cell Eq g A (var x) (var y)) [] ->
  the_cell (reflected D) names (orient_declaration Mirror (cell Eq g A (var x) (var y))) [].
Proof.
  intros typed. inversion typed as [| |? ? ? ? ? ? a b from to equal]; subst.
  apply mirror_variable_value in from, to.
  apply (Permutation_map mirror) in equal.
  destruct A as [|Xs Z|k g' B t u].
  - cbn [orient_declaration]. eapply one_eq; eassumption.
  - rewrite PastingDuality.orient_declaration_cell by discriminate.
    cbn [exchange_faces levels]. eapply one_eq; eassumption.
  - rewrite PastingDuality.orient_declaration_cell by discriminate.
    cbn [exchange_faces levels].
    destruct (Nat.odd (S (levels B))).
    + eapply one_eq; [exact to|exact from|now symmetry].
    + eapply one_eq; eassumption.
Qed.
