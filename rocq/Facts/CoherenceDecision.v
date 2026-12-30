(* Reflection of raw kernel SC, including nested coherence annotations. *)
From CaTTExp.Kernel Require Import VariableNames.
From CaTTExp.Checker Require Import CoherenceChoices.
From CaTTExp.Facts Require Import CellChecks CoherenceDomain CoherenceEvalRank
  CoherenceSound ContractionChecks GeneratorChecks MapCompleteness PastingComplete TreeChecks.
Import ListNotations.

Local Lemma option_values_spec {A} (candidate : option A) z :
  In z (option_values candidate) <-> candidate = Some z.
Proof. destruct candidate; cbn [option_values In]; intuition congruence. Qed.

Local Lemma assignments_sound choices indices v :
  In v (argument_assignments choices indices) ->
  forall x, In x indices -> In (v x) (choices x).
Proof.
  induction indices as [|i indices IH] in v |- *; [now intros _ x []|].
  cbn [argument_assignments]. intros assigned x inside.
  apply in_flat_map in assigned as (z & selected & tails).
  apply in_map_iff in tails as (tail & <- & listed).
  destruct (Nat.eqb_spec x i) as [->|different]; [exact selected|].
  apply (IH tail listed). destruct inside as [same|inside]; [congruence|exact inside].
Qed.

Local Lemma assignments_complete choices indices v :
  (forall x, In x indices -> exists out, In out (choices x) /\ Permutation (v x) out) ->
  exists w, In w (argument_assignments choices indices) /\
    forall x, In x indices -> Permutation (v x) (w x).
Proof.
  induction indices as [|i indices IH].
  - intros _. exists (fun _ => []). split; [now left|now intros x []].
  - intros chooses.
    destruct (chooses i (or_introl eq_refl)) as (z & selected & equivalent).
    destruct IH as (tail & listed & agrees).
    { intros x inside. apply chooses. now right. }
    exists (fun x => if x =? i then z else tail x). split.
    + cbn [argument_assignments]. apply in_flat_map. exists z. split; [exact selected|].
      apply in_map_iff. now exists tail.
    + intros x inside. destruct (Nat.eqb_spec x i) as [->|different]; [exact equivalent|].
      apply agrees. destruct inside as [same|inside]; [congruence|exact inside].
Qed.

Local Lemma check_cell_between_sound D xs k g B t u a b z :
  NoDup xs -> pasting D xs ->
  value_of D xs t a -> value_of D xs u b ->
  check_cell_between D xs k g B a b = Some z ->
  the_cell D xs (cell k g B t u) z.
Proof.
  intros distinct pasted source target found. destruct k; cbn [check_cell_between] in found.
  - destruct (base_of (view B)) as [[inputs output]|] eqn:base; [|discriminate].
    destruct output as [Z| | | | | | | | |]; try discriminate.
    destruct (VariableNames.names inputs) as [Xs|] eqn:decoded; [|discriminate].
    apply names_sound in decoded. subst inputs.
    eapply one_cell; [exact base|exact source|exact target|now apply find_cell_sound].
  - destruct (perm a b) eqn:same; [|discriminate]. injection found as <-.
    eapply one_eq; [exact source|exact target|now apply perm_sound].
Qed.

Theorem eval_all_one_all_sound fuel :
  (forall D xs t z, NoDup xs -> pasting D xs -> In z (eval_all fuel D xs t) -> value_of D xs t z) /\
  (forall D xs A z, NoDup xs -> pasting D xs -> In z (one_all fuel D xs A) -> the_cell D xs A z).
Proof.
  induction fuel as [|fuel [eval_smaller cell_smaller]].
  - split; now intros D xs data z distinct pasted [].
  - split.
    + intros D xs t z distinct pasted listed.
      destruct t as [x|Θ A s| | | | | | | |]; cbn [eval_all] in listed; try contradiction.
      * apply option_values_spec in listed. now apply eval_sound in listed.
      * apply in_flat_map in listed as (st & contracted & listed).
        apply in_flat_map in listed as (w & cell_found & listed).
        apply in_map_iff in listed as (v & <- & assigned).
        pose proof (ct_all_sound Θ st contracted) as valid.
        eapply Coherence.value_coh; [exact valid| |].
        -- apply cell_smaller; [|exact (Logic.proj2 valid)|exact cell_found].
           exact (contracts_rest_nodup _ _ (Logic.proj1 valid)).
        -- intros x inside. apply eval_smaller; [exact distinct|exact pasted|].
           exact (assignments_sound _ _ _ assigned x inside).
    + intros D xs A z distinct pasted listed.
      destruct A as [|Xs Z|k g B t u]; cbn [one_all] in listed; [contradiction| |].
      * apply option_values_spec in listed. now apply one_sound in listed.
      * apply in_flat_map in listed as (a & source & listed).
        apply in_flat_map in listed as (b & target & listed).
        apply option_values_spec in listed.
        eapply check_cell_between_sound; try eassumption; now apply eval_smaller.
Qed.

Local Lemma variable_choices_complete fuel D xs x z :
  value_of D xs (var x) z -> In z (eval_all (S fuel) D xs (var x)).
Proof. cbn [eval_all]. intros evaluated. now apply option_values_spec, eval_var_complete. Qed.

Local Lemma cell_endpoints_covered fuel k g B t u :
  coherence_fuel_covers ct_all (S fuel) (eval_type (cell k g B t u)) ->
  coherence_fuel_covers ct_all fuel (eval_term t) /\
  coherence_fuel_covers ct_all fuel (eval_term u).
Proof. cbn [coherence_fuel_covers coherence_children]. rewrite !Forall_cons_iff. tauto. Qed.

Local Lemma cell_for_endpoints_listed fuel D xs k g B t u a b out :
  In a (eval_all fuel D xs t) -> In b (eval_all fuel D xs u) ->
  check_cell_between D xs k g B a b = Some out ->
  In out (one_all (S fuel) D xs (cell k g B t u)).
Proof.
  cbn [one_all]. intros left right checked.
  apply in_flat_map. exists a. split; [exact left|].
  apply in_flat_map. exists b. split; [exact right|now apply option_values_spec].
Qed.

Theorem eval_all_one_all_complete fuel :
  (forall D xs t z, NoDup xs -> pasting D xs ->
    coherence_fuel_covers ct_all fuel (eval_term t) -> value_of D xs t z ->
    exists out, In out (eval_all fuel D xs t) /\ Permutation z out) /\
  (forall D xs A z, NoDup xs -> pasting D xs ->
    coherence_fuel_covers ct_all fuel (eval_type A) -> the_cell D xs A z ->
    exists out, In out (one_all fuel D xs A) /\ Permutation z out).
Proof.
  induction fuel as [|fuel [eval_smaller cell_smaller]].
  - split; now intros D xs data z distinct pasted [].
  - split.
    + intros D xs t z distinct pasted covered evaluated.
      destruct t as [x|Θ A s| | | | | | | |]; try solve [inversion evaluated].
      * exists z. split; [now apply variable_choices_complete|reflexivity].
      * inversion evaluated as [| |D' xs' Θ' A' s' st w v valid formed arguments]; subst.
        pose proof (Logic.proj2 (ct_all_spec pasting_b_complete Θ st) valid) as included.
        cbn [coherence_fuel_covers] in covered. rewrite Forall_forall in covered.
        assert (cell_covered : coherence_fuel_covers ct_all fuel (eval_type (sub_ty (kappa st) A))).
        { apply covered, coherence_children_contracted, included. }
        destruct (cell_smaller _ _ _ w (contracts_rest_nodup _ _ (Logic.proj1 valid))
          (Logic.proj2 valid) cell_covered formed) as (out & listed & equivalent).
        set (choices := fun x => eval_all fuel D xs (nth x s (var 0))).
        destruct (assignments_complete choices (rest st) v) as (assignment & assigned & agrees).
        { intros i inside. unfold choices. apply eval_smaller; try assumption.
          - apply covered, coherence_children_argument.
          - now apply arguments. }
        exists (flat_map (image assignment) out). split.
        -- cbn [eval_all]. apply in_flat_map. exists st. split; [exact included|].
           apply in_flat_map. exists out. split; [exact listed|].
           apply in_map_iff. now exists assignment.
        -- eapply image_chain_permutation; [exact (Logic.proj2 values_supported _ _ _ _ formed)| |];
             assumption.
    + intros D xs A z distinct pasted covered accepted.
      destruct accepted as [D xs Xs Z z single |
        D xs g B t u Xs Z a b z base source target single |
        D xs g B t u a b source target same].
      * pose proof (find_map_complete D xs Xs Z z distinct pasted single) as found.
        exists z. split; [|reflexivity].
        cbn [one_all one]. apply option_values_spec. now rewrite names_of_vars.
      * apply cell_endpoints_covered in covered as [left right].
        destruct (eval_smaller _ _ _ _ distinct pasted left source) as (a' & source' & equivalent_source).
        destruct (eval_smaller _ _ _ _ distinct pasted right target) as (b' & target' & equivalent_target).
        pose proof (exactly_one_cell_permute_endpoints D xs g Xs Z (S (levels B)) a b a' b' z
          equivalent_source equivalent_target single) as transported.
        destruct (find_cell_complete D xs g Xs Z (levels B) a' b' distinct pasted z transported)
          as (out & found & equivalent).
        exists out. split; [|exact equivalent].
        apply (cell_for_endpoints_listed _ _ _ _ _ _ _ _ a' b'); [exact source'|exact target'|].
        cbn [check_cell_between]. now rewrite base, names_of_vars.
      * apply cell_endpoints_covered in covered as [left right].
        destruct (eval_smaller _ _ _ _ distinct pasted left source) as (a' & source' & equivalent_source).
        destruct (eval_smaller _ _ _ _ distinct pasted right target) as (b' & target' & equivalent_target).
        assert (equivalent : Permutation a' b').
        { transitivity a; [now symmetry|]. now transitivity b. }
        exists []. split; [|reflexivity].
        apply (cell_for_endpoints_listed _ _ _ _ _ _ _ _ a' b'); [exact source'|exact target'|].
        cbn [check_cell_between]. now rewrite (perm_complete _ _ equivalent).
Qed.

Theorem raw_sc_b_spec D xs A :
  NoDup xs -> pasting D xs -> raw_sc_b D xs A = true <-> SC D xs A.
Proof.
  intros distinct pasted. unfold raw_sc_b.
  set (fuel := coherence_fuel ct_all (eval_type A)).
  split.
  - destruct (one_all fuel D xs A) as [|z zs] eqn:listed; [discriminate|].
    intros _. exists z. apply (Logic.proj2 (eval_all_one_all_sound fuel)); [exact distinct|exact pasted|].
    rewrite listed. now left.
  - intros [z accepted].
    assert (covered : coherence_fuel_covers ct_all fuel (eval_type A)).
    { apply coherence_fuel_covers_all_outcomes.
      intros Θ st listed. exact (Logic.proj1 (Logic.proj1 (ct_all_sound Θ st listed))). }
    destruct (Logic.proj2 (eval_all_one_all_complete fuel) _ _ _ _ distinct pasted covered accepted)
      as (out & listed & _).
    destruct (one_all fuel D xs A) as [|head tail]; [contradiction|reflexivity].
Qed.

(* Every use by the coherence rule supplies the ambient declaration invariant
   through contraction. *)
Corollary contracted_raw_sc_b_spec Θ st A :
  ct Θ st ->
  raw_sc_b (now Θ st) (rest st) (sub_ty (kappa st) A) = true <->
  SC (now Θ st) (rest st) (sub_ty (kappa st) A).
Proof.
  intros [contracted pasted]. apply raw_sc_b_spec.
  - now apply (contracts_rest_nodup Θ).
  - exact pasted.
Qed.
