(* Decisions for the sheet's standalone presentations of kernel judgments. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import CompactContext ContractionPresentation Judgments.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CheckerLists CoherenceSound ContractionChecks ContractionCompactContext ContractionNames
  ContractionRank ContractionSurvivorSupport ContractionTypedAgreement Equality JudgmentPresentations
  KernelDecidable PastingComplete StructuralStatementProofs TypingScope.
Import ListNotations.

Definition check_pasting_b (Γ : list ty) : bool :=
  pasting_b (tyat Γ) (seq 0 (length Γ)).

Theorem check_pasting_b_spec Γ :
  check_pasting_b Γ = true <-> pasting (tyat Γ) (seq 0 (length Γ)).
Proof.
  split; [apply pasting_b_sound|]. apply pasting_b_complete, seq_NoDup.
Qed.

Local Definition check_premises_b Σ := forallb (check_kernel_b Σ).

Local Lemma check_premises_b_spec Σ ps :
  definitions_ok Σ -> (check_premises_b Σ ps = true <-> Forall (derivable Σ) ps).
Proof.
  intro checked. unfold check_premises_b. rewrite forallb_forall, Forall_forall.
  split; intros verifies J present; apply check_kernel_b_spec; auto.
Qed.

Definition check_telescope_contraction_b Σ Γ E T δ : bool :=
  match contracts_to Γ E with
  | None => false
  | Some K =>
      leqb eqty T (telescope K) && leqb eqtm δ (point_ K) && check_premises_b Σ (premises K)
  end.

Theorem check_telescope_contraction_b_spec Σ Γ E T δ :
  definitions_ok Σ ->
  (check_telescope_contraction_b Σ Γ E T δ = true <-> telescope_contracts Σ Γ E T δ).
Proof.
  intro checked. unfold check_telescope_contraction_b. rewrite telescope_contracts_iff.
  destruct (contracts_to Γ E) as [K|] eqn:computed.
  - rewrite !andb_true_iff, (leqb_eq eqty eqty_eq), (leqb_eq eqtm eqtm_eq),
      check_premises_b_spec by exact checked.
    split.
    + intros [[types point] verified]. exists K. now repeat split.
    + intros (other & [= <-] & types & point & verified). tauto.
  - split; [discriminate|intros (other & impossible & _); discriminate].
Qed.

Definition check_multimap_b Σ Γ t Xs Z :=
  check_kernel_b Σ (j_tm Γ t (maps Xs Z)).

Theorem check_multimap_b_spec Σ Γ t Xs Z :
  definitions_ok Σ -> (check_multimap_b Σ Γ t Xs Z = true <-> multimap_over Σ Γ t Xs Z).
Proof. apply check_kernel_b_spec. Qed.

Definition check_signature_b Σ Γ d es :=
  check_premises_b Σ (j_side (s_signature (Sg d es)) :: sg_ok Γ (Sg d es)).

Theorem check_signature_b_spec Σ Γ d es :
  definitions_ok Σ -> (check_signature_b Σ Γ d es = true <-> signature_over Σ Γ d es).
Proof.
  intro checked. unfold check_signature_b. rewrite signature_over_iff.
  now apply check_premises_b_spec.
Qed.

Local Fixpoint check_dependency_order_b (deps : nat -> list nat) (names : list nat) : bool :=
  match names with
  | [] => true
  | x :: suffix => forallb (fun y => mem y suffix) (deps x) && check_dependency_order_b deps suffix
  end.

Local Lemma check_names_included_b_spec xs ys :
  forallb (fun x => mem x ys) xs = true <-> incl xs ys.
Proof.
  unfold incl. rewrite forallb_forall. setoid_rewrite mem_true_iff. reflexivity.
Qed.

Local Lemma check_dependency_order_b_spec deps names :
  check_dependency_order_b deps names = true <-> compact_dependency_order deps names.
Proof.
  induction names as [|x suffix IH]; cbn; [tauto|].
  now rewrite andb_true_iff, check_names_included_b_spec, IH.
Qed.

(* The requested substitution names each survivor by its index in the
   compact target. Recover the order from these entries before comparing the
   full target and substitution. *)
Local Definition contraction_destination δ i x :=
  oeqb eqtm (nth_error δ x) (Some (var i)).

Local Definition recover_survivor_order (Θ Δ : list ty) δ st :=
  map (fun i => match find (contraction_destination δ i) (rest st) with
                | Some x => x
                | None => length Θ
                end) (seq 0 (length Δ)).

Local Lemma compact_argument_names_survivor Θ st names i x :
  contracts Θ st -> Permutation (rest st) names -> In x (rest st) ->
  (contraction_destination (compact_arguments Θ st names) i x = true <->
    nth_error names i = Some x).
Proof.
  intros contracted order surviving.
  pose proof (contracts_rest_in_range Θ st contracted x surviving) as inside.
  pose proof (Permutation_in x order surviving) as named.
  pose proof (Permutation_NoDup order (contracts_rest_nodup Θ st contracted)) as distinct.
  pose proof (Logic.proj1 (Logic.proj2 (ContractionNames.contraction_names Θ st (Logic.proj1 contracted)) x inside) surviving) as fixed.
  destruct (surviving_name_index_exists names x named) as [j found].
  pose proof (surviving_name_index_lookup names x j found) as at_j.
  unfold contraction_destination, compact_arguments.
  rewrite nth_error_map, nth_error_seq, (Logic.proj2 (Nat.ltb_lt _ _) inside). cbn.
  rewrite fixed. change (eqtm (compact_name names x) (var i) = true <-> nth_error names i = Some x).
  unfold compact_name. rewrite found, eqtm_eq. split.
  - now intros [= ->].
  - intro at_i. assert (i = j).
    { apply (Logic.proj1 (NoDup_nth_error names) distinct).
      - apply nth_error_Some. now rewrite at_i.
      - now rewrite at_i, at_j. }
    now subst j.
Qed.

Local Lemma recover_survivor_order_correct Θ st names :
  contracts Θ st -> Permutation (rest st) names ->
  recover_survivor_order Θ (compact_context Θ st names) (compact_arguments Θ st names) st = names.
Proof.
  intros contracted order. unfold recover_survivor_order.
  rewrite compact_context_length. apply nth_error_ext. intro i.
  rewrite nth_error_map, nth_error_seq. destruct (i <? length names) eqn:inside.
  - apply Nat.ltb_lt in inside.
    destruct (nth_error names i) as [x|] eqn:at_i.
    2: apply nth_error_None in at_i; lia.
    assert (survives : In x (rest st)).
    { apply (Permutation_in x (Permutation_sym order)). now apply nth_error_In in at_i. }
    assert (candidate : contraction_destination (compact_arguments Θ st names) i x = true).
    { now apply (compact_argument_names_survivor Θ st names i x contracted order survives). }
    rewrite Nat.add_0_l. cbn [option_map].
    destruct (find (contraction_destination (compact_arguments Θ st names) i) (rest st))
      as [y|] eqn:found.
    + apply find_some in found as [surviving accepted].
      apply (compact_argument_names_survivor Θ st names i y contracted order surviving) in accepted.
      cbn. now rewrite at_i in accepted; injection accepted as ->.
    + pose proof (find_none _ _ found x survives) as absent. congruence.
  - symmetry. apply nth_error_None, Nat.ltb_ge. exact inside.
Qed.

Local Definition check_compact_contraction_b Θ Δ δ st :=
  let names := recover_survivor_order Θ Δ δ st in
  (length names <=? length (rest st)) &&
  forallb (fun x => mem x names) (rest st) &&
  check_dependency_order_b (current_dependencies Θ st) names &&
  leqb eqty Δ (compact_context Θ st names) &&
  leqb eqtm δ (compact_arguments Θ st names).

Definition check_context_contraction_b Σ Θ Δ δ :=
  check_kernel_b Σ (j_ctx Θ) && existsb (check_compact_contraction_b Θ Δ δ) (ct_all Θ).

Local Lemma check_compact_contraction_b_spec Σ Θ Δ δ st :
  definitions_ok Σ -> derivable Σ (j_ctx Θ) -> ct Θ st ->
  (check_compact_contraction_b Θ Δ δ st = true <->
    exists names, Permutation (rest st) names /\ contraction_presentation_order Θ st names /\
      Δ = compact_context Θ st names /\ δ = compact_arguments Θ st names).
Proof.
  intros checked formed contracted.
  pose proof (checked_context_scope Σ checked Θ formed) as scoped.
  pose proof (Logic.proj1 (ranked_prefixes_from_endpoint_closure Σ Θ st formed scoped
    (formed_contraction_endpoint_closure Σ Θ checked formed)
    (Logic.proj1 (Logic.proj1 contracted)))) as scoped_st.
  assert (presentation := contraction_presentation_order_iff Θ st).
  split.
  - unfold check_compact_contraction_b.
    set (names := recover_survivor_order Θ Δ δ st).
    rewrite !andb_true_iff, Nat.leb_le, check_names_included_b_spec,
      check_dependency_order_b_spec, (leqb_eq eqty eqty_eq), (leqb_eq eqtm eqtm_eq).
    intros [[[[size included] ordered] types] args]. exists names.
    split; [|split; [now apply presentation|now split]].
    apply NoDup_Permutation_bis; [now apply (contracts_rest_nodup Θ), contracted|exact size|exact included].
  - intros (names & order & ordered & -> & ->).
    unfold check_compact_contraction_b.
    rewrite recover_survivor_order_correct by (exact (Logic.proj1 contracted) || exact order).
    rewrite !andb_true_iff, Nat.leb_le, check_names_included_b_spec,
      check_dependency_order_b_spec, (leqb_eq eqty eqty_eq), (leqb_eq eqtm eqtm_eq).
    repeat split; try reflexivity.
    + rewrite (Permutation_length order). reflexivity.
    + intros x inside. exact (Permutation_in x order inside).
    + now apply presentation.
Qed.

Theorem check_context_contraction_b_spec Σ Θ Δ δ :
  definitions_ok Σ ->
  (check_context_contraction_b Σ Θ Δ δ = true <->
    derivable Σ (j_ctx Θ) /\
    exists st names, ct Θ st /\ Permutation (rest st) names /\
      contraction_presentation_order Θ st names /\
      Δ = compact_context Θ st names /\ δ = compact_arguments Θ st names).
Proof.
  intro checked. unfold check_context_contraction_b.
  rewrite andb_true_iff, (check_kernel_b_spec _ _ checked), existsb_exists.
  split.
  - intros [formed (st & listed & accepted)]. split; [exact formed|].
    apply (ct_all_spec pasting_b_complete) in listed as contracted.
    apply (check_compact_contraction_b_spec Σ Θ Δ δ st checked formed contracted) in accepted
      as (names & matches).
    exists st, names. now split.
  - intros [formed (st & names & contracted & matches)]. split; [exact formed|].
    exists st. split; [now apply (ct_all_spec pasting_b_complete)|].
    apply (check_compact_contraction_b_spec Σ Θ Δ δ st checked formed contracted).
    now exists names.
Qed.
