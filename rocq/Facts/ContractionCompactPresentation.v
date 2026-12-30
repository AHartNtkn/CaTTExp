(* Declaration and endpoint comparisons for a common survivor order. *)
From CaTTExp.Kernel Require Import CompactContext Rules Scope.
From CaTTExp.Facts Require Import ContractionChecks ContractionCompactContext
  ContractionNameSupport ContractionRank ContractionSurvivorSupport
  ContractionTypedAgreement ContractionTypedSupport RenamingSyntax ScopeTraversal
  Substitution TypingScope.

Definition compact_survivor_renaming (names : list nat) (i : nat) :=
  nth i names i.

Lemma compact_survivor_renaming_at names i x :
  nth_error names i = Some x -> compact_survivor_renaming names i = x.
Proof. apply nth_error_nth. Qed.

Local Lemma compact_name_roundtrip names x :
  In x names ->
  compose_sub (compact_name names) (surviving_name names) x = var x.
Proof.
  intros present.
  destruct (surviving_name_index_exists names x present) as [i found].
  unfold compose_sub, compact_name. rewrite found.
  change (var (compact_survivor_renaming names i) = var x).
  rewrite (compact_survivor_renaming_at names i x); [reflexivity|].
  now apply surviving_name_index_lookup.
Qed.

Local Lemma surviving_name_index_at names i x :
  NoDup names -> nth_error names i = Some x ->
  surviving_name_index x names = Some i.
Proof.
  revert i. induction names as [|y names IH]; intros [|i] distinct found; try discriminate.
  - cbn in found. injection found as <-. cbn [surviving_name_index]. now rewrite Nat.eqb_refl.
  - inversion distinct as [|? ? fresh tail_distinct]; subst.
    cbn [nth_error] in found.
    assert (different : x <> y).
    { intros ->. apply fresh. now apply nth_error_In in found. }
    cbn [surviving_name_index].
    now rewrite (Logic.proj2 (Nat.eqb_neq _ _) different), (IH i tail_distinct found).
Qed.

Lemma compact_type_roundtrip n names A :
  scoped_ty n A -> List.incl (ty_names n A) names ->
  A = ren_ty (compact_survivor_renaming names) (sub_ty (compact_name names) A).
Proof.
  intros scoped supported. symmetry. rewrite ren_ty_as_sub.
  change (sub_ty (surviving_name names) (sub_ty (compact_name names) A) = A).
  rewrite (sub_ty_comp _ _ _ (compose_sub (compact_name names) (surviving_name names)))
    by reflexivity.
  transitivity (sub_ty var A); [|now apply sub_ty_identity].
  apply (substitute_agree_on_ty_names n); [exact scoped|].
  intros x used. now apply compact_name_roundtrip, supported.
Qed.

Lemma compact_term_roundtrip n names t :
  scoped_tm n t -> List.incl (tm_names n t) names ->
  t = ren (compact_survivor_renaming names) (sub (compact_name names) t).
Proof.
  intros scoped supported. symmetry. rewrite ren_tm_as_sub.
  change (sub (surviving_name names) (sub (compact_name names) t) = t).
  rewrite (sub_tm_comp _ _ _ (compose_sub (compact_name names) (surviving_name names)))
    by reflexivity.
  transitivity (sub var t); [|now apply sub_tm_identity].
  apply (substitute_agree_on_tm_names n); [exact scoped|].
  intros x used. now apply compact_name_roundtrip, supported.
Qed.

Lemma compact_survivor_type D st names i x :
  scoped_ctx 0 D -> scoped_state D st ->
  NoDup names -> compact_dependency_order (current_dependencies D st) names ->
  nth_error names i = Some x ->
  now D st x =
    ren_ty (compact_survivor_renaming names) (tyat (compact_context D st names) i).
Proof.
  intros ctx state distinct order found.
  rewrite (compact_type_lookup D st names x i ctx state distinct order
    (surviving_name_index_at names i x distinct found)).
  apply (compact_type_roundtrip (length D)); [now apply now_scoped|].
  apply nth_error_In in found.
  change (List.incl (current_dependencies D st x) names).
  induction names as [|y names IH]; [contradiction|].
  destruct order as [older tail].
  inversion distinct as [|? ? fresh tail_distinct]; subst.
  intros d used. right. destruct found as [<-|inside].
  - now apply older.
  - exact (IH tail_distinct tail inside d used).
Qed.

Lemma compact_endpoint_image D st names endpoint :
  scoped_state D st -> survivor_support D st ->
  List.incl (rest st) names -> scoped_tm (length D) endpoint ->
  sub (kappa st) endpoint =
    ren (compact_survivor_renaming names)
      (sub (compact_name names) (sub (kappa st) endpoint)).
Proof.
  intros state support survives scoped.
  apply (compact_term_roundtrip (length D)).
  - eapply substitute_tm_scope; eassumption.
  - intros x used.
    apply (names_after_term_substitution _ _ _ _ scoped) in used.
    apply in_flat_map in used as (i & source & image).
    apply survives. apply (support i); [|exact image].
    apply filter_In in source as [range _].
    apply in_seq in range. lia.
Qed.

Theorem formed_contraction_compact_presentation Σ D st names :
  definitions_ok Σ -> derivable Σ (j_ctx D) -> ct D st ->
  Permutation (rest st) names ->
  compact_dependency_order (current_dependencies D st) names ->
  (forall i, i < length names ->
    now D st (compact_survivor_renaming names i) =
      ren_ty (compact_survivor_renaming names) (tyat (compact_context D st names) i)) /\
  (forall endpoint, scoped_tm (length D) endpoint ->
    sub (kappa st) endpoint =
      ren (compact_survivor_renaming names)
        (sub (compact_name names) (sub (kappa st) endpoint))).
Proof.
  intros checked formed contracted reorder order.
  pose proof (checked_context_scope Σ checked D formed) as ctx.
  destruct (ranked_prefixes_from_endpoint_closure Σ D st formed ctx
    (formed_contraction_endpoint_closure Σ D checked formed) (Logic.proj1 (Logic.proj1 contracted)))
    as [state _].
  split.
  - intros i inside.
    apply compact_survivor_type; try assumption.
    + apply (Permutation_NoDup reorder).
      exact (contracts_rest_nodup D st (Logic.proj1 contracted)).
    + apply nth_error_nth'. exact inside.
  - intros endpoint scoped. apply (compact_endpoint_image D st names endpoint); try assumption.
    + exact (formed_contraction_survivor_support Σ D st checked formed contracted).
    + intros x present. exact (Permutation_in x reorder present).
Qed.

Lemma compact_type_image D st names A :
  scoped_state D st -> survivor_support D st ->
  List.incl (rest st) names -> scoped_ty (length D) A ->
  sub_ty (kappa st) A =
    ren_ty (compact_survivor_renaming names)
      (sub_ty (compact_name names) (sub_ty (kappa st) A)).
Proof.
  intros state support survives scoped.
  apply (compact_type_roundtrip (length D)).
  - eapply substitute_ty_scope; eassumption.
  - intros x used.
    apply (names_after_type_substitution _ _ _ _ scoped) in used.
    apply in_flat_map in used as (i & source & image).
    apply survives. apply (support i); [|exact image].
    apply filter_In in source as [range _].
    apply in_seq in range. lia.
Qed.

Lemma compact_survivor_renaming_enumerates names :
  map (compact_survivor_renaming names) (seq 0 (length names)) = names.
Proof.
  apply nth_ext with (d := 0) (d' := 0).
  - now rewrite length_map, length_seq.
  - intros i bound. rewrite length_map, length_seq in bound.
    rewrite (nth_indep _ 0 (compact_survivor_renaming names 0)) by
      now rewrite length_map, length_seq.
    rewrite map_nth, seq_nth by exact bound.
    unfold compact_survivor_renaming. now apply nth_indep.
Qed.
