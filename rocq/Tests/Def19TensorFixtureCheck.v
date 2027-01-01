From Stdlib Require Import List Bool Lia.
From CaTTExp.Tests Require Import OverStar Def19FillerRegistry Def19RecordedTensor Def19StageVerdicts Def19SecondComparison Def19DependentSourceTyping Def19DependentTargetTyping Def19TensorClosure Def19FillerTargetTyping Def19FirstComparison Def19TensorPlacement Def19PlanarTargetTyping Def19FillerContextStages Def19FillerClassifier Def19TensorShape.
From CaTTExp.Facts Require Import KernelDecidable SourceSubstitution Presupposition
  Equality TermFormation FreeVariableTestsCorrect UnaryArrowTransport RuleWidths.
From CaTTExp.Checker Require Import FreeVariableTests.
Import ListNotations.

Local Definition Σ := compact_filler_registry tt.
Local Definition P := Def19TensorClosure.P.
Local Definition terminal := Def19TensorClosure.terminal.

Local Fixpoint fast_source_record es t :=
  match es with
  | [] => None
  | e :: rest =>
      if fast_over_last (entry_size e) t
      then fast_source_record rest (unwk (entry_size e) t)
      else Some (length es)
  end.

Local Lemma fast_source_record_exact es t :
  fast_source_record es t = shortest es t.
Proof.
  revert t. induction es as [|e rest IH]; intro t; cbn [fast_source_record shortest].
  - reflexivity.
  - rewrite fast_over_last_eq. destruct (over_last (entry_size e) t); auto.
Qed.

Local Definition e_transport_source :=
  let E := fam_total Def19DependentTargetTyping.F in
  let p := fam_map Def19DependentTargetTyping.F in
  let H := Def19DependentTargetTyping.H in let Q := Def19DependentTargetTyping.Q in
  pull E (Q 0) Def19DependentTargetTyping.X p
    (thenm (Q 0) (H 0) Def19DependentTargetTyping.X (Q 1) (H 2)).

Local Lemma transport_arrow_eq_input s G W X a b u v z :
  let A := cell Eq 0 (cell To 0 (maps [W] X) a b) u v in
  let F := Fam Cart s G in
  inputs (view (pT (transport 2 F (view A) z))) =
    [pull (fam_total F) W X (fam_map F) b].
Proof. reflexivity. Qed.

Local Lemma fixture_source_shape :
  inputs (view (pT Def19DependentTargetTyping.T)) = [e_transport_source].
Proof.
  rewrite Def19DependentTargetTyping.exact_e_transport_shape.
  unfold Def19DependentTargetTyping.concrete_arrow, Def19DependentTargetTyping.F,
    Def19FillerArguments.fixture_F, unary_arrow, fam, e_transport_source.
  apply transport_arrow_eq_input.
Qed.

Local Definition first_e_record_check (_ : unit) :=
  match fast_source_record Def19FillerClassifier.fullness_e e_transport_source with
  | Some i => i =? 2
  | None => false
  end.

Local Lemma first_e_record_check_sound :
  first_e_record_check tt = true ->
  P = full_tensor_fixture Def19TensorClosure.w Def19TensorClosure.c.
Proof.
  unfold first_e_record_check. rewrite fast_source_record_exact.
  destruct (shortest Def19FillerClassifier.fullness_e e_transport_source) as [i|] eqn:record; [|discriminate].
  intro accepted. apply Nat.eqb_eq in accepted. subst i.
  unfold P, Def19TensorClosure.P, recorded_full_tensor_fixture, full_tensor_fixture, valued_by.
  fold Def19DependentTargetTyping.T. rewrite fixture_source_shape. cbn [map hd]. now rewrite record.
Qed.

Definition full_el_tensor_exact_judgment (_ : unit) :=
  j_tm terminal (gen (full_tensor_fixture Def19TensorClosure.w Def19TensorClosure.c) 0) star.

Local Lemma fixture_signature_context_last :
  exists initial, sg_ctx (entries P) = initial ++ [star].
Proof.
  unfold P, Def19TensorClosure.P, recorded_full_tensor_fixture.
  change (exists initial, sg_ctx (entries (tensor_fixture_at Def19TensorClosure.e_prefix)) =
    initial ++ [star]).
  rewrite Def19TensorClosure.outer_types_exact.
  exists (Def19TensorClosure.outer_types Def19TensorClosure.e_prefix ++ firstn 14 (sg_ctx Def19TensorClosure.e_prefix)).
  assert (old : sg_ctx Def19TensorClosure.e_prefix = firstn 14 (sg_ctx Def19TensorClosure.e_prefix) ++ [star]).
  { reflexivity. }
  now rewrite old at 1; rewrite app_assoc.
Qed.

Local Opaque check_kernel P.

Local Lemma fixture_carrier_from_signature :
  first_or_last P ->
  derivable Σ (j_ctx (sg_ctx (entries P) ++ terminal)) ->
  Forall (derivable Σ) (entry_premises terminal (entries P)) ->
  derivable Σ (j_tm terminal (gen P 0) star).
Proof.
  intros place context family.
  destruct fixture_signature_context_last as [initial shape].
  pose proof (sg_ctx_length (entries P)) as width.
  change (length (sg_ctx (entries P)) = sg_size P) in width.
  rewrite shape, length_app in width. cbn [length] in width.
  assert (index : (0 <? sg_size P) = true) by (apply Nat.ltb_lt; lia).
  apply term_derivation_iff. exists (j_side (s_signature P) :: sg_ok terminal P). split.
  - cbn [rule_tm]. rewrite index, shape.
    replace (sg_size P - 1 - 0) with (length initial) by lia.
    rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity.
  - constructor.
    + eapply derive; [apply r_side; exact place|constructor].
    + unfold sg_ok. now constructor.
Qed.

Local Lemma e_context_from_declarations :
  derivable Σ (prepared_e_stage tt 1) -> derivable Σ (prepared_e_stage tt 2) ->
  derivable Σ (j_ctx Def19TensorClosure.exact_old_context).
Proof.
  rewrite Def19PlanarTargetTyping.first_stage_type_exact, Def19DependentTargetTyping.second_stage_type_exact.
  intros first second. rewrite <- Def19TensorClosure.boxed_old_context.
  eapply derive; [apply r_ext | now constructor].
Qed.

Definition full_el_tensor_exact_parts (_ : unit) :=
  short_first_e_parts tt &&
  Def19StageVerdicts.accepted (generic_second_source_acceptance tt) &&
  outer_type_alignment tt &&
  outer_padding_readback tt &&
  Def19StageVerdicts.accepted (outer_context_template_acceptance tt) &&
  Def19StageVerdicts.accepted (outer_family_template_acceptance tt) &&
  full_outer_placement_prepared tt &&
  first_e_record_check tt.

Local Lemma full_el_tensor_exact_judgment_recorded :
  first_e_record_check tt = true ->
  full_el_tensor_exact_judgment tt = j_tm terminal (gen P 0) star.
Proof.
  intro checked. unfold full_el_tensor_exact_judgment.
  now rewrite <- (first_e_record_check_sound checked).
Qed.

Theorem full_el_tensor_exact_parts_sound :
  full_el_tensor_exact_parts tt = true ->
  definitions_ok Σ /\ derivable Σ (full_el_tensor_exact_judgment tt).
Proof.
  intro gates. unfold full_el_tensor_exact_parts in gates.
  destruct (Logic.proj1 (andb_true_iff _ _) gates) as [a record_].
  destruct (Logic.proj1 (andb_true_iff _ _) a) as [b placement].
  destruct (Logic.proj1 (andb_true_iff _ _) b) as [d families].
  destruct (Logic.proj1 (andb_true_iff _ _) d) as [e context].
  destruct (Logic.proj1 (andb_true_iff _ _) e) as [f padding].
  destruct (Logic.proj1 (andb_true_iff _ _) f) as [g alignment].
  destruct (Logic.proj1 (andb_true_iff _ _) g) as [first_checked second_source].
  apply Def19StageVerdicts.accepted_equiv in second_source, context, families.
  destruct (short_first_e_parts_sound first_checked) as (registry & first & source_args & filler_args).
  pose proof (second_e_from_first_derivations registry first source_args filler_args second_source) as second.
  assert (target_match : generic_target_matches_fixture tt = true).
  { unfold short_first_e_parts in first_checked.
    exact (Logic.proj2 (Logic.proj1 (andb_true_iff _ _) first_checked)). }
  split; [exact registry|]. rewrite (full_el_tensor_exact_judgment_recorded record_).
  apply fixture_carrier_from_signature.
  - exact (full_outer_placement_prepared_sound registry target_match placement).
  - exact (outer_context_from_template registry first second context alignment padding).
  - pose proof (Def19PlanarTargetTyping.fixture_check_fine_sound [] _ no_definitions context) as generic.
    pose proof (derivable_registry_extension [] Σ _ generic) as generic_registered.
    apply outer_families_from_template; [exact registry| | |exact families].
    + exact (context_suffix Σ _ _ generic_registered).
    + exact (e_context_from_declarations first second).
Qed.

Definition check_full_el_tensor_exact (_ : unit) :=
  if full_el_tensor_exact_parts tt then fine else
  check_kernel Σ (full_el_tensor_exact_judgment tt).

Theorem check_full_el_tensor_exact_correspondence :
  check_full_el_tensor_exact tt = check_kernel Σ (full_el_tensor_exact_judgment tt).
Proof.
  unfold check_full_el_tensor_exact.
  destruct (full_el_tensor_exact_parts tt) eqn:gates; [|reflexivity].
  destruct (full_el_tensor_exact_parts_sound gates) as [registry checked].
  pose proof (Logic.proj2 (check_kernel_b_spec _ _ registry) checked) as accepted.
  change (Def19StageVerdicts.accepted (check_kernel Σ (full_el_tensor_exact_judgment tt)) = true) in accepted.
  symmetry. exact (Logic.proj1 (Def19StageVerdicts.accepted_equiv _) accepted).
Qed.
