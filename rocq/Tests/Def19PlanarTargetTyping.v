From CaTTExp.Tests Require Import OverStar Def19FillerArguments Def19FillerRegistry Def19TransportParameters Def19FillerTargetTyping Def19FillerContextStages Def19RecordedTensor Def19FillerParameters.
From CaTTExp.Facts Require Import KernelDecidable Presupposition.
From CaTTExp.Facts Require Import TermFormation.

Local Lemma fixture_check_fine_sound Σ J :
  definitions_ok Σ -> check_kernel Σ J = fine -> derivable Σ J.
Proof.
  intros checked fine_. pose proof (check_kernel_correct Σ J checked) as correct.
  now rewrite fine_ in correct.
Qed.

Local Lemma fixture_infer_fine_sound Σ Γ t A :
  definitions_ok Σ -> infer_kernel_result Σ Γ t = inl A -> derivable Σ (j_tm Γ t A).
Proof.
  intros checked fine_. pose proof (infer_kernel_result_correct Σ Γ t checked) as correct.
  rewrite fine_ in correct. apply (Logic.proj2 (correct A)). reflexivity.
Qed.

Local Opaque check_kernel infer_kernel_result.
Theorem fixture_target_from_checker_parts A :
  definitions_ok (compact_filler_registry tt) ->
  generic_e_source_substitution_acceptance tt = fine ->
  non_kappa_argument_acceptance tt = fine ->
  generic_target_inference tt = inl A ->
  derivable (compact_filler_registry tt)
    (j_tm Def19FillerArguments.fixture_context (recorded_first tt) (sub_ty (at_ opaque_filler_arguments) A)).
Proof.
  intros registry source suffix inferred.
  pose proof (fixture_check_fine_sound [] (j_sub Def19FillerArguments.fixture_context
    concrete_e_source_arguments generic_e_source_context) no_definitions source) as source_typed.
  pose proof (derivable_registry_extension _ (compact_filler_registry tt) _ source_typed) as source_registered.
  pose proof (fixture_check_fine_sound _ (j_args Def19FillerArguments.fixture_context
    Def19FillerArguments.concrete_sub11 Def19FillerParameters.g11) registry suffix) as suffix_typed.
  pose proof (fixture_infer_fine_sound _ filler_context (Def19FillerContextStages.generic_first_w tt) A registry inferred) as generic.
  apply target_from_concrete_substitution; [exact registry|exact generic|].
  apply fixture_filler_substitution_from_parts; [|exact suffix_typed|exact source_registered].
  exact (term_context _ _ _ _ generic).
Qed.

From CaTTExp.Facts Require Import PreparedOverCellTypes SharedTermSubstitution.
From CaTTExp.Tests Require Import Def19FillerClassifier.
From CaTTExp.Facts Require Import SharedPullbackSignature SharedArgumentSubstitution Equality.

Local Definition first_stage_type :=
  let t := cell_transport Def19FillerClassifier.fullness_e in
  eqT (pT t) (fst_ t) (recorded_first tt).

Local Definition first_stage_base :=
  ty_of (last_gap (view (pT (cell_transport Def19FillerClassifier.fullness_e)))).

Local Lemma first_stage_type_exact :
  prepared_e_stage tt 1 = j_ty Def19FillerArguments.fixture_context first_stage_type.
Proof.
  unfold prepared_e_stage, first_stage_type. cbn zeta.
  rewrite Def19FillerContextStages.prepared_first_type_exact.
  rewrite prepared_cell_declaration_types_with_arguments_exact, prepare_instantiated_argument_exact.
  rewrite (prepared_cell_declaration_types_exact _ _ _ [] (Some 2)).
  cbn [List.map List.nth part_ty cell_over].
  unfold recorded_first, Def19FillerContextStages.generic_first_w, Def19FillerContextStages.fixture_arguments.
  now rewrite shared_sub_tm_eq.
Qed.

Local Lemma first_target_subject_exact :
  prepared_e_type_premise tt 1 2 = j_tm Def19FillerArguments.fixture_context
    (recorded_first tt) first_stage_base.
Proof.
  unfold prepared_e_type_premise. rewrite first_stage_type_exact.
  unfold first_stage_type, first_stage_base, eqT, eq_. reflexivity.
Qed.

Theorem fixture_first_target_from_checker_parts A :
  definitions_ok (compact_filler_registry tt) ->
  generic_e_source_substitution_acceptance tt = fine ->
  non_kappa_argument_acceptance tt = fine ->
  generic_target_inference tt = inl A ->
  generic_target_matches_fixture tt = true ->
  derivable (compact_filler_registry tt) (prepared_e_type_premise tt 1 2).
Proof.
  intros registry source suffix inferred matches.
  unfold generic_target_matches_fixture in matches.
  rewrite inferred, first_target_subject_exact in matches.
  apply eqty_eq in matches. rewrite shared_sub_ty_eq in matches.
  rewrite first_target_subject_exact.
  exact (eq_ind _ (fun T => derivable (compact_filler_registry tt)
    (j_tm Def19FillerArguments.fixture_context (recorded_first tt) T))
    (fixture_target_from_checker_parts A registry source suffix inferred) _ matches).
Qed.
