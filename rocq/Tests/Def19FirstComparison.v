From Stdlib Require Import Bool List.
From CaTTExp.Facts Require Import Def19SourceComparison.
From CaTTExp.Tests Require Import OverStar Def19FillerContextStages Def19FillerTargetTyping Def19TransportParameters Def19FillerRegistry Def19FillerArguments Def19FillerParameters Def19StageVerdicts Def19PlanarTargetTyping Def19DependentSourceTyping Def19DependentTargetTyping.
From CaTTExp.Facts Require Import KernelDecidable RegistrySound ResultTypeFormation
  EqualityTelescopeFormation CompleteSubstitution TermFormation Presupposition.
Import ListNotations.

Local Definition Σ := compact_filler_registry tt.
Local Definition Γ := Def19FillerArguments.fixture_context.

Definition short_first_e_parts (_ : unit) :=
  Def19StageVerdicts.admitted (source_change_admission tt) &&
  Def19StageVerdicts.admitted (opaque_filler_admission tt) &&
  Def19StageVerdicts.accepted (generic_e_source_acceptance tt) &&
  Def19StageVerdicts.accepted (generic_e_source_substitution_acceptance tt) &&
  Def19StageVerdicts.accepted (non_kappa_argument_acceptance tt) &&
  generic_target_matches_fixture tt.

Local Opaque check_kernel infer_kernel_result moved eqT transport check_kernel_definition.

Theorem short_first_e_parts_sound :
  short_first_e_parts tt = true ->
  definitions_ok Σ /\
  derivable Σ (prepared_e_stage tt 1) /\
  derivable Σ (j_sub Γ concrete_e_source_arguments generic_e_source_context) /\
  derivable Σ (j_sub Γ opaque_filler_arguments Def19FillerParameters.filler_context).
Proof.
  intro gates. unfold short_first_e_parts in gates.
  destruct (Logic.proj1 (andb_true_iff _ _) gates) as [g1 target_match].
  destruct (Logic.proj1 (andb_true_iff _ _) g1) as [g2 suffix].
  destruct (Logic.proj1 (andb_true_iff _ _) g2) as [g3 args].
  destruct (Logic.proj1 (andb_true_iff _ _) g3) as [g4 source].
  destruct (Logic.proj1 (andb_true_iff _ _) g4) as [source_admitted filler_admitted].
  apply Def19StageVerdicts.admitted_equiv in source_admitted, filler_admitted.
  apply Def19StageVerdicts.accepted_equiv in source, args, suffix.
  pose proof (check_kernel_definition_admitted [] (source_change_directed_declaration tt)
    no_definitions source_admitted) as source_registry.
  pose proof (check_kernel_definition_admitted [source_change_directed_declaration tt]
    (declared_opaque_filler tt) source_registry filler_admitted) as registry.
  change (definitions_ok Σ) in registry.
  pose proof (Def19PlanarTargetTyping.fixture_check_fine_sound [] _ no_definitions source) as source_template.
  pose proof (derivable_registry_extension [] Σ _ source_template) as generic_source.
  pose proof (Def19PlanarTargetTyping.fixture_check_fine_sound [] _ no_definitions args) as args_proof.
  pose proof (derivable_registry_extension [] Σ _ args_proof) as source_args.
  destruct (Def19StageVerdicts.target_readback_infers target_match) as [A inferred].
  pose proof (fixture_first_target_from_checker_parts A registry args suffix inferred target_match) as target.
  pose proof (Def19PlanarTargetTyping.fixture_infer_fine_sound _ _ _ _ registry
    (inferred : infer_kernel_result Σ Def19FillerParameters.filler_context
      (Def19FillerContextStages.generic_first_w tt) = inl A)) as generic_target.
  pose proof (Def19PlanarTargetTyping.fixture_check_fine_sound Σ
    (j_args Γ Def19FillerArguments.concrete_sub11 Def19FillerParameters.g11) registry suffix) as suffix_typed.
  pose proof (fixture_filler_substitution_from_parts Σ
    (term_context _ _ _ _ generic_target) suffix_typed source_args) as filler_args.
  split; [exact registry|]. split; [|exact (conj source_args filler_args)].
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ source_args generic_source)
    as concrete_source.
  pose proof (f_equal fst_ Def19DependentSourceTyping.source_boundary_instance) as first_subject.
  pose proof (f_equal pT Def19DependentSourceTyping.source_boundary_instance) as first_type.
  change (sub (at_ concrete_e_source_arguments) (fst_ (generic_e_source_pair tt)) =
    fst_ Def19DependentTargetTyping.T) in first_subject.
  change (sub_ty (at_ concrete_e_source_arguments) (pT (generic_e_source_pair tt)) =
    pT Def19DependentTargetTyping.T) in first_type.
  rewrite first_subject, first_type in concrete_source.
  rewrite Def19PlanarTargetTyping.first_target_subject_exact,
    Def19DependentSourceTyping.first_target_type_identified in target.
  rewrite Def19PlanarTargetTyping.first_stage_type_exact.
  change (derivable Σ (j_ty Γ (eqT (pT Def19DependentTargetTyping.T)
    (fst_ Def19DependentTargetTyping.T) Def19DependentTargetTyping.w))).
  exact (equality_type_formation_at_last_gap Σ Γ _ _ _
    (Logic.proj2 (term_presupposition Σ Γ _ _ registry target)) concrete_source target).
Qed.
