From Stdlib Require Import Bool List.
From CaTTExp.Checker Require Import Registry.
From CaTTExp.Tests Require Import OverStar Def19TransportParameters Def19FillerParameters Def19FillerRegistry Def19FillerContextStages Def19FillerTargetTyping Def19FillerArguments Def19PlanarTargetTyping Def19StageVerdicts Def19DependentTargetTyping Def19DependentSourceTyping.
From CaTTExp.Facts Require Import KernelDecidable EqualityTelescopeFormation StructurePairComparisonActions StructurePairInstantiation
  ResultTypeFormation DisplaySignatureFields Presupposition TermFormation.
Import ListNotations.

Local Definition Σ := compact_filler_registry tt.
Local Definition Γ := Def19FillerArguments.fixture_context.

Local Opaque check_kernel infer_kernel_result moved eqT transport.

Local Lemma second_boundary_base_exact :
  let t := wk_pair 1 Def19DependentTargetTyping.T in
  (pS t)[^ [wk 1 Def19DependentTargetTyping.w]] = Def19DependentTargetTyping.second_target_expected.
Proof.
  cbn [wk_pair pS].
  rewrite DisplaySignatureFields.weaken_instantiated_boundary.
  rewrite <- Def19DependentTargetTyping.concrete_body_expected_exact.
  apply f_equal.
  rewrite Def19DependentTargetTyping.exact_e_transport_shape.
  unfold Def19DependentTargetTyping.concrete_arrow at 1.
  rewrite Def19DependentTargetTyping.transport_two_equation_boundary.
  fold Def19DependentTargetTyping.concrete_arrow.
  rewrite StructurePairInstantiation.instantiate_eq_snd_over.
  unfold Def19DependentTargetTyping.concrete_body.
  exact (f_equal2 (fun l r => eq_snd l r Def19DependentTargetTyping.w)
    (StructurePairComparisonActions.sub_pair_empty _) (StructurePairComparisonActions.sub_pair_empty _)).
Qed.

Local Lemma second_e_premises_suffice :
  definitions_ok Σ ->
  derivable Σ (prepared_e_type_premise tt 2 1) ->
  derivable Σ (prepared_e_type_premise tt 2 2) ->
  derivable Σ (prepared_e_stage tt 2).
Proof.
  intros registry source target.
  rewrite Def19DependentSourceTyping.second_source_subject_exact in source.
  rewrite Def19DependentTargetTyping.second_target_subject_exact in target.
  rewrite Def19DependentTargetTyping.second_stage_type_exact.
  unfold Def19DependentTargetTyping.exact_second_stage_type, eq_snd_over, eq_snd.
  cbn [wk_pair pT pS fst_ snd_].
  pose proof second_boundary_base_exact as base. cbn [wk_pair pS] in base.
  rewrite base.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition Σ _ _ _ registry target)).
  - exact source.
  - exact target.
Qed.

Local Transparent eqT.
Local Lemma first_target_from_declaration :
  derivable Σ (prepared_e_stage tt 1) ->
  derivable Σ (prepared_e_type_premise tt 1 2).
Proof.
  rewrite Def19PlanarTargetTyping.first_stage_type_exact,
    Def19PlanarTargetTyping.first_target_subject_exact.
  unfold Def19PlanarTargetTyping.first_stage_type, Def19PlanarTargetTyping.first_stage_base, eqT, eq_.
  intro typed. exact (Logic.proj2 (typed_cell_endpoints Σ _ _ _ _ _ _ typed)).
Qed.

Theorem second_e_from_first_derivations :
  definitions_ok Σ ->
  derivable Σ (prepared_e_stage tt 1) ->
  derivable Σ (j_sub Γ concrete_e_source_arguments generic_e_source_context) ->
  derivable Σ (j_sub Γ opaque_filler_arguments filler_context) ->
  generic_second_source_acceptance tt = fine ->
  derivable Σ (prepared_e_stage tt 2).
Proof.
  intros registry first source_args filler_args source_checked.
  apply second_e_premises_suffice; [exact registry| |].
  - apply fixture_second_source_from_template; try assumption.
    now apply first_target_from_declaration.
  - exact (second_target_from_filler_substitution registry first filler_args
      second_target_body_readback_exact).
Qed.
