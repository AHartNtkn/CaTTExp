(* Separate the exact group into checker calls with independent Rocq reductions. *)
From CaTTExp.Tests Require Import Common TestCorpus VerifiedCorpus
  Def19TensorRegression Def19TensorFixtureCheck Def19FirstComparison Def19SecondComparison
  Def19DependentSourceTyping Def19TensorClosure Def19TensorPlacement Def19FillerRegistry
  Def19PlanarTargetTyping Def19FillerTargetTyping Def19StageVerdicts Def19TransportParameters
  Def19FillerArguments.
From CaTTExp.Checker Require Import Registry.
From CaTTExp.Facts Require Import RegistrySound KernelDecidable.
From CaTTExp.Tests Require Import Def19FillerContextStages Def19FillerParameters.
From CaTTExpVerification Require Import TensorReadback.

Definition tensor_gate n : Prop :=
  match n with
  | 0 => Def19StageVerdicts.admitted (source_change_admission tt) = true
  | 1 => opaque_body_is_variable (declared_opaque_filler tt) = false
  | 2 => check_kernel [source_change_directed_declaration tt]
      (j_ty (arity (declared_opaque_filler tt)) (result (declared_opaque_filler tt))) = fine
  | 3 => check_kernel [source_change_directed_declaration tt]
      (j_tm (arity (declared_opaque_filler tt)) (body (declared_opaque_filler tt))
        (result (declared_opaque_filler tt))) = fine
  | 4 => Def19StageVerdicts.accepted (generic_e_source_acceptance tt) = true
  | 5 => Def19StageVerdicts.accepted (non_kappa_argument_acceptance tt) = true
  | 6 => inferred_success = true
  | 7 => Def19StageVerdicts.accepted (generic_second_source_acceptance tt) = true
  | 8 => outer_type_alignment tt = true
  | 9 => outer_padding_readback tt = true
  | 10 => Def19StageVerdicts.accepted (outer_context_template_acceptance tt) = true
  | 11 => Def19StageVerdicts.accepted (outer_family_template_acceptance tt) = true
  | 12 => full_outer_placement_prepared tt = true
  | 13 => Def19TensorFixtureCheck.first_e_record_check tt = true
  | _ => False
  end.

(* Public inference returns the type of the canonical rule row on success. *)
Local Lemma inference_matches_rule_result Σ Γ t (observe : ty -> bool) :
  definitions_ok Σ ->
  (match infer_kernel_result Σ Γ t with inl _ => true | inr _ => false end) = true ->
  (match rule_tm Σ Γ t with Some (_, A) => observe A | None => false end) = true ->
  (match infer_kernel_result Σ Γ t with inl A => observe A | inr _ => false end) = true.
Proof.
  intros checked.
  pose proof (infer_kernel_result_correct Σ Γ t checked) as correct.
  destruct (infer_kernel_result Σ Γ t) as [A|failure]; [|discriminate].
  intros _ readback.
  assert (typed : derivable Σ (j_tm Γ t A)).
  { apply (Logic.proj2 (correct A)). reflexivity. }
  apply term_derivation_iff in typed as (ps & row & _).
  now rewrite row in readback.
Qed.

Lemma stage_fine_public Σ J :
  stage_check Σ J = fine -> check_kernel Σ J = fine.
Proof.
  intro pass.
  pose proof (VerifiedCorpus.stage_check_definitive Σ J) as exact_stage.
  rewrite pass in exact_stage. apply exact_stage. discriminate.
Qed.

Local Lemma callback_passes registry judgment run correspondence :
  run tt = fine ->
  mismatched_tests stage_matches_reusing true
    [fun _ => Check_corresponding_judgment registry judgment run correspondence] 0 = [].
Proof.
  intros accepted.
  change ((if verified_result true (run tt) then [] else [0]) = []).
  now rewrite accepted.
Qed.

Local Lemma accepts_definition earlier o :
  opaque_body_is_variable o = false ->
  check_kernel earlier (j_ty (arity o) (result o)) = fine ->
  check_kernel earlier (j_tm (arity o) (body o) (result o)) = fine ->
  Def19StageVerdicts.admitted (check_kernel_definition earlier o) = true.
Proof.
  intros nonvariable typed body_typed.
  unfold check_kernel_definition. now rewrite nonvariable, typed, body_typed.
Qed.

Local Opaque check_kernel declared_opaque_filler source_change_directed_declaration.
Local Opaque Def19StageVerdicts.admitted Def19StageVerdicts.accepted
  source_change_admission generic_e_source_acceptance
  non_kappa_argument_acceptance generic_target_matches_fixture generic_second_source_acceptance
  outer_type_alignment outer_padding_readback outer_context_template_acceptance
  outer_family_template_acceptance full_outer_placement_prepared Def19TensorFixtureCheck.first_e_record_check.

Local Lemma verdict_when_gate b (fallback : result_) :
  b = true -> (if b then fine else fallback) = fine.
Proof. now intros ->. Qed.

Local Opaque check_kernel_definition check_kernel infer_kernel_result rule_tm.
Local Transparent source_change_admission.

Local Lemma fixture_registry_checked :
  tensor_gate 0 -> tensor_gate 1 -> tensor_gate 2 ->
  check_kernel [source_change_directed_declaration tt] (j_tm (arity (declared_opaque_filler tt))
    (body (declared_opaque_filler tt)) (result (declared_opaque_filler tt))) = fine ->
  definitions_ok (compact_filler_registry tt).
Proof.
  cbn [tensor_gate]. intros gate_00 gate_01 gate_02 gate_03.
  assert (admitted : source_change_admission tt = registry_ok).
  { exact (Logic.proj1 (Def19StageVerdicts.admitted_equiv (source_change_admission tt)) gate_00). }
  change (check_kernel_definition [] (source_change_directed_declaration tt) = registry_ok) in admitted.
  pose proof (check_kernel_definition_admitted [] (source_change_directed_declaration tt)
    no_definitions admitted) as source.
  pose proof (accepts_definition [source_change_directed_declaration tt]
    (declared_opaque_filler tt) gate_01 gate_02 gate_03) as filler.
  exact (check_kernel_definition_admitted [source_change_directed_declaration tt]
    (declared_opaque_filler tt) source
    (Logic.proj1 (Def19StageVerdicts.admitted_equiv
      (check_kernel_definition [source_change_directed_declaration tt] (declared_opaque_filler tt))) filler)).
Qed.

Local Opaque source_change_admission.
Theorem exact_tensor_stage_from_gates :
  tensor_gate 0 ->
  tensor_gate 1 ->
  tensor_gate 2 ->
  tensor_gate 3 ->
  tensor_gate 4 ->
  tensor_gate 5 ->
  tensor_gate 6 ->
  tensor_gate 7 ->
  tensor_gate 8 ->
  tensor_gate 9 ->
  tensor_gate 10 ->
  tensor_gate 11 ->
  tensor_gate 12 ->
  tensor_gate 13 ->
  rule_result_readback = true ->
  mismatched_tests stage_matches_reusing true (exact_el_tensor_group tt) 0 = [].
Proof.
  intros gate_00 gate_01 gate_02 gate_03 gate_04 gate_05 gate_06 gate_07
    gate_08 gate_09 gate_10 gate_11 gate_12 gate_13 gate_14.
  cbn [tensor_gate] in *.
  assert (gate_06_public : generic_target_matches_fixture tt = true).
  { change ((match generic_target_inference tt with
        | inl A => fixture_readback A
        | inr _ => false end) = true).
    exact (inference_matches_rule_result (compact_filler_registry tt) filler_context
      (Def19FillerContextStages.generic_first_w tt) fixture_readback
      (fixture_registry_checked gate_00 gate_01 gate_02 gate_03) gate_06 gate_14). }
  assert (admitted : Def19StageVerdicts.admitted (opaque_filler_admission tt) = true).
  { unfold opaque_filler_admission. now apply accepts_definition. }
  assert (parts : full_el_tensor_exact_parts tt = true).
  { unfold full_el_tensor_exact_parts, short_first_e_parts.
    let rec prove := lazymatch goal with
      | |- andb _ _ = true => apply (Logic.proj2 (Bool.andb_true_iff _ _)); split; prove
      | _ => assumption
      end in prove. }
  assert (accepted : check_full_el_tensor_exact tt = fine).
  { unfold check_full_el_tensor_exact.
    exact (verdict_when_gate (full_el_tensor_exact_parts tt)
      (check_kernel (compact_filler_registry tt) (full_el_tensor_exact_judgment tt)) parts). }
  cbn [exact_el_tensor_group].
  now apply callback_passes.
Qed.
