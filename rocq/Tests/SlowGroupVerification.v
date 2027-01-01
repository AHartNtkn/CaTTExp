(* Prove the staged verdict for the original test list from checked slices. *)
From CaTTExp.Tests Require Import Common TestCorpus VerifiedCorpus CoreSliceMorphisms OverStar.
From CaTTExp.Facts Require Import CheckedContractionReuse SharedOperationSymbols
  MorphismContractionComputation.
From Stdlib Require Import List Bool PeanoNat Lia.

Lemma stage_passes_from_members expected tests :
  (forall i t, nth_error tests i = Some t -> stage_matches_reusing expected t = true) ->
  forall n, mismatched_tests stage_matches_reusing expected tests n = [].
Proof.
  induction tests as [|head tail IH]; intros passed n; [reflexivity|].
  cbn [mismatched_tests].
  rewrite (passed 0 head eq_refl).
  apply IH. intros i t found. exact (passed (S i) t found).
Qed.

Definition stage_case suite group i :=
  match nth_error (suite tt) group with
  | Some (expected, tests) =>
      match nth_error (tests tt) i with
      | Some t => stage_matches_reusing expected t
      | None => false
      end
  | None => false
  end.

(* A proof of every index below the actual width. Keep the individual
   computations out of the proof that assembles their results. *)
Inductive stage_cases_before suite group : nat -> Prop :=
| stage_cases_empty : stage_cases_before suite group 0
| stage_cases_extend n :
    stage_cases_before suite group n ->
    stage_case suite group n = true ->
    stage_cases_before suite group (S n).

Lemma stage_cases_before_exact suite group count :
  stage_cases_before suite group count ->
  forall i, i < count -> stage_case suite group i = true.
Proof.
  intros checked. induction checked as [|n prefix IH next]; intros i bound.
  - lia.
  - destruct (Nat.eq_dec i n) as [-> | different].
    + exact next.
    + apply IH. lia.
Qed.

Lemma stage_tests_from_checked_cases suite group expected tests count :
  nth_error (suite tt) group = Some (expected, tests) ->
  length (tests tt) = count ->
  stage_cases_before suite group count ->
  mismatched_tests stage_matches_reusing expected (tests tt) 0 = [].
Proof.
  intros selected width checked.
  apply stage_passes_from_members. intros i t found.
  assert (in_range : i < count).
  { rewrite <- width. apply nth_error_Some. now rewrite found. }
  pose proof (stage_cases_before_exact _ _ _ checked i in_range) as passed.
  unfold stage_case in passed. now rewrite selected, found in passed.
Qed.

Local Lemma staged_premise_passes ps J0 :
  prepared_premises_b [] ps = true ->
  In J0 ps ->
  stage_matches_reusing true (J J0) = true.
Proof.
  intros checked member.
  unfold prepared_premises_b in checked.
  apply forallb_forall with (x := J0) in checked; [|exact member].
  change (verified_result true (reuse_stage [] J0) = true).
  destruct (reuse_stage [] J0); cbn in *; congruence.
Qed.

Local Lemma staged_target_passes Γ E ps width types row suffix target
    (prepared : prepare_contraction Γ E = Some (ps, width, types, row, suffix)) :
  prepared_premises_b [] ps = true ->
  (match target with None => True | Some i => i < width end) ->
  stage_matches_reusing true
    (fun _ => Check_prepared_target Γ E ps width types row suffix target
      (make_prepared_reuse [] Γ E ps width types row suffix no_definitions prepared)) = true.
Proof.
  intros checked bound.
  change (verified_result true
    (VerifiedCorpus.stage_check_reusing_target Γ E ps width types row suffix target
      (make_prepared_reuse [] Γ E ps width types row suffix no_definitions prepared)) = true).
  unfold VerifiedCorpus.stage_check_reusing_target, checked_prepared_target.
  cbn [make_prepared_reuse reuse_delay CheckedContractionReuse.delay_checked_premises
    CheckedContractionReuse.force_checked_premises SharedOperationSymbols.force SharedOperationSymbols.delay].
  rewrite checked.
  destruct target as [i|]; [apply Nat.ltb_lt in bound; now rewrite bound|reflexivity].
Qed.

Lemma successful_prepared_contraction_stage Γ E ps width types row suffix
    (prepared : prepare_contraction Γ E = Some (ps, width, types, row, suffix)) :
  prepared_premises_b [] ps = true ->
  forall offset,
  mismatched_tests stage_matches_reusing true
    (Common.contraction_tests_from Γ E (Some (ps, width, types, row, suffix)) prepared)
    offset = [].
Proof.
  intros checked.
  apply stage_passes_from_members.
  intros i t found. apply nth_error_In in found.
  cbn [Common.contraction_tests_from] in found.
  apply in_app_or in found as [premise | target].
  - apply in_map_iff in premise as [J0 [<- member]].
    now apply staged_premise_passes with (ps := ps).
  - destruct target as [<- | component].
    + now apply staged_target_passes.
    + apply in_map_iff in component as [index [<- enumerated]].
      apply staged_target_passes; [exact checked|].
      apply in_rev in enumerated. apply in_seq in enumerated. lia.
Qed.

Definition contraction_premises_pass Γ E :=
  match prepare_contraction Γ E with
  | Some (ps, _, _, _, _) => prepared_premises_b [] ps
  | None => false
  end.

Local Lemma selected_contraction_stage Γ E selected
    (prepared : prepare_contraction Γ E = selected) :
  (match selected with Some (ps, _, _, _, _) => prepared_premises_b [] ps | None => false end) = true ->
  forall offset, mismatched_tests stage_matches_reusing true
    (Common.contraction_tests_from Γ E selected prepared) offset = [].
Proof.
  destruct selected as [[[[[ps width] types] row] suffix]|]; [|discriminate].
  apply successful_prepared_contraction_stage.
Qed.

Lemma contraction_premises_pass_stage Γ E :
  contraction_premises_pass Γ E = true ->
  forall offset, mismatched_tests stage_matches_reusing true (contraction_ok Γ E) offset = [].
Proof.
  apply (selected_contraction_stage Γ E (prepare_contraction Γ E) eq_refl).
Qed.

Lemma mismatch_chunks_pass expected first second offset :
  mismatched_tests stage_matches_reusing expected first offset = [] ->
  mismatched_tests stage_matches_reusing expected second (offset + length first) = [] ->
  mismatched_tests stage_matches_reusing expected (first ++ second) offset = [].
Proof.
  revert offset. induction first as [|t first IH]; intros offset passes rest.
  - cbn [length app]. now rewrite Nat.add_0_r in rest.
  - cbn [length mismatched_tests app] in *.
    destruct (stage_matches_reusing expected t); [|discriminate].
    apply IH; [exact passes |].
    now rewrite <- Nat.add_succ_comm in rest.
Qed.


Ltac slow_test_list group :=
  let selected := eval cbn [slow_groups nth_error] in (nth_error (slow_groups tt) group) in
  lazymatch selected with
  | Some (true, ?tests) => constr:(tests)
  | _ => fail "Expected an accepting slow group" group
  end.

Ltac slow_contraction_gates group :=
  let tests := slow_test_list group in
  let cases := eval cbv beta iota zeta delta [core_slice_contractions lift_ok mor_ok] in (tests tt) in
  lazymatch cases with
  | app (contraction_ok ?Gamma ?left) (contraction_ok ?Gamma ?right) =>
      constr:((contraction_premises_pass Gamma left, contraction_premises_pass Gamma right))
  | _ => fail "Expected the slow group's two prepared contractions" group
  end.

Lemma stage_accepts_at_any_offset tests from :
  mismatched_tests stage_matches_reusing true tests from = [] ->
  forall offset, mismatched_tests stage_matches_reusing true tests offset = [].
Proof.
  revert from. induction tests as [|t tests IH]; intros from passed offset; [reflexivity|].
  cbn [mismatched_tests] in *.
  destruct (stage_matches_reusing true t); [exact (IH _ passed _)|discriminate].
Qed.

Ltac mixed_slow_cases group :=
  let tests := slow_test_list group in
  eval cbv beta iota zeta delta [larger both mor_ok] in (tests tt).

Ltac mixed_stage_gates cases :=
  lazymatch cases with
  | app ?first ?rest =>
      let left := mixed_stage_gates first in
      let right := mixed_stage_gates rest in
      constr:(left ++ right)
  | contraction_ok ?Gamma ?shape =>
      constr:([contraction_premises_pass Gamma shape = true])
  | _ => constr:([mismatched_tests stage_matches_reusing true cases 0 = []])
  end.

Definition slow_one_gates : list Prop :=
  ltac:(let cases := mixed_slow_cases 1 in
        let gates := mixed_stage_gates cases in exact gates).

Ltac apply_mixed_stage_gates :=
  lazymatch goal with
  | |- mismatched_tests stage_matches_reusing true (app _ _) _ = [] =>
      apply mismatch_chunks_pass; [apply_mixed_stage_gates | apply_mixed_stage_gates]
  | |- mismatched_tests stage_matches_reusing true (contraction_ok _ _) _ = [] =>
      apply contraction_premises_pass_stage
  | |- mismatched_tests stage_matches_reusing true _ _ = [] =>
      apply stage_accepts_at_any_offset with (from := 0)
  end.
