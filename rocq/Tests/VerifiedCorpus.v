(* Execute the verified checker on the same inputs as the legacy runner. *)
From CaTTExp.Tests Require Import TestCorpus.
From CaTTExp.Tests Require Import Common.
From CaTTExp.Facts Require Import KernelDecidable OrderedFastPath OrderedChecker OrderedSchedule.
From CaTTExp.Facts Require Import PlacementDepthComplete NaturalityCheckComplete.

Definition verified_result (expected : bool) (verdict : result_) : bool :=
  match verdict with
  | fine => expected
  | no_rule _ | other_type _ _ _ | side_fails _ => negb expected
  | rank_blocked _ _ | out_of_fuel => false
  end.

Definition matches (check : judgment -> result_) (infer : list ty -> tm -> ty + result_)
    (expected : bool) (t : test) : bool :=
  match t tt with
  | inl J => verified_result expected (check J)
  | inr (Γ, term) =>
      match infer Γ term with
      | inl A =>
          expected && verified_result true (check (j_ctx Γ)) &&
          verified_result true (check (j_ty Γ A))
      | inr fine => false
      | inr failure => verified_result expected failure
      end
  end.

Definition verified_matches := matches (check_kernel []) (infer_kernel_result []).

Fixpoint mismatched_tests (verdict : bool -> test -> bool) (expected : bool) (ts : list test) (n : nat) : list nat :=
  match ts with
  | [] => []
  | t :: ts =>
      let tail := mismatched_tests verdict expected ts (S n) in
      if verdict expected t then tail else n :: tail
  end.

Definition group_mismatches verdict k (suite : unit -> list (bool * (unit -> list test))) : list nat :=
  match nth_error (suite tt) k with
  | Some (expected, ts) => mismatched_tests verdict expected (ts tt) 0
  | None => [0]
  end.

Definition mismatched_group := group_mismatches verified_matches.

Fixpoint mismatched_groups verdict (groups : list (bool * (unit -> list test))) (n : nat)
    : list (nat * list nat) :=
  match groups with
  | [] => []
  | (expected, tests) :: rest =>
      let tail := mismatched_groups verdict rest (S n) in
      match mismatched_tests verdict expected (tests tt) 0 with
      | [] => tail
      | bad => (n, bad) :: tail
      end
  end.

(* Compute the fast branch without asking the VM to link the rank. A
   definitive verdict from this branch is the public checker's verdict. *)
Definition stage_check (Σ : list opaque) (J : judgment) :=
  check_scheduled_fast_at
    (ordered_row Σ first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b)
    concrete_ordered_schedule ordered_fast_depth (J, 0).

Local Definition stage_infer Γ term : ty + result_ :=
  match rule_tm [] Γ term with
  | None => inr (no_rule (j_tm Γ term star))
  | Some (_, A) =>
      match stage_check [] (j_tm Γ term A) with
      | fine => inl A
      | failure => inr failure
      end
  end.

Definition stage_matches := matches (stage_check []) stage_infer.

Local Lemma stage_check_definitive Σ J :
  stage_check Σ J <> out_of_fuel -> check_kernel Σ J = stage_check Σ J.
Proof.
  unfold check_kernel, check_ordered_fast, check_ordered_with_fast_depth, stage_check.
  destruct check_scheduled_fast_at; congruence.
Qed.

Lemma verified_acceptance_from_stage Σ J :
  stage_check Σ J = fine -> check_kernel_b Σ J = true.
Proof.
  intro success. unfold check_kernel_b.
  rewrite stage_check_definitive, success; congruence.
Qed.

Local Lemma stage_infer_definitive Γ term :
  stage_infer Γ term <> inr out_of_fuel ->
  infer_kernel_result [] Γ term = stage_infer Γ term.
Proof.
  unfold stage_infer, infer_kernel_result, infer_ordered_fast.
  destruct (rule_tm [] Γ term) as [[ps A]|]; [|reflexivity].
  intro definitive.
  fold (check_kernel [] (j_tm Γ term A)).
  rewrite stage_check_definitive; [reflexivity|].
  intro exhausted. apply definitive. now rewrite exhausted.
Qed.

Local Lemma matches_definitive expected t :
  stage_matches expected t = true -> verified_matches expected t = true.
Proof.
  unfold stage_matches, verified_matches, matches.
  destruct (t tt) as [J | [Γ term]].
  - intro passes. rewrite stage_check_definitive; [exact passes|].
    intro exhausted. rewrite exhausted in passes. discriminate.
  - intro passes. rewrite stage_infer_definitive.
    + destruct (stage_infer Γ term) as [A|failure]; [|exact passes].
      destruct expected; [|discriminate].
      repeat rewrite andb_true_iff in passes.
      destruct passes as [[_ context] type].
      rewrite !stage_check_definitive.
      * now rewrite context, type.
      * intro exhausted. rewrite exhausted in type. discriminate.
      * intro exhausted. rewrite exhausted in context. discriminate.
    + intro exhausted. rewrite exhausted in passes. discriminate.
Qed.

Local Lemma verified_tests_from_stage expected tests n :
  mismatched_tests stage_matches expected tests n = [] ->
  mismatched_tests verified_matches expected tests n = [].
Proof.
  revert n. induction tests as [|t rest IH]; intros n passes.
  - reflexivity.
  - cbn [mismatched_tests] in passes |- *.
    destruct (stage_matches expected t) eqn:good; [|discriminate].
    rewrite (matches_definitive _ _ good). now apply IH.
Qed.

Lemma verified_group_from_stage k suite :
  group_mismatches stage_matches k suite = [] -> mismatched_group k suite = [].
Proof.
  unfold mismatched_group, group_mismatches.
  destruct (nth_error (suite tt) k) as [[expected tests]|]; [|discriminate].
  apply verified_tests_from_stage.
Qed.

Lemma verified_groups_from_stage suite n :
  mismatched_groups stage_matches suite n = [] ->
  mismatched_groups verified_matches suite n = [].
Proof.
  revert n. induction suite as [|[expected tests] rest IH]; intros n passes.
  - reflexivity.
  - cbn [mismatched_groups] in passes |- *.
    destruct (mismatched_tests stage_matches expected (tests tt) 0) eqn:good; [|discriminate].
    now rewrite (verified_tests_from_stage _ _ _ good), (IH _ passes).
Qed.

Lemma stage_group_cons expected tests rest n :
  mismatched_tests stage_matches expected (tests tt) 0 = [] ->
  mismatched_groups stage_matches rest (S n) = [] ->
  mismatched_groups stage_matches ((expected, tests) :: rest) n = [].
Proof.
  cbn [mismatched_groups]. now intros ->.
Qed.
