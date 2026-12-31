(* Execute the verified checker on the common test corpus. *)
From CaTTExp.Tests Require Import Common.
From CaTTExp.Facts Require Import KernelDecidable OrderedFastPath OrderedChecker OrderedSchedule.
From CaTTExp.Facts Require Import PlacementDepthComplete NaturalityCheckComplete Equality.

Definition verified_result (expected : bool) (verdict : result_) : bool :=
  match verdict with
  | fine => expected
  | no_rule _ | other_type _ _ _ | side_fails _ => negb expected
  | rank_blocked _ _ | out_of_fuel => false
  end.

(* These regressions compare the entire failed judgment, including the
   context, type, and family annotation of the naturality premise. *)
Local Definition same_failure_judgment (wanted found : judgment) : bool :=
  match wanted, found with
  | j_side (s_signature P), j_side (s_signature Q) => eqsg P Q
  | j_natural Γ P C no_families, j_natural Δ Q D no_families =>
      ctx_eqb Γ Δ && eqsg P Q && eqty C D
  | j_natural Γ P C (displayed_families sources variance F G),
    j_natural Δ Q D (displayed_families sources' variance' F' G') =>
      ctx_eqb Γ Δ && eqty C D &&
      eq_motive (family_motive P [] sources variance F G)
        (family_motive Q [] sources' variance' F' G')
  | _, _ => false
  end.

Local Lemma same_failure_judgment_sound wanted found :
  same_failure_judgment wanted found = true -> wanted = found.
Proof.
  destruct wanted, found;
    repeat match goal with
    | s : side_condition |- _ => destruct s
    | d : natural_data |- _ => destruct d
    end;
    cbn [same_failure_judgment ctx_eqb]; try discriminate.
  - now rewrite eqsg_eq; intros ->.
  - repeat rewrite andb_true_iff.
    rewrite (leqb_eq _ eqty_eq), eqsg_eq, eqty_eq. now intros [[-> ->] ->].
  - repeat rewrite andb_true_iff.
    destruct syntax_eqb_eq as (_ & _ & _ & _ & _ & _ & _ & motive_eq & _).
    rewrite (leqb_eq _ eqty_eq), eqty_eq, motive_eq.
    intros [[-> ->] same]. now injection same as -> -> -> -> ->.
Qed.

Local Definition exact_refusal (wanted found : result_) : bool :=
  match wanted, found with
  | side_fails J, side_fails J' => same_failure_judgment J J'
  | other_type t A B, other_type t' A' B' => eqtm t t' && eqty A A' && eqty B B'
  | _, _ => false
  end.

Local Lemma exact_refusal_sound wanted found :
  exact_refusal wanted found = true -> wanted = found /\ wanted <> out_of_fuel.
Proof.
  destruct wanted, found; try discriminate; cbn [exact_refusal].
  - repeat rewrite andb_true_iff. rewrite eqtm_eq, !eqty_eq.
    intros [[-> ->] ->]. split; congruence.
  - intros ->%same_failure_judgment_sound. split; congruence.
Qed.

(* A term whose type was inferred must also have a valid context and type.
   Keep these verdicts separate from a refusal returned by inference. *)
Inductive test_observation :=
| Test_verdict (verdict : result_)
| Refusal_verdict (expected verdict : result_)
| Inferred_checks (context type : result_)
| Invalid_inference.

Definition observe_test (check : judgment -> result_)
    (infer : list ty -> tm -> ty + result_) (t : test) : test_observation :=
  match t tt with
  | Check_judgment J => Test_verdict (check J)
  | Check_refusal J wanted => Refusal_verdict wanted (check J)
  | Infer_term Γ term =>
      match infer Γ term with
      | inl A => Inferred_checks (check (j_ctx Γ)) (check (j_ty Γ A))
      | inr fine => Invalid_inference
      | inr failure => Test_verdict failure
      end
  end.

Definition observation_matches (expected : bool) (observed : test_observation) : bool :=
  match observed with
  | Test_verdict verdict => verified_result expected verdict
  | Refusal_verdict wanted verdict => negb expected && exact_refusal wanted verdict
  | Inferred_checks context type =>
      expected && verified_result true context && verified_result true type
  | Invalid_inference => false
  end.

Definition matches (check : judgment -> result_) (infer : list ty -> tm -> ty + result_)
    (expected : bool) (t : test) : bool :=
  observation_matches expected (observe_test check infer t).

Definition verified_matches := matches (check_kernel []) (infer_kernel_result []).

Local Definition verified_observation (t : test) : test_observation :=
  match t tt with
  | Infer_term Γ term =>
      match infer_ordered_with_checks [] first_or_last_depth_b any_signature_depth_b
        displayed_natural_depth_b Γ term with
      | inl (A, true) => Inferred_checks fine fine
      | inl (A, false) => Inferred_checks (check_kernel [] (j_ctx Γ)) (check_kernel [] (j_ty Γ A))
      | inr fine => Invalid_inference
      | inr failure => Test_verdict failure
      end
  | subject => observe_test (check_kernel []) (infer_kernel_result []) (fun _ => subject)
  end.

Local Lemma verified_observation_eq t :
  verified_observation t = observe_test (check_kernel []) (infer_kernel_result []) t.
Proof.
  unfold verified_observation, observe_test. destruct (t tt) as [J|Γ term|J failure]; try reflexivity.
  pose proof (infer_ordered_with_checks_result [] first_or_last_depth_b any_signature_depth_b
    displayed_natural_depth_b Γ term) as agrees.
  fold (infer_kernel_result [] Γ term) in agrees.
  destruct (infer_ordered_with_checks [] first_or_last_depth_b any_signature_depth_b
    displayed_natural_depth_b Γ term) as [[A [|]]|failure] eqn:inferred;
    rewrite <- agrees; try solve [reflexivity | now destruct failure].
  apply (infer_ordered_with_checks_sound [] first_or_last_depth_b any_signature_depth_b
    displayed_natural_depth_b first_or_last_depth_b_spec any_signature_depth_b_spec
    displayed_natural_depth_b_spec no_definitions) in inferred as (_ & context & result).
  apply (Logic.proj2 (check_kernel_b_spec [] _ no_definitions)) in context, result.
  unfold check_kernel_b in context, result.
  now destruct (check_kernel [] (j_ctx Γ)), (check_kernel [] (j_ty Γ A)); try discriminate.
Qed.

Definition verified_test (expected : bool) (t : test) : bool * test_observation :=
  let observed := verified_observation t in
  (observation_matches expected observed, observed).

Lemma verified_test_verdict expected t :
  fst (verified_test expected t) = verified_matches expected t.
Proof. unfold verified_test, verified_matches, matches. now rewrite verified_observation_eq. Qed.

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
  check_ordered_stage Σ first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b
    ordered_fast_depth J.

Local Definition stage_infer :=
  infer_ordered_stage [] first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b.

Local Definition stage_infer_with_checks :=
  infer_ordered_stage_with_checks [] first_or_last_depth_b any_signature_depth_b
    displayed_natural_depth_b.

Local Lemma stage_infer_with_checks_result Γ t :
  (match stage_infer_with_checks Γ t with
  | inl (A, _) => inl A
  | inr failure => inr failure
  end) = stage_infer Γ t.
Proof. apply infer_ordered_stage_with_checks_result. Qed.

Definition stage_matches expected t :=
  observation_matches expected
    (match t tt with
    | Infer_term Γ term =>
        match stage_infer_with_checks Γ term with
        | inl (_, true) => Inferred_checks fine fine
        | inl (A, false) => Inferred_checks (stage_check [] (j_ctx Γ)) (stage_check [] (j_ty Γ A))
        | inr fine => Invalid_inference
        | inr failure => Test_verdict failure
        end
    | subject => observe_test (stage_check []) stage_infer (fun _ => subject)
    end).

Local Lemma stage_check_definitive Σ J :
  stage_check Σ J <> out_of_fuel -> check_kernel Σ J = stage_check Σ J.
Proof.
  unfold check_kernel, check_ordered_fast, check_ordered_with_fast_depth, stage_check.
  destruct check_ordered_stage; congruence.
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
  unfold infer_kernel_result, infer_ordered_fast. fold stage_infer.
  destruct (stage_infer Γ term) as [A|failure]; [reflexivity|].
  destruct failure; congruence.
Qed.

Local Lemma matches_definitive expected t :
  stage_matches expected t = true -> verified_matches expected t = true.
Proof.
  unfold stage_matches, verified_matches, matches, observe_test, observation_matches.
  destruct (t tt) as [J | Γ term | J premise].
  - intro passes. rewrite stage_check_definitive; [exact passes|].
    intro exhausted. rewrite exhausted in passes. discriminate.
  - pose proof (stage_infer_with_checks_result Γ term) as agrees.
    intro passes. rewrite stage_infer_definitive; [rewrite <- agrees|].
    + destruct (stage_infer_with_checks Γ term) as [[A [|]]|failure] eqn:checked;
        cbn in passes |- *; try exact passes.
      * apply (infer_ordered_stage_with_checks_sound [] first_or_last_depth_b
          any_signature_depth_b displayed_natural_depth_b first_or_last_depth_b_spec
          any_signature_depth_b_spec displayed_natural_depth_b_spec no_definitions) in checked
          as (_ & context & type).
        apply (Logic.proj2 (check_kernel_b_spec [] _ no_definitions)) in context, type.
        unfold check_kernel_b in context, type.
        destruct (check_kernel [] (j_ctx Γ)), (check_kernel [] (j_ty Γ A));
          try discriminate; exact passes.
      * destruct expected; [|discriminate].
        repeat rewrite andb_true_iff in passes.
        destruct passes as [[_ context] type].
        rewrite !stage_check_definitive.
        -- now rewrite context, type.
        -- intro exhausted. rewrite exhausted in type. discriminate.
        -- intro exhausted. rewrite exhausted in context. discriminate.
    + intro exhausted. rewrite <- agrees in exhausted.
      destruct (stage_infer_with_checks Γ term) as [[A [|]]|failure]; try discriminate.
      injection exhausted as ->. discriminate.
  - intro passes. rewrite stage_check_definitive; [exact passes|].
    apply andb_true_iff in passes as [_ refusal].
    apply exact_refusal_sound in refusal as [<- definitive]. exact definitive.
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
