(* Execute the verified checker on the common test corpus. *)
From CaTTExp.Tests Require Import Common.
From CaTTExp.Facts Require Import CertifiedContractionPoint CheckedContractionReuse KernelDecidable OrderedFastPath OrderedChecker OrderedSchedule.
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

Local Definition observe_inference (infer : list ty -> tm -> ty + result_)
    (on_inferred : list ty -> (unit -> ty) -> test_observation) Γ term :=
  match infer Γ term with
  | inl A => on_inferred Γ (fun _ => A)
  | inr fine => Invalid_inference
  | inr failure => Test_verdict failure
  end.

Local Definition observe (reuse_inference : bool) (check : judgment -> result_)
    (check_target : forall Γ E ps width types row suffix, option nat ->
      prepared_reuse [] Γ E ps width types row suffix -> result_)
    (infer : list ty -> tm -> ty + result_)
    (on_inferred : list ty -> (unit -> ty) -> test_observation) (t : test) : test_observation :=
  match t tt with
  | Check_judgment J => Test_verdict (check J)
  | Check_refusal J wanted => Refusal_verdict wanted (check J)
  | Check_corresponding_judgment _ _ run _ => Test_verdict (run tt)
  | Check_prepared_target Γ E ps width types row suffix target reuse =>
      Test_verdict (check_target Γ E ps width types row suffix target reuse)
  | Infer_term Γ term => observe_inference infer on_inferred Γ term
  | Check_corresponding_inference context subject run _ =>
      match (if reuse_inference then run tt else None) with
      | Some A => on_inferred (context tt) A
      | None => observe_inference infer on_inferred (context tt) (subject tt)
      end
  end.

Definition observe_test (check : judgment -> result_)
    (infer : list ty -> tm -> ty + result_) (t : test) : test_observation :=
  observe false check
    (fun Γ _ _ _ types row suffix target _ => check (prepared_subject Γ types row suffix target)) infer
    (fun Γ A => Inferred_checks (check (j_ctx Γ)) (check (j_ty Γ (A tt)))) t.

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

Local Definition verified_check_target Γ E ps width types row suffix target
    (reuse : prepared_reuse [] Γ E ps width types row suffix) :=
  if checked_prepared_target [] Γ E ps width types row suffix reuse target then fine
  else match target with
  | None => check_kernel [] (prepared_subject Γ types row suffix None)
  | Some i =>
      check_contraction_point [] first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b
        Γ E row suffix i (ex_intro _ ps (ex_intro _ width (ex_intro _ types (reuse_prepared reuse))))
  end.

Local Lemma verified_check_target_exact Γ E ps width types row suffix target reuse :
  verified_check_target Γ E ps width types row suffix target reuse =
  check_kernel [] (prepared_subject Γ types row suffix target).
Proof.
  unfold verified_check_target.
  destruct checked_prepared_target eqn:passed.
  - symmetry. now apply (checked_prepared_target_exact [] Γ E ps width types row suffix reuse target no_definitions).
  - destruct target; [|reflexivity].
    unfold prepared_subject, check_kernel. apply check_contraction_point_exact.
Qed.

Definition verified_matches := matches (check_kernel []) (infer_kernel_result []).

(* Successful kernel inference establishes both formation verdicts by presupposition. *)
Local Definition verified_observation :=
  observe true (check_kernel []) verified_check_target (infer_kernel_result [])
    (fun _ _ => Inferred_checks fine fine).

Local Lemma inferred_formation Γ t A :
  infer_kernel_result [] Γ t = inl A ->
  derivable [] (j_ctx Γ) /\ derivable [] (j_ty Γ A).
Proof.
  apply (infer_ordered_fast_presupposition [] first_or_last_depth_b any_signature_depth_b
    displayed_natural_depth_b first_or_last_depth_b_spec any_signature_depth_b_spec
    displayed_natural_depth_b_spec no_definitions).
Qed.

Local Lemma inferred_observation Γ t A :
  infer_kernel_result [] Γ t = inl A ->
  Inferred_checks (check_kernel [] (j_ctx Γ)) (check_kernel [] (j_ty Γ A)) =
    Inferred_checks fine fine.
Proof.
  intros [context result]%inferred_formation.
  now rewrite (kernel_fine_of_derivable [] _ no_definitions context),
    (kernel_fine_of_derivable [] _ no_definitions result).
Qed.

Local Lemma ordinary_inference_observation Γ t :
  observe_inference (infer_kernel_result []) (fun _ _ => Inferred_checks fine fine) Γ t =
  observe_inference (infer_kernel_result [])
    (fun Γ A => Inferred_checks (check_kernel [] (j_ctx Γ)) (check_kernel [] (j_ty Γ (A tt)))) Γ t.
Proof.
  unfold observe_inference.
  destruct (infer_kernel_result [] Γ t) as [A|failure] eqn:inferred; [|reflexivity].
  symmetry. now apply (inferred_observation Γ t A).
Qed.

Local Lemma verified_observation_eq t :
  verified_observation t = observe_test (check_kernel []) (infer_kernel_result []) t.
Proof.
  unfold verified_observation, observe_test, observe.
  destruct (t tt) as [J|Γ term|J failure|Γ E ps width types row suffix target reuse|
    registry subject run correspondence|Γ term run correspondence]; try reflexivity.
  - apply ordinary_inference_observation.
  - now rewrite verified_check_target_exact.
  - destruct (run tt) as [A|] eqn:computed; [|apply ordinary_inference_observation].
    unfold observe_inference. rewrite (correspondence tt A computed).
    symmetry. now apply (inferred_observation (Γ tt) (term tt) (A tt)), correspondence.
Qed.

Definition verified_test (expected : bool) (t : test) : bool * test_observation :=
  let observed := verified_observation t in
  (observation_matches expected observed, observed).

Lemma verified_test_materialized expected t :
  verified_test expected t = verified_test expected (Common.materialize_test t).
Proof.
  unfold verified_test, verified_observation, observe, Common.materialize_test.
  destruct (t tt); try reflexivity.
  now rewrite verified_check_target_exact.
Qed.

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

Local Definition stage_check_target Γ E ps width types row suffix target
    (reuse : prepared_reuse [] Γ E ps width types row suffix) :=
  match target with
  | None => stage_check [] (prepared_subject Γ types row suffix None)
  | Some i =>
      check_contraction_point_stage [] first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b
        ordered_fast_depth Γ E row suffix i
        (ex_intro _ ps (ex_intro _ width (ex_intro _ types (reuse_prepared reuse))))
  end.

Local Lemma stage_check_target_exact Γ E ps width types row suffix target reuse :
  stage_check_target Γ E ps width types row suffix target reuse =
  stage_check [] (prepared_subject Γ types row suffix target).
Proof.
  destruct target; [|reflexivity].
  unfold stage_check_target, stage_check, prepared_subject. apply check_contraction_point_stage_exact.
Qed.

(* Proof-only baseline for materialization at the staged checker verdict. *)
Local Definition stage_matches expected t :=
  observation_matches expected
    (observe true (stage_check []) stage_check_target stage_infer
      (fun _ _ => Inferred_checks fine fine) t).

Lemma stage_matches_materialized expected t :
  stage_matches expected t = stage_matches expected (Common.materialize_test t).
Proof.
  unfold stage_matches, observe, Common.materialize_test.
  destruct (t tt); try reflexivity.
  now rewrite stage_check_target_exact.
Qed.

(* The prepared value holds a single suspended gate for a frame and its
   components. OCaml shares the force through a lazy cell. VM verification
   uses the same transparent gate and its staged checks, without the rank. *)
Local Definition stage_check_reusing_target Γ E ps width types row suffix target
    (reuse : prepared_reuse [] Γ E ps width types row suffix) :=
  if checked_prepared_target [] Γ E ps width types row suffix reuse target then fine
  else stage_check_target Γ E ps width types row suffix target reuse.

Definition stage_matches_reusing expected t :=
  observation_matches expected
    (observe true (stage_check []) stage_check_reusing_target stage_infer
      (fun _ _ => Inferred_checks fine fine) t).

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

Local Lemma inference_matches_definitive expected Γ term :
  observation_matches expected
    (observe_inference stage_infer (fun _ _ => Inferred_checks fine fine) Γ term) = true ->
  observation_matches expected
    (observe_inference (infer_kernel_result [])
       (fun Γ A => Inferred_checks (check_kernel [] (j_ctx Γ)) (check_kernel [] (j_ty Γ (A tt))))
       Γ term) = true.
Proof.
  intro passes. unfold observe_inference in *.
  assert (definitive : stage_infer Γ term <> inr out_of_fuel).
  { intro exhausted. now rewrite exhausted in passes. }
  rewrite stage_infer_definitive by exact definitive.
  destruct (stage_infer Γ term) as [A|failure] eqn:inferred; [|exact passes].
  rewrite (inferred_observation Γ term A); [exact passes|].
  rewrite stage_infer_definitive by (rewrite inferred; discriminate). exact inferred.
Qed.

Local Lemma matches_definitive expected t :
  stage_matches_reusing expected t = true -> verified_matches expected t = true.
Proof.
  unfold stage_matches_reusing, verified_matches, matches, observe_test, observe,
    observation_matches.
  destruct (t tt) as [J | Γ term | J premise | Γ E ps width types row suffix target reuse | registry subject run correspondence | Γ term run correspondence].
  - intro passes. rewrite stage_check_definitive; [exact passes|].
    intro exhausted. rewrite exhausted in passes. discriminate.
  - apply inference_matches_definitive.
  - intro passes. rewrite stage_check_definitive; [exact passes|].
    apply andb_true_iff in passes as [_ refusal].
    apply exact_refusal_sound in refusal as [<- definitive]. exact definitive.
  - unfold stage_check_reusing_target.
    destruct checked_prepared_target eqn:warm.
    + now rewrite (checked_prepared_target_exact [] _ _ _ _ _ _ _ reuse target no_definitions warm).
    + rewrite stage_check_target_exact.
      intro passes. rewrite stage_check_definitive; [exact passes|].
      intro exhausted. rewrite exhausted in passes. discriminate.
  - exact (fun passes => passes).
  - destruct (run tt) as [A|] eqn:computed; [|apply inference_matches_definitive].
    unfold observe_inference.
    rewrite (correspondence tt A computed).
    pose proof (inferred_formation _ _ _ (correspondence tt A computed)) as [context result].
    now rewrite (kernel_fine_of_derivable [] _ no_definitions context),
      (kernel_fine_of_derivable [] _ no_definitions result).
Qed.

Local Lemma verified_tests_from_stage expected tests n :
  mismatched_tests stage_matches_reusing expected tests n = [] ->
  mismatched_tests verified_matches expected tests n = [].
Proof.
  revert n. induction tests as [|t rest IH]; intros n passes.
  - reflexivity.
  - cbn [mismatched_tests] in passes |- *.
    destruct (stage_matches_reusing expected t) eqn:good; [|discriminate].
    rewrite (matches_definitive _ _ good). now apply IH.
Qed.

Lemma verified_group_from_stage k suite :
  group_mismatches stage_matches_reusing k suite = [] -> mismatched_group k suite = [].
Proof.
  unfold mismatched_group, group_mismatches.
  destruct (nth_error (suite tt) k) as [[expected tests]|]; [|discriminate].
  apply verified_tests_from_stage.
Qed.

Lemma verified_groups_from_stage suite n :
  mismatched_groups stage_matches_reusing suite n = [] ->
  mismatched_groups verified_matches suite n = [].
Proof.
  revert n. induction suite as [|[expected tests] rest IH]; intros n passes.
  - reflexivity.
  - cbn [mismatched_groups] in passes |- *.
    destruct (mismatched_tests stage_matches_reusing expected (tests tt) 0) eqn:good; [|discriminate].
    now rewrite (verified_tests_from_stage _ _ _ good), (IH _ passes).
Qed.

Lemma stage_group_cons expected tests rest n :
  mismatched_tests stage_matches_reusing expected (tests tt) 0 = [] ->
  mismatched_groups stage_matches_reusing rest (S n) = [] ->
  mismatched_groups stage_matches_reusing ((expected, tests) :: rest) n = [].
Proof.
  cbn [mismatched_groups]. now intros ->.
Qed.
