(* A call-depth traversal can finish without evaluating the termination
   rank. It uses the same rows and cache updates as the total checker. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import OrderedChecker OrderedDecision OrderedSchedule.

Local Fixpoint all_scheduled_fine {X : Type} (check : X -> result_) (xs : list X) : result_ :=
  match xs with
  | [] => fine
  | x :: rest => match check x with fine => all_scheduled_fine check rest | failure => failure end
  end.

Local Lemma ordered_cache_hit_sound Σ state :
  ordered_cache_valid Σ state -> ordered_cache_hit state = true -> derivable Σ (fst state).
Proof.
  destruct state as [J [|k]], J;
    cbn [ordered_cache_valid ordered_cache_hit ordered_context fst];
    intros [_ cached] same; try discriminate.
  apply Nat.eqb_eq in same. now rewrite <- same, Nat.sub_diag in cached.
Qed.

Fixpoint check_scheduled_fast_at row (schedule : ordered_schedule) (fuel : nat)
    (state : ordered_state) : result_ :=
  match fuel with
  | 0 => out_of_fuel
  | S fuel =>
      if ordered_cache_hit state then fine else
      match row (fst state) with
      | inl ps => all_scheduled_fine (check_scheduled_fast_at row schedule fuel) (schedule state ps)
      | inr failure => failure
      end
  end.

Local Definition partial_verdict (P : Prop) verdict : Prop :=
  match verdict with
  | fine => P
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ P
  | rank_blocked _ _ => False
  | out_of_fuel => True
  end.

Local Lemma all_scheduled_fine_partial {X : Type} (holds : X -> Prop) check ps :
  (forall before P after, ps = before ++ P :: after -> Forall holds before ->
    partial_verdict (holds P) (check P)) ->
  partial_verdict (Forall holds ps) (all_scheduled_fine check ps).
Proof.
  intro complete.
  assert (suffix : forall rest before, ps = before ++ rest -> Forall holds before ->
    partial_verdict (Forall holds rest) (all_scheduled_fine check rest)).
  { induction rest as [|P rest IH]; intros before order passed; cbn [all_scheduled_fine].
    - constructor.
    - pose proof (complete before P rest order passed) as next.
      destruct (check P) eqn:verdict; cbn [partial_verdict] in next |- *;
        try exact next; try solve [intro accepted; exact (next (Forall_inv accepted))].
      assert (prefix : Forall holds (before ++ [P])).
      { apply Forall_app. split; [exact passed|now constructor]. }
      specialize (IH (before ++ [P])). rewrite <- app_assoc in IH. cbn [app] in IH.
      specialize (IH order prefix).
      destruct (all_scheduled_fine check rest); cbn [partial_verdict] in IH |- *;
        try exact IH; try solve [intro accepted; exact (IH (Forall_inv_tail accepted))].
      now constructor. }
  exact (suffix ps [] eq_refl (Forall_nil _)).
Qed.

Theorem check_scheduled_fast_at_correct Σ row schedule :
  (forall J, derivable Σ J <-> exists ps, row J = inl ps /\ Forall (derivable Σ) ps) ->
  (forall J failure, row J = inr failure ->
    match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end) ->
  ordered_schedule_valid Σ row schedule ->
  forall fuel state, ordered_cache_valid Σ state ->
    partial_verdict (derivable Σ (fst state)) (check_scheduled_fast_at row schedule fuel state).
Proof.
  intros row_spec row_fails schedule_spec fuel.
  induction fuel as [|fuel IH]; intros state valid; [exact I|].
  cbn [check_scheduled_fast_at].
  destruct (ordered_cache_hit state) eqn:cache.
  { exact (ordered_cache_hit_sound Σ state valid cache). }
  pose proof (row_spec (fst state)) as derives.
  destruct (row (fst state)) as [ps|failure] eqn:computed.
  - set (states := schedule state ps).
    assert (equivalent : derivable Σ (fst state) <-> Forall (fun st => derivable Σ (fst st)) states).
    { transitivity (Forall (derivable Σ) ps).
      - rewrite derives. split; [intros (qs & [= <-] & premises); exact premises|now exists ps].
      - pose proof (scheduled_subjects _ _ _ schedule_spec _ _ computed) as subjects.
        fold states in subjects. rewrite <- subjects at 1. apply Forall_map. }
    assert (children : forall before child after, states = before ++ child :: after ->
      Forall (fun st => derivable Σ (fst st)) before ->
      partial_verdict (derivable Σ (fst child)) (check_scheduled_fast_at row schedule fuel child)).
    { intros before child after order passed. apply IH.
      apply (scheduled_cache _ _ _ schedule_spec child state valid).
      split; [exact cache|]. now exists ps, before, after. }
    pose proof (all_scheduled_fine_partial _ _ _ children) as outcome.
    destruct (all_scheduled_fine (check_scheduled_fast_at row schedule fuel) states);
      cbn [partial_verdict] in outcome |- *; tauto.
  - assert (underivable : ~ derivable Σ (fst state)).
    { rewrite derives. intros (ps & impossible & _). discriminate. }
    pose proof (row_fails _ _ computed) as fits.
    destruct failure; cbn [partial_verdict] in *; try contradiction; exact underivable.
Qed.

Section ConcreteFastPath.

Context (Σ : list opaque) (first_last_b any_b : sg -> bool).
Context (displayed_b : sg -> ty -> natural_data -> bool).
Local Abbreviation row := (ordered_row Σ first_last_b any_b displayed_b).
Local Abbreviation slow := (check_ordered Σ first_last_b any_b displayed_b).

Definition check_ordered_with_fast_depth (fuel : nat) (J : judgment) : result_ :=
  match check_scheduled_fast_at row concrete_ordered_schedule fuel (J, 0) with
  | out_of_fuel => slow J
  | definitive => definitive
  end.

Definition ordered_fast_depth := 4096.
Definition check_ordered_fast := check_ordered_with_fast_depth ordered_fast_depth.

Definition infer_ordered_fast (Γ : list ty) (t : tm) : ty + result_ :=
  match rule_tm Σ Γ t with
  | None => inr (no_rule (j_tm Γ t star))
  | Some (_, A) =>
      match check_ordered_fast (j_tm Γ t A) with
      | fine => inl A
      | failure => inr failure
      end
  end.

Context (first_last_spec : forall P, first_last_b P = true <-> first_or_last P).
Context (any_spec : forall P, any_b P = true <-> any_signature P).
Context (displayed_spec : forall P C D, displayed_b P C D = true <-> displayed_natural P C D).
Context (checked : definitions_ok Σ).


Theorem check_ordered_with_fast_depth_correct fuel J :
  match check_ordered_with_fast_depth fuel J with
  | fine => derivable Σ J
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ derivable Σ J
  | rank_blocked _ _ | out_of_fuel => False
  end.
Proof.
  pose proof (check_scheduled_fast_at_correct Σ row concrete_ordered_schedule
    (ordered_row_derivation Σ first_last_b any_b displayed_b first_last_spec any_spec displayed_spec)
    (ordered_row_fails Σ first_last_b any_b displayed_b)
    (concrete_ordered_schedule_valid Σ first_last_b any_b displayed_b checked)
    fuel (J, 0) (ordered_cache_empty Σ J)) as fast.
  unfold check_ordered_with_fast_depth.
  destruct (check_scheduled_fast_at row concrete_ordered_schedule fuel (J, 0));
    cbn [partial_verdict fst] in fast; try exact fast.
  exact (check_ordered_correct Σ first_last_b any_b displayed_b first_last_spec any_spec displayed_spec checked J).
Qed.

Theorem check_ordered_fast_correct J :
  match check_ordered_fast J with
  | fine => derivable Σ J
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ derivable Σ J
  | rank_blocked _ _ | out_of_fuel => False
  end.
Proof.
  apply check_ordered_with_fast_depth_correct.
Qed.

Theorem infer_ordered_fast_correct Γ t :
  match infer_ordered_fast Γ t with
  | inl A => forall B, derivable Σ (j_tm Γ t B) <-> B = A
  | inr (fine | rank_blocked _ _ | out_of_fuel) => False
  | inr _ => forall B, ~ derivable Σ (j_tm Γ t B)
  end.
Proof.
  unfold infer_ordered_fast. destruct (rule_tm Σ Γ t) as [[ps A]|] eqn:computed.
  - pose proof (check_ordered_fast_correct (j_tm Γ t A)) as correct.
    assert (unique : forall B, derivable Σ (j_tm Γ t B) -> B = A).
    { intros B (qs & inferred & _)%term_derivation_iff. congruence. }
    destruct (check_ordered_fast (j_tm Γ t A)); cbn in correct |- *;
      try exact correct; try solve [intros B typed; now rewrite (unique B typed) in typed].
    intro B. split; [apply unique|now intros ->].
  - intros B (ps & impossible & _)%term_derivation_iff. congruence.
Qed.

End ConcreteFastPath.
