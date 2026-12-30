(* The concrete ordered checker starts with an empty certified context. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import OrderedChecker OrderedSchedule OrderedStateRank OrderedStateDescent.

Section ConcreteChecker.

Context (Σ : list opaque) (first_last_b any_b : sg -> bool).
Context (displayed_b : sg -> ty -> natural_data -> bool).
Local Abbreviation row := (ordered_row Σ first_last_b any_b displayed_b).
Local Abbreviation schedule := concrete_ordered_schedule.
Local Abbreviation rank := (ordered_state_rank Σ).

Definition check_ordered (J : judgment) : result_ :=
  check_scheduled row schedule rank (J, 0).

Definition infer_ordered (Γ : list ty) (t : tm) : ty + result_ :=
  match rule_tm Σ Γ t with
  | None => inr (no_rule (j_tm Γ t star))
  | Some (_, A) =>
      match check_ordered (j_tm Γ t A) with
      | fine => inl A
      | failure => inr failure
      end
  end.

Context (first_last_spec : forall P, first_last_b P = true <-> first_or_last P).
Context (any_spec : forall P, any_b P = true <-> any_signature P).
Context (displayed_spec : forall P C D, displayed_b P C D = true <-> displayed_natural P C D).
Context (checked : definitions_ok Σ).

Local Abbreviation row_spec := (ordered_row_derivation Σ first_last_b any_b displayed_b
  first_last_spec any_spec displayed_spec).
Local Abbreviation row_fails := (ordered_row_fails Σ first_last_b any_b displayed_b).
Local Abbreviation schedule_spec := (concrete_ordered_schedule_valid Σ first_last_b any_b displayed_b checked).

Local Lemma reached_call_decreases J parent child :
  scheduled_reachable Σ row schedule (J, 0) parent ->
  scheduled_call Σ row schedule child parent ->
  rank child < rank parent.
Proof.
  intros reached call.
  apply (concrete_ordered_rank_decreases Σ first_last_b any_b displayed_b child parent checked);
    [|exact call].
  exact (scheduled_reachable_cache_valid Σ row schedule schedule_spec _ _ reached (ordered_cache_empty Σ J)).
Qed.

Theorem check_ordered_correct J :
  match check_ordered J with
  | fine => derivable Σ J
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ derivable Σ J
  | rank_blocked _ _ | out_of_fuel => False
  end.
Proof.
  pose proof (check_scheduled_correct Σ row schedule rank
    row_spec row_fails schedule_spec (J, 0) (ordered_cache_empty Σ J)) as correct.
  unfold check_ordered.
  destruct (check_scheduled row schedule rank (J, 0)) as [ | failure | t B A | failure | | parent child ];
    try exact correct.
  change (scheduled_rank_failure Σ row schedule rank parent child (J, 0)) in correct.
  apply scheduled_rank_failure_reached in correct as (k & l & reached & call & blocked).
  pose proof (reached_call_decreases J _ _ reached call). lia.
Qed.

Theorem check_ordered_decides J : {derivable Σ J} + {~ derivable Σ J}.
Proof.
  exact (check_scheduled_decides Σ row schedule rank row_spec row_fails
    schedule_spec (J, 0) (ordered_cache_empty Σ J) (reached_call_decreases J)).
Defined.

Theorem infer_ordered_correct Γ t :
  match infer_ordered Γ t with
  | inl A => forall B, derivable Σ (j_tm Γ t B) <-> B = A
  | inr (fine | rank_blocked _ _ | out_of_fuel) => False
  | inr _ => forall B, ~ derivable Σ (j_tm Γ t B)
  end.
Proof.
  unfold infer_ordered. destruct (rule_tm Σ Γ t) as [[ps A]|] eqn:computed.
  - pose proof (check_ordered_correct (j_tm Γ t A)) as correct.
    assert (unique : forall B, derivable Σ (j_tm Γ t B) -> B = A).
    { intros B (qs & inferred & _)%term_derivation_iff. congruence. }
    destruct (check_ordered (j_tm Γ t A)); cbn in correct |- *;
      try exact correct; try solve [intros B typed; now rewrite (unique B typed) in typed].
    intro B. split; [apply unique|now intros ->].
  - intros B (ps & impossible & _)%term_derivation_iff. congruence.
Qed.

End ConcreteChecker.
