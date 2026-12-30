(* A call-depth traversal can finish without evaluating the termination rank.
   It keeps the ordered schedule and reuses premises checked during this run. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality OrderedChecker OrderedDecision OrderedSchedule.

Local Notation "a && b" := (if a then b else false).

Local Definition memo_side_eq s s' :=
  match s, s' with
  | s_gap k g A, s_gap k' g' A' => eqk k k' && (g =? g') && eqty A A'
  | s_coherent Γ A, s_coherent Γ' A' => eqty A A' && ctx_eqb Γ Γ'
  | s_cells A, s_cells A' | s_maps A, s_maps A' => eqty A A'
  | s_signature P, s_signature P' | s_any P, s_any P' => eqsg P P'
  | _, _ => false
  end.

Local Definition memo_judgment_eq J J' :=
  match J, J' with
  | j_ctx Γ, j_ctx Γ' => ctx_eqb Γ Γ'
  | j_ty Γ A, j_ty Γ' A' => eqty A A' && ctx_eqb Γ Γ'
  | j_tm Γ t A, j_tm Γ' t' A' => eqtm t t' && eqty A A' && ctx_eqb Γ Γ'
  | j_args Γ s Δ, j_args Γ' s' Δ' | j_sub Γ s Δ, j_sub Γ' s' Δ' =>
      leqb eqtm s s' && ctx_eqb Γ Γ' && ctx_eqb Δ Δ'
  | j_side s, j_side s' => memo_side_eq s s'
  | j_natural Γ P C D, j_natural Γ' P' C' D' =>
      match D, D' with
      | no_families, no_families => eqsg P P' && eqty C C' && ctx_eqb Γ Γ'
      | _, _ => false
      end
  | _, _ => false
  end.

Local Lemma memo_andb_true (a b : bool) :
  (if a then b else false) = true <-> a = true /\ b = true.
Proof. destruct a, b; intuition congruence. Qed.

Local Lemma memo_ctx_eq Γ Δ : ctx_eqb Γ Δ = true <-> Γ = Δ.
Proof. apply leqb_eq, eqty_eq. Qed.

Local Lemma memo_args_eq s t : leqb eqtm s t = true <-> s = t.
Proof. apply leqb_eq, eqtm_eq. Qed.

Local Ltac memo_eq :=
  repeat rewrite memo_andb_true;
  repeat (rewrite eqk_eq || rewrite Nat.eqb_eq || rewrite eqty_eq ||
    rewrite eqsg_eq || rewrite eqtm_eq || rewrite memo_ctx_eq || rewrite memo_args_eq);
  intuition congruence.

Local Lemma memo_side_eq_sound s s' : memo_side_eq s s' = true -> s = s'.
Proof. destruct s, s'; cbn [memo_side_eq]; try discriminate; memo_eq. Qed.

Local Lemma memo_judgment_eq_sound J J' : memo_judgment_eq J J' = true -> J = J'.
Proof.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P C D],
    J' as [Γ'|Γ' A'|Γ' t' A'|Γ' s' Δ'|Γ' s' Δ'|s'|Γ' P' C' D'];
    cbn [memo_judgment_eq]; try discriminate.
  all: try solve [now intros ->%memo_side_eq_sound].
  all: try (destruct D, D'; cbn [memo_judgment_eq]; try discriminate).
  all: memo_eq.
Qed.

(* Keep the latest two batches of completed judgments. This bounds the
   storage and amortizes dropping entries without walking a long list. *)
Record memo_cache := MemoCache {
  recent_judgments : list judgment;
  previous_judgments : list judgment;
  insertions_left : nat
}.

Local Definition memo_empty := MemoCache [] [] 1024.

Local Definition memoable J :=
  match J with j_natural _ _ _ (displayed_families _ _ _ _) => false | _ => true end.

Local Definition memo_push J cache :=
  if memoable J then
  match insertions_left cache with
  | 0 => MemoCache [J] (recent_judgments cache) 1023
  | S n => MemoCache (J :: recent_judgments cache) (previous_judgments cache) n
  end
  else cache.

Local Fixpoint memo_list_hit J (checked : list judgment) :=
  match checked with
  | [] => false
  | K :: rest => if memo_judgment_eq J K then true else memo_list_hit J rest
  end.

Local Lemma memo_list_hit_exists J checked :
  memo_list_hit J checked = true <-> exists K, In K checked /\ memo_judgment_eq J K = true.
Proof.
  assert (memo_list_hit J checked = existsb (memo_judgment_eq J) checked).
  { induction checked as [|K rest IH]; [reflexivity|].
    cbn [memo_list_hit existsb]. now destruct (memo_judgment_eq J K). }
  rewrite H. apply existsb_exists.
Qed.

Local Definition memo_hit J cache :=
  if memoable J then
    if memo_list_hit J (recent_judgments cache) then true
    else memo_list_hit J (previous_judgments cache)
  else false.

Local Definition memo_valid Σ cache :=
  Forall (derivable Σ) (recent_judgments cache) /\
  Forall (derivable Σ) (previous_judgments cache).

Local Lemma memo_push_valid Σ J cache :
  derivable Σ J -> memo_valid Σ cache -> memo_valid Σ (memo_push J cache).
Proof.
  intros proof valid. unfold memo_push. destruct (memoable J); [|exact valid].
  destruct cache as [recent previous [|left]]; destruct valid as [valid_recent valid_previous];
    unfold memo_valid; cbn; split.
  - constructor; [exact proof|constructor].
  - exact valid_recent.
  - now constructor.
  - exact valid_previous.
Qed.

Local Lemma memo_hit_sound Σ J cache :
  memo_valid Σ cache -> memo_hit J cache = true -> derivable Σ J.
Proof.
  assert (sound : forall checked, Forall (derivable Σ) checked ->
    memo_list_hit J checked = true -> derivable Σ J).
  { intros checked valid (K & listed & same)%memo_list_hit_exists.
    apply memo_judgment_eq_sound in same as ->.
    now apply Forall_forall with (x := K) in valid. }
  intros [recent previous]. unfold memo_hit.
  destruct (memoable J); [|discriminate].
  destruct (memo_list_hit J (recent_judgments cache)) eqn:hit.
  - intros _. now apply (sound _ recent).
  - exact (sound _ previous).
Qed.

Local Lemma ordered_cache_hit_sound Σ state :
  ordered_cache_valid Σ state -> ordered_cache_hit state = true -> derivable Σ (fst state).
Proof.
  destruct state as [J [|k]], J;
    cbn [ordered_cache_valid ordered_cache_hit ordered_context fst];
    intros [_ cached] same; try discriminate.
  apply Nat.eqb_eq in same. now rewrite <- same, Nat.sub_diag in cached.
Qed.

Local Fixpoint check_siblings {X Cache : Type}
    (check : X -> Cache -> result_ * Cache) (xs : list X) (cache : Cache) : result_ * Cache :=
  match xs with
  | [] => (fine, cache)
  | x :: rest =>
      let '(verdict, cache) := check x cache in
      match verdict with
      | fine => check_siblings check rest cache
      | failure => (failure, cache)
      end
  end.

Local Fixpoint check_scheduled_memo_at row (schedule : ordered_schedule) (fuel : nat)
    (state : ordered_state) (cache : memo_cache) : result_ * memo_cache :=
  match fuel with
  | 0 => (out_of_fuel, cache)
  | S fuel =>
      let J := fst state in
      if ordered_cache_hit state then (fine, cache) else
      if memo_hit J cache then (fine, cache) else
      match row J with
      | inl ps =>
          let '(verdict, cache) :=
            check_siblings (check_scheduled_memo_at row schedule fuel) (schedule state ps) cache in
          match verdict with
          | fine => (fine, memo_push J cache)
          | failure => (failure, cache)
          end
      | inr failure => (failure, cache)
      end
  end.

Definition check_scheduled_fast_at row schedule fuel state :=
  fst (check_scheduled_memo_at row schedule fuel state memo_empty).

(* Inference already computed the rule's type and premises together. *)
Local Definition check_scheduled_precomputed_at row schedule fuel state ps :=
  match fuel with
  | 0 => out_of_fuel
  | S fuel =>
      fst (check_siblings (check_scheduled_memo_at row schedule fuel) (schedule state ps) memo_empty)
  end.

Local Lemma check_scheduled_precomputed_eq row schedule fuel state ps :
  ordered_cache_hit state = false -> row (fst state) = inl ps ->
  check_scheduled_precomputed_at row schedule fuel state ps =
    check_scheduled_fast_at row schedule fuel state.
Proof.
  intros cached computed. destruct fuel as [|fuel]; [reflexivity|].
  unfold check_scheduled_precomputed_at, check_scheduled_fast_at.
  cbn [check_scheduled_memo_at]. rewrite cached.
  assert (empty_miss : memo_hit (fst state) memo_empty = false).
  { unfold memo_hit. now destruct (memoable (fst state)). }
  rewrite empty_miss, computed.
  destruct (check_siblings _ _ _) as [verdict cache]. now destruct verdict.
Qed.

Local Definition partial_verdict (P : Prop) verdict : Prop :=
  match verdict with
  | fine => P
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ P
  | rank_blocked _ _ => False
  | out_of_fuel => True
  end.

Local Lemma check_siblings_partial {X Cache : Type} (holds : X -> Prop)
    (valid : Cache -> Prop) check ps :
  (forall before P after, ps = before ++ P :: after -> Forall holds before ->
    forall cache, valid cache ->
    let '(verdict, next) := check P cache in
    partial_verdict (holds P) verdict /\ valid next) ->
  forall cache, valid cache ->
  let '(verdict, next) := check_siblings check ps cache in
  partial_verdict (Forall holds ps) verdict /\ valid next.
Proof.
  intro complete.
  assert (suffix : forall rest before, ps = before ++ rest -> Forall holds before ->
    forall cache, valid cache ->
    let '(verdict, next) := check_siblings check rest cache in
    partial_verdict (Forall holds rest) verdict /\ valid next).
  { induction rest as [|P rest IH]; intros before order passed cache cached; cbn [check_siblings].
    - split; [constructor|exact cached].
    - pose proof (complete before P rest order passed cache cached) as next.
      destruct (check P cache) as [first cache'].
      destruct next as [outcome cached'].
      destruct first; cbn [partial_verdict] in outcome |- *;
        try solve [split; [exact outcome|exact cached']];
        try solve [split; [intro accepted; exact (outcome (Forall_inv accepted))|exact cached']].
      assert (prefix : Forall holds (before ++ [P])).
      { apply Forall_app. split; [exact passed|now constructor]. }
      specialize (IH (before ++ [P])). rewrite <- app_assoc in IH. cbn [app] in IH.
      specialize (IH order prefix cache' cached').
      destruct (check_siblings check rest cache') as [rest_outcome cache''].
      destruct IH as [rest_correct cached''].
      destruct rest_outcome; cbn [partial_verdict] in rest_correct |- *; split; try exact cached'';
        try exact rest_correct;
        try solve [intro accepted; exact (rest_correct (Forall_inv_tail accepted))].
      now constructor. }
  exact (suffix ps [] eq_refl (Forall_nil _)).
Qed.

Local Theorem check_scheduled_memo_at_correct Σ row schedule :
  (forall J, derivable Σ J <-> exists ps, row J = inl ps /\ Forall (derivable Σ) ps) ->
  (forall J failure, row J = inr failure ->
    match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end) ->
  ordered_schedule_valid Σ row schedule ->
  forall fuel state cache, ordered_cache_valid Σ state -> memo_valid Σ cache ->
    let '(verdict, next) := check_scheduled_memo_at row schedule fuel state cache in
    partial_verdict (derivable Σ (fst state)) verdict /\ memo_valid Σ next.
Proof.
  intros row_spec row_fails schedule_spec fuel.
  induction fuel as [|fuel IH]; intros state cache valid memorized; [now split|].
  cbn [check_scheduled_memo_at].
  destruct (ordered_cache_hit state) eqn:cached.
  { split; [exact (ordered_cache_hit_sound Σ state valid cached)|exact memorized]. }
  destruct (memo_hit (fst state) cache) eqn:hit.
  { split; [exact (memo_hit_sound Σ (fst state) cache memorized hit)|exact memorized]. }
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
      forall memo, memo_valid Σ memo ->
      let '(verdict, next) := check_scheduled_memo_at row schedule fuel child memo in
      partial_verdict (derivable Σ (fst child)) verdict /\ memo_valid Σ next).
    { intros before child after order passed memo valid_memo. apply IH; [|exact valid_memo].
      apply (scheduled_cache _ _ _ schedule_spec child state valid).
      split; [exact cached|]. now exists ps, before, after. }
    pose proof (check_siblings_partial _ _ _ _ children cache memorized) as outcome.
    destruct (check_siblings (check_scheduled_memo_at row schedule fuel) states cache) as [verdict next].
    destruct outcome as [outcome valid_next].
    destruct verdict; cbn [partial_verdict] in outcome |- *; intuition.
    now apply memo_push_valid.
  - assert (underivable : ~ derivable Σ (fst state)).
    { rewrite derives. intros (ps & impossible & _). discriminate. }
    pose proof (row_fails _ _ computed) as fits.
    destruct failure; cbn [partial_verdict] in *; intuition.
Qed.

Theorem check_scheduled_fast_at_correct Σ row schedule :
  (forall J, derivable Σ J <-> exists ps, row J = inl ps /\ Forall (derivable Σ) ps) ->
  (forall J failure, row J = inr failure ->
    match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end) ->
  ordered_schedule_valid Σ row schedule ->
  forall fuel state, ordered_cache_valid Σ state ->
    partial_verdict (derivable Σ (fst state)) (check_scheduled_fast_at row schedule fuel state).
Proof.
  intros row_spec row_fails schedule_spec fuel state valid.
  assert (empty : memo_valid Σ memo_empty) by (split; constructor).
  pose proof (check_scheduled_memo_at_correct Σ row schedule row_spec row_fails schedule_spec
    fuel state memo_empty valid empty) as outcome.
  unfold check_scheduled_fast_at.
  now destruct (check_scheduled_memo_at row schedule fuel state memo_empty) as [verdict next].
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

Definition infer_ordered_stage (Γ : list ty) (t : tm) : ty + result_ :=
  match rule_tm Σ Γ t with
  | None => inr (no_rule (j_tm Γ t star))
  | Some (ps, A) =>
      match check_scheduled_precomputed_at row concrete_ordered_schedule ordered_fast_depth (j_tm Γ t A, 0) ps with
      | fine => inl A
      | failure => inr failure
      end
  end.

Local Lemma infer_ordered_stage_eq Γ t :
  infer_ordered_stage Γ t =
    match rule_tm Σ Γ t with
    | None => inr (no_rule (j_tm Γ t star))
    | Some (_, A) =>
      match check_scheduled_fast_at row concrete_ordered_schedule ordered_fast_depth (j_tm Γ t A, 0) with
      | fine => inl A
      | failure => inr failure
      end
    end.
Proof.
  unfold infer_ordered_stage. destruct (rule_tm Σ Γ t) as [[ps A]|] eqn:computed; [|reflexivity].
  rewrite check_scheduled_precomputed_eq; try reflexivity.
  unfold ordered_row, checker_row. cbn [fst]. rewrite computed.
  now rewrite (Logic.proj2 (eqty_eq A A) eq_refl).
Qed.

Definition infer_ordered_fast (Γ : list ty) (t : tm) : ty + result_ :=
  match infer_ordered_stage Γ t with
  | inr out_of_fuel => infer_ordered Σ first_last_b any_b displayed_b Γ t
  | definitive => definitive
  end.

Local Lemma infer_ordered_fast_eq Γ t :
  infer_ordered_fast Γ t =
    match rule_tm Σ Γ t with
    | None => inr (no_rule (j_tm Γ t star))
    | Some (_, A) =>
      match check_ordered_fast (j_tm Γ t A) with
      | fine => inl A
      | failure => inr failure
      end
    end.
Proof.
  unfold infer_ordered_fast, infer_ordered, check_ordered_fast, check_ordered_with_fast_depth.
  rewrite infer_ordered_stage_eq. destruct (rule_tm Σ Γ t) as [[ps A]|]; [|reflexivity].
  now destruct check_scheduled_fast_at.
Qed.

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
  rewrite infer_ordered_fast_eq. destruct (rule_tm Σ Γ t) as [[ps A]|] eqn:computed.
  - pose proof (check_ordered_fast_correct (j_tm Γ t A)) as correct.
    assert (unique : forall B, derivable Σ (j_tm Γ t B) -> B = A).
    { intros B (qs & inferred & _)%term_derivation_iff. congruence. }
    destruct (check_ordered_fast (j_tm Γ t A)); cbn in correct |- *;
      try exact correct; try solve [intros B typed; now rewrite (unique B typed) in typed].
    intro B. split; [apply unique|now intros ->].
  - intros B (ps & impossible & _)%term_derivation_iff. congruence.
Qed.

End ConcreteFastPath.
