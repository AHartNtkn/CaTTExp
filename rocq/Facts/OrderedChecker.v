(* A rank-bounded checker for the kernel table. Its diagnostics distinguish
   an invalid judgment from an ordered call still missing a rank bound. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality SideChecks SubstitutionJudgment.
Import ListNotations.

Local Lemma directed_b_complete A : directed A -> directed_b A = true.
Proof.
  induction A as [|Xs Z|k g B IH t u]; cbn [directed directed_b]; try reflexivity.
  intros [-> directed]. now rewrite IH.
Qed.

Local Lemma of_maps_b_complete A : of_maps A -> of_maps_b A = true.
Proof. induction A; cbn [of_maps of_maps_b]; auto; contradiction. Qed.

Local Lemma gap_b_complete fuel k g A :
  side_holds (s_gap k g A) -> side_b_at fuel (s_gap k g A) = true.
Proof.
  intros [direction gap]. cbn [side_b_at]. apply andb_true_iff. split.
  - destruct k; [|reflexivity]. apply orb_true_iff. right. apply directed_b_complete, direction. reflexivity.
  - destruct A as [|Xs Z|k' g' B t u].
    + destruct gap as [-> ->]. reflexivity.
    + now apply Nat.leb_le.
    + now apply Nat.eqb_eq.
Qed.

Section Rows.
Context (Σ : list opaque).
Context (first_last_b any_b : sg -> bool).
Context (displayed_b : sg -> ty -> natural_data -> bool).

(* Give the deterministic coherence witness search room to finish before
   the complete search enumerates other contraction and cell choices. *)
Local Definition ordered_coherence_probe_depth := 32.

Definition ordered_side_b (s : side_condition) : bool :=
  match s with
  | s_signature P => first_last_b P
  | s_any P => any_b P
  | s_coherent _ _ => side_b_at ordered_coherence_probe_depth s
  | _ => side_b_at 0 s
  end.

Definition ordered_side_result s := if ordered_side_b s then fine else side_fails (j_side s).
Definition ordered_natural_premises Γ P C D :=
  if displayed_b P C D then Some (natural_data_ok Γ D) else None.
Definition ordered_row := checker_row Σ ordered_side_result ordered_natural_premises.

Context (first_last_spec : forall P, first_last_b P = true <-> first_or_last P).
Context (any_spec : forall P, any_b P = true <-> any_signature P).
Context (displayed_spec : forall P C D, displayed_b P C D = true <-> displayed_natural P C D).

Lemma ordered_side_b_spec s : ordered_side_b s = true <-> side_holds s.
Proof.
  destruct s; cbn [ordered_side_b]; try apply first_last_spec; try apply any_spec.
  all: split; [apply side_b_at_sound|].
  - apply gap_b_complete.
  - apply complete_coherent_b_spec.
  - destruct A; [now intros impossible; exfalso; apply impossible|reflexivity|reflexivity].
  - apply of_maps_b_complete.
Qed.

(* The flattened argument row is equivalent to derivability. All other rows
   are checked against the exact rule, including syntactic equality of types. *)
Local Lemma ordered_row_rule J ps :
  (match J with j_args _ _ _ => False | _ => True end) ->
  ordered_row J = inl ps <-> rule Σ J ps.
Proof.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P C D]; intros ordinary;
    try contradiction; unfold ordered_row, checker_row, ordered_side_result, ordered_natural_premises.
  - destruct Γ; split; solve [intros [= <-]; constructor | inversion 1; reflexivity].
  - destruct A; split; solve [intros [= <-]; constructor | inversion 1; reflexivity].
  - rewrite term_rule_iff.
    destruct (rule_tm Σ Γ t) as [[qs B]|]; [|split; discriminate].
    destruct (eqty A B) eqn:same.
    + apply eqty_eq in same. subst B. split; congruence.
    + split; [discriminate|intros [= <- <-]].
      rewrite (Logic.proj2 (eqty_eq _ _) eq_refl) in same. discriminate.
  - split; [intros [= <-]; constructor|inversion 1; reflexivity].
  - split.
    + destruct (ordered_side_b s) eqn:holds; [|discriminate].
      intros [= <-]. apply r_side. now apply ordered_side_b_spec.
    + intros proof. inversion proof; subst.
      match goal with holds : side_holds _ |- _ => now rewrite (Logic.proj2 (ordered_side_b_spec _) holds) end.
  - split.
    + destruct (displayed_b P C D) eqn:displayed; [|discriminate].
      intros [= <-]. apply r_natural. now apply displayed_spec.
    + intros proof. inversion proof; subst.
      match goal with holds : displayed_natural _ _ _ |- _ => now rewrite (Logic.proj2 (displayed_spec _ _ _) holds) end.
Qed.

Theorem ordered_row_derivation J :
  derivable Σ J <-> exists ps, ordered_row J = inl ps /\ Forall (derivable Σ) ps.
Proof.
  destruct (match J with j_args _ _ _ => false | _ => true end) eqn:ordinary.
  - assert (rule_iff : forall ps, ordered_row J = inl ps <-> rule Σ J ps).
    { intro ps. apply ordered_row_rule. now destruct J; try discriminate. }
    setoid_rewrite rule_iff. split.
    + intros derived. inversion derived as [K ps rule premises]; subst. exists ps. now split.
    + intros (ps & row & premises). exact (derive Σ J ps row premises).
  - destruct J; try discriminate. rewrite arguments_premises_iff.
    unfold ordered_row, checker_row.
    destruct (subst_ok Γ s Δ); split; intros (ps & computed & premises); try discriminate;
      exists ps; split; try congruence; exact premises.
Qed.
End Rows.

(* Evaluate an annotated premise list in order, stopping at the first failure. *)
Local Fixpoint all_scheduled_fine {X : Type} (check : X -> result_) (xs : list X) : result_ :=
  match xs with
  | [] => fine
  | x :: rest => match check x with fine => all_scheduled_fine check rest | failure => failure end
  end.

Local Definition result_holds (P : Prop) (blocked : judgment -> judgment -> Prop) verdict : Prop :=
  match verdict with
  | fine => P
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ P
  | rank_blocked J K => blocked J K
  | out_of_fuel => False
  end.

Local Lemma all_scheduled_fine_correct {X : Type} (holds : X -> Prop) check ps (blocked : judgment -> judgment -> Prop) :
  (forall before P after, ps = before ++ P :: after -> Forall holds before ->
    result_holds (holds P) blocked (check P)) ->
  result_holds (Forall holds ps) blocked (all_scheduled_fine check ps).
Proof.
  intro correct.
  assert (suffix : forall rest before, ps = before ++ rest -> Forall holds before ->
    result_holds (Forall holds rest) blocked (all_scheduled_fine check rest)).
  { induction rest as [|P rest IH]; intros before order passed; cbn [all_scheduled_fine].
    - constructor.
    - pose proof (correct before P rest order passed) as next.
      destruct (check P) eqn:verdict; cbn [result_holds] in next |- *;
        try exact next; try solve [intro accepted_row; exact (next (Forall_inv accepted_row))].
      assert (prefix : Forall holds (before ++ [P])).
      { apply Forall_app. split; [exact passed|now constructor]. }
      specialize (IH (before ++ [P])). rewrite <- app_assoc in IH. cbn [app] in IH.
      specialize (IH order prefix).
      destruct (all_scheduled_fine check rest); cbn [result_holds] in IH |- *;
        try exact IH; try solve [intro accepted_row; exact (IH (Forall_inv_tail accepted_row))].
      now constructor. }
  exact (suffix ps [] eq_refl (Forall_nil _)).
Qed.

(* The second component is the length of the certified suffix of the
   judgment's ambient context. *)
Definition ordered_state := (judgment * nat)%type.

Definition ordered_context (J : judgment) : list ty :=
  match J with
  | j_ctx Γ | j_ty Γ _ | j_tm Γ _ _ | j_args Γ _ _ | j_sub Γ _ _ | j_natural Γ _ _ _ => Γ
  | j_side _ => []
  end.

Definition ordered_cache_valid Σ (state : ordered_state) : Prop :=
  let '(J, k) := state in
  let Γ := ordered_context J in
  k <= length Γ /\ derivable Σ (j_ctx (skipn (length Γ - k) Γ)).

Definition ordered_cache_hit (state : ordered_state) : bool :=
  match state with
  | (j_ctx Γ, S k) => S k =? length Γ
  | _ => false
  end.

Lemma ordered_cache_empty Σ J : ordered_cache_valid Σ (J, 0).
Proof.
  cbn [ordered_cache_valid]. rewrite Nat.sub_0_r, skipn_all.
  split; [lia|]. eapply derive; [apply r_empty|constructor].
Qed.

Local Lemma ordered_cache_hit_sound Σ state :
  ordered_cache_valid Σ state -> ordered_cache_hit state = true -> derivable Σ (fst state).
Proof.
  destruct state as [J [|k]], J;
    cbn [ordered_cache_valid ordered_cache_hit ordered_context fst];
    intros [_ cached] same; try discriminate.
  apply Nat.eqb_eq in same. now rewrite <- same, Nat.sub_diag in cached.
Qed.

Definition ordered_schedule := ordered_state -> list judgment -> list ordered_state.
(* Keep every premise and give it an empty cache. *)
Definition empty_schedule : ordered_schedule := fun _ => map (fun J => (J, 0)).

Definition scheduled_call Σ (row : judgment -> list judgment + result_) (schedule : ordered_schedule) (child parent : ordered_state) : Prop :=
  ordered_cache_hit parent = false /\
  exists ps before after, row (fst parent) = inl ps /\
    schedule parent ps = before ++ child :: after /\
    Forall (fun st => derivable Σ (fst st)) before.

(* A schedule may compute every annotation before checking the row. Cache
   validity is needed only for the first child after a derivable prefix. *)
Record ordered_schedule_valid Σ (row : judgment -> list judgment + result_) (schedule : ordered_schedule) : Prop := {
  scheduled_subjects : forall parent ps, row (fst parent) = inl ps ->
    map fst (schedule parent ps) = ps;
  scheduled_cache : forall child parent, ordered_cache_valid Σ parent ->
    scheduled_call Σ row schedule child parent -> ordered_cache_valid Σ child
}.

Definition check_scheduled_step row (schedule : ordered_schedule) (rank : ordered_state -> nat)
    (parent : ordered_state) (check : ordered_state -> result_) : result_ :=
  if ordered_cache_hit parent then fine else
  match row (fst parent) with
  | inl ps => all_scheduled_fine (fun child =>
      if rank child <? rank parent then check child else rank_blocked (fst parent) (fst child))
      (schedule parent ps)
  | inr failure => failure
  end.

Fixpoint check_scheduled_at row schedule rank (fuel : nat) (parent : ordered_state) : result_ :=
  match fuel with
  | 0 => out_of_fuel
  | S fuel => check_scheduled_step row schedule rank parent (check_scheduled_at row schedule rank fuel)
  end.

Definition check_scheduled row schedule rank parent :=
  check_scheduled_at row schedule rank (S (rank parent)) parent.

Section Scheduled.

Context (Σ : list opaque).
Context (row : judgment -> list judgment + result_).
Context (schedule : ordered_schedule).
Context (rank : ordered_state -> nat).

Inductive scheduled_rank_failure (parent child : judgment) : ordered_state -> Prop :=
| scheduled_failure_here k l :
    scheduled_call Σ row schedule (child, l) (parent, k) ->
    rank (parent, k) <= rank (child, l) -> scheduled_rank_failure parent child (parent, k)
| scheduled_failure_below st next :
    scheduled_call Σ row schedule next st -> scheduled_rank_failure parent child next ->
    scheduled_rank_failure parent child st.

Definition scheduled_result_holds (state : ordered_state) :=
  result_holds (derivable Σ (fst state)) (fun parent child => scheduled_rank_failure parent child state).

Context (row_spec : forall J, derivable Σ J <-> exists ps, row J = inl ps /\ Forall (derivable Σ) ps).
Context (row_fails : forall J failure, row J = inr failure ->
  match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end).
Context (schedule_spec : ordered_schedule_valid Σ row schedule).

Theorem check_scheduled_at_correct fuel state :
  rank state < fuel -> ordered_cache_valid Σ state ->
  scheduled_result_holds state (check_scheduled_at row schedule rank fuel state).
Proof.
  revert state. induction fuel as [|fuel IH]; intros state within valid; [lia|].
  cbn [check_scheduled_at]. unfold check_scheduled_step.
  destruct (ordered_cache_hit state) eqn:cache.
  { cbn [scheduled_result_holds result_holds]. now apply (ordered_cache_hit_sound Σ state). }
  pose proof (row_spec (fst state)) as derivation.
  destruct (row (fst state)) as [ps|failure] eqn:computed.
  - set (states := schedule state ps).
    assert (equivalent : derivable Σ (fst state) <-> Forall (fun st => derivable Σ (fst st)) states).
    { transitivity (Forall (derivable Σ) ps).
      - rewrite derivation. split; [intros (qs & [= <-] & premises); exact premises|]. now exists ps.
      - pose proof (scheduled_subjects _ _ _ schedule_spec _ _ computed) as subjects.
        fold states in subjects. rewrite <- subjects at 1. apply Forall_map. }
    set (check := fun child =>
      if rank child <? rank state then check_scheduled_at row schedule rank fuel child
      else rank_blocked (fst state) (fst child)).
    assert (correct : forall before child after, states = before ++ child :: after ->
      Forall (fun st => derivable Σ (fst st)) before ->
      result_holds (derivable Σ (fst child)) (fun J K => scheduled_rank_failure J K state) (check child)).
    { intros before child after order passed.
      assert (call : scheduled_call Σ row schedule child state).
      { split; [exact cache|]. now exists ps, before, after. }
      unfold check. destruct (rank child <? rank state) eqn:test.
      - apply Nat.ltb_lt in test.
        pose proof (scheduled_cache _ _ _ schedule_spec child state valid call) as valid_child.
        pose proof (IH child ltac:(lia) valid_child) as outcome.
        destruct (check_scheduled_at row schedule rank fuel child);
          cbn [scheduled_result_holds result_holds] in *; try exact outcome.
        eapply scheduled_failure_below with (next := child); eassumption.
      - apply Nat.ltb_ge in test. destruct state as [J k], child as [P l].
        exact (scheduled_failure_here J P k l call test). }
    pose proof (all_scheduled_fine_correct _ _ _ _ correct) as outcome.
    unfold scheduled_result_holds.
    destruct (all_scheduled_fine check states); cbn [result_holds] in outcome |- *; tauto.
  - assert (underivable : ~ derivable Σ (fst state))
      by (rewrite derivation; intros (ps & impossible & _); discriminate).
    pose proof (row_fails _ _ computed) as refused.
    destruct failure; try contradiction; exact underivable.
Qed.

Theorem check_scheduled_correct state :
  ordered_cache_valid Σ state ->
  scheduled_result_holds state (check_scheduled row schedule rank state).
Proof. apply check_scheduled_at_correct. lia. Qed.

Inductive scheduled_reachable : ordered_state -> ordered_state -> Prop :=
| scheduled_reachable_refl st : scheduled_reachable st st
| scheduled_reachable_step st next target :
    scheduled_call Σ row schedule next st -> scheduled_reachable next target ->
    scheduled_reachable st target.

Theorem scheduled_reachable_cache_valid root state :
  scheduled_reachable root state -> ordered_cache_valid Σ root -> ordered_cache_valid Σ state.
Proof.
  induction 1 as [st|st next target edge path IH]; [trivial|].
  intro valid. apply IH. exact (scheduled_cache _ _ _ schedule_spec next st valid edge).
Qed.

Theorem scheduled_rank_failure_reached parent child state :
  scheduled_rank_failure parent child state ->
  exists k l, scheduled_reachable state (parent, k) /\
    scheduled_call Σ row schedule (child, l) (parent, k) /\ rank (parent, k) <= rank (child, l).
Proof.
  induction 1 as [k l edge blocked|st next edge failure (k & l & path & details)].
  - exists k, l. split; [constructor|now split].
  - exists k, l. split; [eapply scheduled_reachable_step; eassumption|exact details].
Qed.

Theorem check_scheduled_decides state :
  ordered_cache_valid Σ state ->
  (forall parent child, scheduled_reachable state parent ->
    scheduled_call Σ row schedule child parent -> rank child < rank parent) ->
  {derivable Σ (fst state)} + {~ derivable Σ (fst state)}.
Proof.
  intros valid decreases. pose proof (check_scheduled_correct state valid) as correct.
  destruct (check_scheduled row schedule rank state); cbn [scheduled_result_holds result_holds] in correct;
    try solve [now left | now right | contradiction].
  exfalso. apply scheduled_rank_failure_reached in correct as (k & l & path & call & blocked).
  pose proof (decreases _ _ path call). lia.
Defined.

End Scheduled.

Section Checker.
Context (Σ : list opaque).
Context (first_last_b any_b : sg -> bool).
Context (displayed_b : sg -> ty -> natural_data -> bool).
Local Abbreviation row := (ordered_row Σ first_last_b any_b displayed_b).
Context (rank : judgment -> nat).

Local Abbreviation state_rank := (fun st : ordered_state => rank (fst st)).
Local Definition check_ranked_at fuel J :=
  check_scheduled_at row empty_schedule state_rank fuel (J, 0).

Definition check_ranked (J : judgment) := check_ranked_at (S (rank J)) J.

Definition infer_ranked (Γ : list ty) (t : tm) : ty + result_ :=
  match rule_tm Σ Γ t with
  | None => inr (no_rule (j_tm Γ t star))
  | Some (_, A) => match check_ranked (j_tm Γ t A) with
    | fine => inl A
    | failure => inr failure
    end
  end.

(* The rank proof uses the row and derivability of the preceding premises.
   The checker establishes those facts before reporting a blocked call. *)
Definition ordered_call (P J : judgment) : Prop :=
  exists before after, row J = inl (before ++ P :: after) /\ Forall (derivable Σ) before.

Inductive ordered_rank_failure (parent child : judgment) : judgment -> Prop :=
| rank_failure_here : ordered_call child parent -> rank parent <= rank child ->
    ordered_rank_failure parent child parent
| rank_failure_below J P : ordered_call P J -> ordered_rank_failure parent child P ->
    ordered_rank_failure parent child J.

Context (first_last_spec : forall P, first_last_b P = true <-> first_or_last P).
Context (any_spec : forall P, any_b P = true <-> any_signature P).
Context (displayed_spec : forall P C D, displayed_b P C D = true <-> displayed_natural P C D).
Local Abbreviation row_spec := (ordered_row_derivation Σ first_last_b any_b displayed_b
  first_last_spec any_spec displayed_spec).

Definition checking_result_holds J := result_holds (derivable Σ J)
  (fun parent child => ordered_rank_failure parent child J).

Lemma ordered_row_fails J failure : row J = inr failure ->
  match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end.
Proof.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P C D];
    unfold ordered_row, checker_row, ordered_side_result, ordered_natural_premises.
  - now destruct Γ.
  - now destruct A.
  - destruct (rule_tm Σ Γ t) as [[ps B]|]; [destruct (eqty A B)|]; congruence || now intros [= <-].
  - destruct (subst_ok Γ s Δ); [discriminate|now intros [= <-]].
  - discriminate.
  - destruct (ordered_side_b first_last_b any_b s); [discriminate|now intros [= <-]].
  - destruct (displayed_b P C D); [discriminate|now intros [= <-]].
Qed.

Local Lemma empty_schedule_subjects st ps : map fst (empty_schedule st ps) = ps.
Proof. unfold empty_schedule. rewrite map_map. apply map_id. Qed.

Local Lemma empty_schedule_valid : ordered_schedule_valid Σ row empty_schedule.
Proof.
  constructor.
  - intros. apply empty_schedule_subjects.
  - intros P J _ (_ & ps & before & after & _ & scheduled & _).
    assert (listed : In P (empty_schedule J ps))
      by (rewrite scheduled; apply in_or_app; now right; left).
    apply in_map_iff in listed as [child [<- _]].
    apply ordered_cache_empty.
Qed.

Local Lemma empty_schedule_ordered_call P J :
  scheduled_call Σ row empty_schedule P J -> ordered_call (fst P) (fst J).
Proof.
  intros (_ & ps & before & after & computed & scheduled & checked).
  exists (map fst before), (map fst after). split.
  - rewrite <- (empty_schedule_subjects J ps) in computed.
    now rewrite scheduled, map_app in computed.
  - now apply Forall_map.
Qed.

Local Lemma empty_schedule_rank_failure parent child state :
  scheduled_rank_failure Σ row empty_schedule state_rank parent child state ->
  ordered_rank_failure parent child (fst state).
Proof.
  induction 1 as [k l call stopped|st next call failure IH].
  - apply rank_failure_here; [exact (empty_schedule_ordered_call _ _ call)|exact stopped].
  - eapply rank_failure_below; [exact (empty_schedule_ordered_call _ _ call)|exact IH].
Qed.

Local Lemma check_ranked_at_correct fuel J :
  rank J < fuel -> checking_result_holds J (check_ranked_at fuel J).
Proof.
  intro within.
  pose proof (check_scheduled_at_correct Σ row empty_schedule state_rank row_spec
    ordered_row_fails empty_schedule_valid fuel (J, 0) within (ordered_cache_empty Σ J)) as correct.
  unfold check_ranked_at.
  destruct (check_scheduled_at row empty_schedule state_rank fuel (J, 0));
    cbn [scheduled_result_holds checking_result_holds result_holds] in *; try exact correct.
  exact (empty_schedule_rank_failure _ _ _ correct).
Qed.

Theorem check_ranked_correct J : checking_result_holds J (check_ranked J).
Proof. apply check_ranked_at_correct. lia. Qed.

Theorem infer_ranked_correct Γ t :
  match infer_ranked Γ t with
  | inl A => forall B, derivable Σ (j_tm Γ t B) <-> B = A
  | inr (rank_blocked parent child) => exists A, ordered_rank_failure parent child (j_tm Γ t A)
  | inr (fine | out_of_fuel) => False
  | inr _ => forall B, ~ derivable Σ (j_tm Γ t B)
  end.
Proof.
  unfold infer_ranked. destruct (rule_tm Σ Γ t) as [[ps A]|] eqn:computed.
  - pose proof (check_ranked_correct (j_tm Γ t A)) as checked.
    assert (unique : forall B, derivable Σ (j_tm Γ t B) -> B = A).
    { intros B (qs & inferred & _)%term_derivation_iff. congruence. }
    destruct (check_ranked (j_tm Γ t A)); cbn [checking_result_holds result_holds] in checked;
      try exact checked; try solve [intros B typed; now rewrite (unique B typed) in typed].
    + intro B. split; [apply unique|now intros ->].
    + now exists A.
  - intros B (ps & impossible & _)%term_derivation_iff. congruence.
Qed.
(* It suffices to justify calls below the judgment being checked. The
   preceding premises of each edge are required to be derivable. *)
Inductive ordered_reachable : judgment -> judgment -> Prop :=
| ordered_reachable_refl J : ordered_reachable J J
| ordered_reachable_step J P K : ordered_call P J -> ordered_reachable P K -> ordered_reachable J K.

Theorem ordered_rank_failure_reached parent child J :
  ordered_rank_failure parent child J ->
  ordered_reachable J parent /\ ordered_call child parent /\ rank parent <= rank child.
Proof.
  induction 1 as [edge nondecreasing|K P edge failure [path details]].
  - split; [constructor|now split].
  - split; [eapply ordered_reachable_step; eassumption|exact details].
Qed.

Theorem check_ranked_decides J :
  (forall parent child, ordered_reachable J parent -> ordered_call child parent -> rank child < rank parent) ->
  {derivable Σ J} + {~ derivable Σ J}.
Proof.
  intro decreases. pose proof (check_ranked_correct J) as correct.
  destruct (check_ranked J); cbn [checking_result_holds result_holds] in correct;
    try solve [now left | now right | contradiction].
  exfalso. apply ordered_rank_failure_reached in correct as (path & call & blocked).
  pose proof (decreases parent child path call). lia.
Defined.
End Checker.
