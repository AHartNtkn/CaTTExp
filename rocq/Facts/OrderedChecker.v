(* A rank-bounded checker for the kernel table. Its diagnostics distinguish
   an invalid judgment from an ordered call still missing a rank bound. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality SideChecks OrderedCheckerRank TypingRuleRank
  NaturalityRank SubstitutionJudgment RenamingInduction.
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

Definition ordered_side_b (s : side_condition) : bool :=
  match s with
  | s_signature P => first_last_b P
  | s_any P => any_b P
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

Section Checker.
Context (Σ : list opaque).
Context (first_last_b any_b : sg -> bool).
Context (displayed_b : sg -> ty -> natural_data -> bool).
Local Abbreviation row := (ordered_row Σ first_last_b any_b displayed_b).
Context (rank : judgment -> nat).

Local Definition check_ranked_at fuel J :=
  run_rows Σ (ordered_side_result first_last_b any_b) (ordered_natural_premises displayed_b)
    (fun P K => rank P <? rank K) fuel None J.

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

Local Definition result_holds (P : Prop) (blocked : judgment -> judgment -> Prop) verdict : Prop :=
  match verdict with
  | fine => P
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ P
  | rank_blocked J K => blocked J K
  | out_of_fuel => False
  end.

Local Lemma all_fine_correct check ps (blocked : judgment -> judgment -> Prop) :
  (forall before P after, ps = before ++ P :: after -> Forall (derivable Σ) before ->
    result_holds (derivable Σ P) blocked (check P)) ->
  result_holds (Forall (derivable Σ) ps) blocked (all_fine check ps).
Proof.
  intro correct.
  assert (suffix : forall rest before, ps = before ++ rest -> Forall (derivable Σ) before ->
    result_holds (Forall (derivable Σ) rest) blocked (all_fine check rest)).
  { induction rest as [|P rest IH]; intros before order passed; cbn [all_fine].
    - constructor.
    - pose proof (correct before P rest order passed) as next.
      destruct (check P) eqn:verdict; cbn [result_holds] in next |- *;
        try exact next; try solve [intro accepted_row; exact (next (Forall_inv accepted_row))].
      assert (prefix : Forall (derivable Σ) (before ++ [P])).
      { apply Forall_app. split; [exact passed|now constructor]. }
      specialize (IH (before ++ [P])). rewrite <- app_assoc in IH. cbn [app] in IH.
      specialize (IH order prefix).
      destruct (all_fine check rest); cbn [result_holds] in IH |- *;
        try exact IH; try solve [intro accepted_row; exact (IH (Forall_inv_tail accepted_row))].
      now constructor. }
  exact (suffix ps [] eq_refl (Forall_nil _)).
Qed.

Definition checking_result_holds J := result_holds (derivable Σ J)
  (fun parent child => ordered_rank_failure parent child J).

Local Lemma ordered_row_fails J failure : row J = inr failure ->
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

Local Lemma check_ranked_at_correct fuel J :
  rank J < fuel -> checking_result_holds J (check_ranked_at fuel J).
Proof.
  revert J. induction fuel as [|fuel IH]; intros J within; [lia|].
  assert (step : check_ranked_at (S fuel) J =
    match row J with
    | inl ps => all_fine (fun P => if rank P <? rank J then check_ranked_at fuel P else rank_blocked J P) ps
    | inr failure => failure
    end).
  { destruct J; reflexivity. }
  rewrite step. pose proof (row_spec J) as derivation.
  destruct (row J) as [ps|failure] eqn:computed.
  - assert (equivalent : derivable Σ J <-> Forall (derivable Σ) ps).
    { rewrite derivation. split; [intros (qs & [= <-] & premises); exact premises|].
      now exists ps. }
    set (check := fun P => if rank P <? rank J then check_ranked_at fuel P else rank_blocked J P).
    assert (correct : forall before P after, ps = before ++ P :: after -> Forall (derivable Σ) before ->
      result_holds (derivable Σ P) (fun parent child => ordered_rank_failure parent child J) (check P)).
    { intros before P after order passed.
      assert (call : ordered_call P J) by (exists before, after; now rewrite computed, <- order).
      unfold check. destruct (rank P <? rank J) eqn:test.
      - apply Nat.ltb_lt in test. pose proof (IH P ltac:(lia)) as child.
        destruct (check_ranked_at fuel P); cbn [checking_result_holds result_holds] in *; try exact child.
        apply rank_failure_below with P; assumption.
      - apply Nat.ltb_ge in test. now apply rank_failure_here. }
    pose proof (all_fine_correct check ps (fun parent child => ordered_rank_failure parent child J)
      correct) as checked.
    unfold checking_result_holds.
    destruct (all_fine check ps); cbn [result_holds] in checked |- *; tauto.
  - assert (underivable : ~ derivable Σ J) by (rewrite derivation; intros (ps & impossible & _); discriminate).
    pose proof (ordered_row_fails J failure computed) as refused.
    destruct failure; try contradiction; exact underivable.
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

Section RemainingRanks.
Context (Σ : list opaque).
Context (first_last_b any_b : sg -> bool).
Context (displayed_b : sg -> ty -> natural_data -> bool).
Context (first_last_spec : forall P, first_last_b P = true <-> first_or_last P).
Context (any_spec : forall P, any_b P = true <-> any_signature P).
Context (displayed_spec : forall P C D, displayed_b P C D = true <-> displayed_natural P C D).
Context (checked : definitions_ok Σ).
Local Abbreviation row := (ordered_row Σ first_last_b any_b displayed_b).
Local Abbreviation call := (ordered_call Σ first_last_b any_b displayed_b).
Local Abbreviation rank := (raw_typing_rank Σ).

Local Definition placement_guard J :=
  match J with
  | j_side (s_signature P) => if first_last_b P then fine else side_fails J
  | _ => fine
  end.

Local Lemma derived_placement_guard J : derivable Σ J -> placement_guard J = fine.
Proof.
  destruct J; try reflexivity. destruct s; try reflexivity.
  intro derived. apply derivable_side_holds in derived.
  cbn [placement_guard]. now rewrite (Logic.proj2 (first_last_spec _) derived).
Qed.

Local Lemma derived_placement_prefix before :
  Forall (derivable Σ) before -> all_fine placement_guard before = fine.
Proof.
  induction 1 as [|K before typed earlier IH]; [reflexivity|].
  cbn [all_fine]. now rewrite (derived_placement_guard K typed), IH.
Qed.

Theorem ranked_ordered_call_decreases P J :
  ranked_checker_row J -> call P J -> rank P < rank J.
Proof.
  intros covered (before & after & computed & passed).
  assert (listed : In P (before ++ P :: after)) by (apply in_or_app; now right; left).
  assert (structural :
    (match J with j_tm _ _ _ | j_args _ _ _ | j_natural _ _ _ _ => False | _ => True end) ->
    rank P < rank J).
  { intro ordinary.
    assert (non_args : match J with j_args _ _ _ => False | _ => True end)
      by (destruct J; first [exact ordinary | exact I]).
    assert (structural_rule : match J with j_tm _ _ _ | j_natural _ _ _ _ => False | _ => True end)
      by (destruct J; first [exact ordinary | exact I]).
    pose proof (Logic.proj1 (ordered_row_rule Σ first_last_b any_b displayed_b first_last_spec any_spec
      displayed_spec J _ non_args) computed) as computed_rule.
    pose proof (structural_typing_rules_decrease Σ (typing_symbol_cost Σ) J _ computed_rule structural_rule)
      as smaller.
    apply Forall_forall with (x := P) in smaller; assumption. }
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ D A F]; try solve [apply structural; exact I].
  - unfold ordered_row, checker_row in computed.
    destruct (rule_tm Σ Γ t) as [[ps B]|] eqn:term_row; [|discriminate].
    destruct (eqty A B) eqn:same; [|discriminate].
    apply eqty_eq in same. subst B. injection computed as ->.
    eapply ranked_term_premise_decreases with (f := placement_guard); try eassumption.
    + intros R. cbn [placement_guard]. destruct (first_last_b R) eqn:placement; [|discriminate].
      intros _. now apply first_last_spec.
    + exists before, after. split; [reflexivity|now apply derived_placement_prefix].
  - unfold ordered_row, checker_row in computed.
    destruct (subst_ok Γ s Δ) as [ps|] eqn:args; [|discriminate].
    injection computed as ->.
    pose proof (flattened_arguments_decrease (typing_symbol_cost Σ) Γ s Δ _ args) as smaller.
    apply Forall_forall with (x := P) in smaller; assumption.
  - unfold ordered_row, checker_row, ordered_natural_premises in computed.
    destruct (displayed_b D A F); [|discriminate].
    injection computed as exact_row. rewrite <- exact_row in listed.
    pose proof (natural_typing_premises_decrease (typing_symbol_cost Σ) Γ D A F) as smaller.
    apply Forall_forall with (x := P) in smaller; assumption.
Qed.

Theorem ordered_rank_failure_unranked parent child J :
  ordered_rank_failure Σ first_last_b any_b displayed_b rank parent child J ->
  ~ ranked_checker_row parent.
Proof.
  intros failure covered. induction failure as [reached blocked|K P reached failure IH]; [|exact IH].
  pose proof (ranked_ordered_call_decreases child parent covered reached). lia.
Qed.

(* For the existing syntax rank, only the reachable rows outside the
   proved fragment need a separate descent bound. *)
Corollary check_typing_rank_decides J :
  (forall parent child, ordered_reachable Σ first_last_b any_b displayed_b J parent ->
    ~ ranked_checker_row parent -> call child parent -> rank child < rank parent) ->
  {derivable Σ J} + {~ derivable Σ J}.
Proof.
  intro remaining. apply (check_ranked_decides Σ first_last_b any_b displayed_b rank
    first_last_spec any_spec displayed_spec J).
  intros parent child reached edge.
  destruct (Nat.lt_ge_cases (rank child) (rank parent)) as [decreases|blocked]; [exact decreases|].
  assert (unranked : ~ ranked_checker_row parent).
  { intro covered. pose proof (ranked_ordered_call_decreases child parent covered edge). lia. }
  exact (remaining parent child reached unranked edge).
Defined.
End RemainingRanks.
