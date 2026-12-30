(* Descent of the concrete schedule, including contraction frame promotion. *)
From Stdlib Require Import Arith.Wf_nat.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import OrderedChecker.
From CaTTExp.Facts Require Import OrderedSchedule OrderedStateRank TypingRuleRank
  NaturalityRank GeneratedSignatureRank Equality RenamingInduction.

Local Lemma at_split_member {X : Type} (xs before after : list X) item :
  xs = before ++ item :: after -> In item xs.
Proof. intros ->. apply in_or_app. now right; left. Qed.

Local Lemma inherit_reached Σ k ps child before after :
  inherit_schedule k ps = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  exists P, child = inherit_state k P /\ accepted_before Σ P ps.
Proof.
  intros order checked.
  pose proof (at_split_member _ _ _ _ order) as (P & <- & _)%in_map_iff.
  exists P. split; [reflexivity|].
  exists (map fst before), (map fst after).
  split.
  - pose proof (f_equal (map fst) order) as row.
    rewrite OrderedSchedule.inherited_subjects, map_app in row. exact row.
  - now apply Forall_map.
Qed.

Local Lemma prefix_or_tail {X : Type} (prefix tail before after : list X) child :
  prefix ++ tail = before ++ child :: after ->
  (exists rest, prefix = before ++ child :: rest) \/ In child tail.
Proof.
  intros (shared & [(prefix_order & tail_order)|(prefix_order & tail_order)])%app_eq_app.
  - destruct shared as [|P shared].
    + right. cbn [app] in tail_order. now rewrite <- tail_order; left.
    + injection tail_order as <- _. left. now exists shared.
  - right. rewrite tail_order. apply in_or_app. now right; left.
Qed.

Local Lemma inherit_context_descent Σ Γ k J P :
  k <= length Γ ->
  ordered_context J = Γ ->
  over_ambient Γ P ->
  0 < ordered_state_rank Σ (J, k) ->
  raw_typing_rank Σ P < raw_typing_rank Σ J ->
  ordered_state_rank Σ (inherit_state k P) < ordered_state_rank Σ (J, k).
Proof.
  intros within context compatible positive below.
  destruct P; cbn [inherit_state over_ambient] in *.
  all: try solve [destruct compatible as (local & child_ctx);
    exact (ordered_state_rank_shared_suffix Σ Γ k J _ local within context child_ctx below)].
  exact positive.
Qed.

Local Lemma contextual_rank_positive Σ Γ k J :
  ordered_context J = Γ ->
  context_rank (typing_symbol_cost Σ) Γ < raw_typing_rank Σ J ->
  0 < ordered_state_rank Σ (J, k).
Proof.
  intros matched positive. pose proof (cached_context_rank_le (typing_symbol_cost Σ) Γ k).
  unfold ordered_state_rank. cbn [fst snd]. rewrite matched. lia.
Qed.

Local Lemma inherited_descent Σ Γ k parent ps before child after :
  k <= length Γ -> ordered_context parent = Γ ->
  0 < ordered_state_rank Σ (parent, k) ->
  Forall (over_ambient Γ) ps ->
  (forall P, accepted_before Σ P ps -> raw_typing_rank Σ P < raw_typing_rank Σ parent) ->
  inherit_schedule k ps = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_state_rank Σ child < ordered_state_rank Σ (parent, k).
Proof.
  intros within context positive frame bound order checked.
  destruct (inherit_reached Σ k ps child before after order checked) as (P & -> & reached).
  eapply inherit_context_descent; [exact within|exact context| |exact positive|now apply bound].
  apply Forall_forall with (x := P) in frame; [exact frame|].
  exact (accepted_before_member _ _ _ reached).
Qed.

Local Lemma context_declaration_descends Σ Γ A k :
  k <= length (A :: Γ) -> ordered_cache_hit (j_ctx (A :: Γ), k) = false ->
  ordered_state_rank Σ (j_ty Γ A, k) < ordered_state_rank Σ (j_ctx (A :: Γ), k).
Proof.
  intros within miss.
  assert (tail_within : k <= length Γ).
  { destruct k as [|k]; [lia|].
    cbn [ordered_cache_hit] in miss. apply Nat.eqb_neq in miss.
    cbn [length] in within, miss. lia. }
  pose proof (cached_context_rank_le (typing_symbol_cost Σ) Γ k).
  unfold ordered_state_rank, raw_typing_rank. cbn [fst snd ordered_context judgment_rank].
  rewrite (cached_context_rank_extension _ Γ [A] k tail_within).
  change (context_rank (typing_symbol_cost Σ) Γ + type_rank (typing_symbol_cost Σ) A -
    cached_context_rank (typing_symbol_cost Σ) Γ k <
    (S (type_rank (typing_symbol_cost Σ) A) + context_rank (typing_symbol_cost Σ) Γ) -
    cached_context_rank (typing_symbol_cost Σ) Γ k). lia.
Qed.

Local Lemma Forall_strict_reached Σ cost ps parent :
  typing_rule_decreases cost parent ps ->
  forall P, accepted_before Σ P ps -> judgment_rank cost P < judgment_rank cost parent.
Proof.
  unfold typing_rule_decreases. rewrite Forall_forall.
  intros ranked P reached. apply ranked. now apply accepted_before_member in reached.
Qed.

Local Lemma staged_contraction_prefix_state_rank Σ Γ M K C p A k child before after :
  k <= length Γ ->
  contracts_to Γ (motive_tel M) = Some K ->
  inherit_schedule k (premises K) = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_state_rank Σ child < ordered_state_rank Σ (j_tm Γ (conb M C p) A, k).
Proof.
  intros within computed order accepted.
  eapply inherited_descent; [exact within|reflexivity|apply ordered_term_rank_positive| | |exact order|exact accepted].
  - exact (contraction_prefix_over_ambient Γ _ K computed).
  - intros P reached. exact (staged_contraction_prefix_rank Σ (typing_symbol_cost Σ) Γ M K C p P computed reached).
Qed.

Local Lemma staged_contraction_call Σ Γ M K C p args A k child before after :
  k <= length Γ ->
  contracts_to Γ (motive_tel M) = Some K ->
  promote_tail k 4 (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C;
    j_tm Γ p (C[^ point_ K]); j_args Γ args (telescope K)]) = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_state_rank Σ child < ordered_state_rank Σ (j_tm Γ (con M C p args) A, k).
Proof.
  intros within computed order checked.
  pose proof (promote_tail_app k (premises K)
    [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p (C[^ point_ K]);
      j_args Γ args (telescope K)]) as staged.
  cbn [length] in staged. rewrite staged in order.
  apply prefix_or_tail in order as [(rest & prefix)|tail].
  - eapply Nat.lt_le_trans; [|apply ordered_conb_rank_into_con].
    exact (staged_contraction_prefix_state_rank Σ Γ M K C p A k child before rest within computed prefix checked).
  - apply in_map_iff in tail as (J & <- & member).
    assert (core : forall P,
      In P [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p (C[^ point_ K])] ->
      ordered_state_rank Σ (certify_state P) < ordered_state_rank Σ (j_tm Γ (con M C p args) A, k)).
    { intros P listed. eapply Nat.lt_le_trans; [|apply ordered_conb_rank_into_con].
      exact (staged_contraction_certified_core_rank Σ Γ M K C p A k P computed listed). }
    destruct member as [<-|[<-|[<-|[<-|[]]]]];
      try solve [apply core; cbn; auto].
    exact (staged_certified_con_arguments_rank Σ Γ M K C p args A k).
Qed.

Local Lemma staged_beta_call Σ Γ M K C p A k child before after :
  k <= length Γ ->
  contracts_to Γ (motive_tel M) = Some K ->
  promote_tail k 3 (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C;
    j_tm Γ p (C[^ point_ K])]) = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_state_rank Σ child < ordered_state_rank Σ (j_tm Γ (conb M C p) A, k).
Proof.
  intros within computed order checked.
  pose proof (promote_tail_app k (premises K)
    [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p (C[^ point_ K])]) as staged.
  cbn [length] in staged. rewrite staged in order.
  apply prefix_or_tail in order as [(rest & prefix)|tail].
  - exact (staged_contraction_prefix_state_rank Σ Γ M K C p A k child before rest within computed prefix checked).
  - apply in_map_iff in tail as (J & <- & member).
    exact (staged_contraction_certified_core_rank Σ Γ M K C p A k J computed member).
Qed.

Local Ltac same_ambient :=
  cbn [over_ambient ordered_context]; first [exact I | now exists []].

Local Definition basic_term t :=
  match t with
  | var _ | op _ _ | inv _ _ _ _ _ _ _ _ _ _ | arr _ _ _ _ _ _ _ _ | res _ _ _ _ _ _ => True
  | _ => False
  end.

Local Lemma basic_term_contexts Σ Γ t A ps :
  basic_term t -> rule_tm Σ Γ t = Some (ps, A) -> Forall (over_ambient Γ) ps.
Proof.
  destruct t as [i|Θ C s|h s|M C p s|M C p|b g B x y t s s' l r
    |P i|P s i|Xs Ys X bs p q r i|lf X C Ws t i];
    intros basic computed; cbn [basic_term] in basic; try contradiction;
    cbn [rule_tm] in computed.
  - destruct (nth_error Γ i); [|discriminate].
    injection computed as <- _. repeat constructor; same_ambient.
  - destruct (symbol Σ h) as [[Δ B']|]; [|discriminate].
    injection computed as <- _. repeat constructor; same_ambient.
  - destruct B; cbn in computed; injection computed as <- _;
      repeat constructor; same_ambient.
  - destruct (i <? 4); [|discriminate].
    injection computed as <- _. repeat constructor; same_ambient.
  - destruct (i <? 2); [|discriminate].
    injection computed as <- _. repeat constructor; same_ambient.
Qed.

Local Lemma basic_term_inherited_rank Σ Γ t A k ps child before after :
  definitions_ok Σ -> basic_term t -> k <= length Γ ->
  rule_tm Σ Γ t = Some (ps, A) ->
  inherit_schedule k ps = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_state_rank Σ child < ordered_state_rank Σ (j_tm Γ t A, k).
Proof.
  intros definitions basic within row order checked.
  eapply inherited_descent; [exact within|reflexivity|apply ordered_term_rank_positive|
    exact (basic_term_contexts Σ Γ t A ps basic row)| |exact order|exact checked].
  intros P reached. apply displayed_typing_premise_decreases; [exact definitions|].
  exists ps. split; [now apply r_tm|]. split; [now apply accepted_before_member in reached|].
  destruct t; cbn [basic_term] in basic; try contradiction; exact I.
Qed.

Local Lemma staged_signature_member_rank Σ Γ t A k P rest child before after :
  k <= length Γ ->
  Forall (over_ambient Γ) rest ->
  (first_or_last P -> typing_rule_decreases (typing_symbol_cost Σ) (j_tm Γ t A)
    (j_side (s_signature P) :: rest)) ->
  inherit_schedule k (j_side (s_signature P) :: rest) = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_state_rank Σ child < ordered_state_rank Σ (j_tm Γ t A, k).
Proof.
  intros within ambient ranks order checked.
  eapply (inherited_descent Σ Γ k (j_tm Γ t A) (j_side (s_signature P) :: rest) before child after);
    [exact within|reflexivity|apply ordered_term_rank_positive|constructor; [exact I|exact ambient]| |exact order|exact checked].
  intros J reaches.
  apply accepted_before_guard in reaches as [->|[placed member]].
  - unfold raw_typing_rank. cbn [judgment_rank ordered_context].
    pose proof (TypingRuleRank.term_rank_positive (typing_symbol_cost Σ) t). lia.
  - specialize (ranks placed). unfold typing_rule_decreases in ranks.
    apply Forall_forall with (x := J) in ranks; [exact ranks|now right].
Qed.

Local Lemma ordered_coherence_descent Σ Γ Θ C s A k child before after :
  k <= length Γ ->
  reset_head k [j_ty Θ C; j_side (s_coherent Θ C); j_sub Γ s Θ] = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_state_rank Σ child < ordered_state_rank Σ (j_tm Γ (coh Θ C s) A, k).
Proof.
  intros within order checked.
  pose proof (at_split_member _ _ _ _ order) as member.
  cbn [reset_head inherit_schedule inherit_state map In] in member.
  destruct member as [<-|[<-|[<-|[]]]].
  - rewrite ordered_state_rank_uncached.
    pose proof (cached_context_rank_le (typing_symbol_cost Σ) Γ k).
    unfold ordered_state_rank, raw_typing_rank.
    cbn [fst snd ordered_context judgment_rank term_rank]. unfold context_rank in *. lia.
  - exact (ordered_term_rank_positive Σ Γ (coh Θ C s) A k).
  - eapply ordered_state_rank_shared_suffix with (Γ := Γ) (Δ := []);
      [exact within|reflexivity|reflexivity|].
    unfold raw_typing_rank. cbn [judgment_rank term_rank]. unfold context_rank, arguments_rank. lia.
Qed.

Local Lemma ordered_sub_descent Σ Γ s Δ k child before after :
  k <= length Γ ->
  reset_head k [j_ctx Δ; j_args Γ s Δ] = before ++ child :: after ->
  ordered_state_rank Σ child < ordered_state_rank Σ (j_sub Γ s Δ, k).
Proof.
  intros within order. pose proof (at_split_member _ _ _ _ order) as member.
  cbn [reset_head inherit_schedule inherit_state map In] in member.
  destruct member as [<-|[<-|[]]].
  - rewrite ordered_state_rank_uncached.
    pose proof (cached_context_rank_le (typing_symbol_cost Σ) Γ k).
    unfold ordered_state_rank, raw_typing_rank. cbn [fst snd ordered_context judgment_rank]. lia.
  - eapply ordered_state_rank_shared_suffix with (Γ := Γ) (Δ := []);
      [exact within|reflexivity|reflexivity|].
    unfold raw_typing_rank. cbn [judgment_rank ordered_context]. lia.
Qed.

Section ConcreteDescent.
Context (Σ : list opaque) (first_last_b any_b : sg -> bool) (displayed_b : sg -> ty -> natural_data -> bool).
Local Abbreviation row := (ordered_row Σ first_last_b any_b displayed_b).

Theorem concrete_ordered_rank_decreases child parent :
  definitions_ok Σ ->
  ordered_cache_valid Σ parent ->
  scheduled_call Σ row concrete_ordered_schedule child parent ->
  ordered_state_rank Σ child < ordered_state_rank Σ parent.
Proof.
  destruct parent as [J k].
  intros definitions [within cached] (miss & ps & before & after & computed & order & passed).
  change (k <= length (ordered_context J)) in within.
  cbn [fst] in computed.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|g|Γ P C D].
  - destruct Γ as [|A Γ]; inversion computed; subst.
    all: pose proof (at_split_member _ _ _ _ order) as member.
    all: cbn [concrete_ordered_schedule inherit_schedule inherit_state map In] in member.
    + contradiction.
    + destruct member as [<-|[]]. now apply context_declaration_descends.
  - assert (actual : rule Σ (j_ty Γ A) ps).
    { destruct A; inversion computed; constructor. }
    eapply (inherited_descent Σ Γ k (j_ty Γ A) ps before child after);
      [exact within|reflexivity| | | |exact order|exact passed].
    + eapply contextual_rank_positive; [reflexivity|].
      unfold raw_typing_rank. cbn [judgment_rank ordered_context]. destruct A; cbn [type_rank]; lia.
    + destruct A; inversion computed; subst.
      * repeat constructor; same_ambient.
      * constructor; [same_ambient|]. constructor; [same_ambient|].
        apply Forall_forall. intros Q (X & <- & _)%in_map_iff. same_ambient.
      * repeat constructor; same_ambient.
    + apply Forall_strict_reached. now apply structural_typing_rules_decrease with (Σ := Σ).
  - apply OrderedSchedule.ordered_term_row_computed in computed.
    destruct t as [i|Θ B s|h s|M C p s|M C p|b g B x y u s s' l r
      |P i|P s i|Xs Ys X bs p q r i|lf X C Ws u i];
      try solve [eapply basic_term_inherited_rank;
        [exact definitions|exact I|exact within|exact computed|exact order|exact passed]].
    + injection computed as <- _.
      exact (ordered_coherence_descent Σ Γ Θ B s A k child before after within order passed).
    + cbn [rule_tm] in computed.
      destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:contracted; [|discriminate].
      injection computed as <- _.
      exact (staged_contraction_call Σ Γ M K C p s A k child before after within contracted order passed).
    + cbn [rule_tm] in computed.
      destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:contracted; [|discriminate].
      injection computed as <- _.
      exact (staged_beta_call Σ Γ M K C p A k child before after within contracted order passed).
    + assert (tail : ps = j_side (s_signature P) :: sg_ok Γ P).
      { cbn [rule_tm] in computed. destruct (i <? sg_size P); [now injection computed|discriminate]. }
      subst ps. eapply staged_signature_member_rank;
        [exact within|apply signature_row_over_ambient| |exact order|exact passed].
      intros placed. exact (Logic.proj1 (placed_signature_typing_rules_decrease Σ _ P placed) i Γ A _ computed).
    + assert (tail : ps = j_side (s_signature P) :: sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))]).
      { cbn [rule_tm] in computed. destruct (i <? sg_mor P); [|discriminate].
        destruct (dir_of P); now injection computed. }
      subst ps. eapply (staged_signature_member_rank Σ Γ (lft P s i) A k P
        (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))]) child before after);
        [exact within| | |exact order|exact passed].
      * apply Forall_app. split; [apply signature_row_over_ambient|constructor; [same_ambient|constructor]].
      * intros placed. exact (Logic.proj2 (placed_signature_typing_rules_decrease Σ _ P placed) s i Γ A _ computed).
  - cbn [ordered_row checker_row] in computed.
    destruct (subst_ok Γ s Δ) as [qs|] eqn:flattened; [|discriminate].
    injection computed as <-.
    eapply (inherited_descent Σ Γ k (j_args Γ s Δ) qs before child after);
      [exact within|reflexivity| | | |exact order|exact passed].
    + eapply contextual_rank_positive; [reflexivity|].
      unfold raw_typing_rank. cbn [judgment_rank ordered_context]. lia.
    + exact (OrderedSchedule.flattened_row_over_ambient Γ s Δ qs flattened).
    + apply Forall_strict_reached. now eapply flattened_arguments_decrease.
  - injection computed as <-.
    exact (ordered_sub_descent Σ Γ s Δ k child before after within order).
  - cbn [ordered_row checker_row] in computed.
    destruct (ordered_side_result first_last_b any_b g); try discriminate.
    injection computed as <-.
    pose proof (at_split_member _ _ _ _ order) as member.
    cbn [concrete_ordered_schedule inherit_schedule map In] in member. contradiction.
  - unfold ordered_row, checker_row, ordered_natural_premises in computed.
    destruct (displayed_b P C D); [|discriminate]. injection computed as <-.
    eapply (inherited_descent Σ Γ k (j_natural Γ P C D) (natural_data_ok Γ D) before child after);
      [exact within|reflexivity| |apply OrderedSchedule.natural_row_over_ambient| |exact order|exact passed].
    + eapply contextual_rank_positive; [reflexivity|].
      unfold raw_typing_rank. cbn [judgment_rank ordered_context]. destruct P; cbn [signature_rank]; lia.
    + apply Forall_strict_reached. apply natural_typing_premises_decrease.
Qed.

Theorem concrete_ordered_calls_well_founded :
  definitions_ok Σ ->
  well_founded (fun child parent =>
    ordered_cache_valid Σ parent /\ scheduled_call Σ row concrete_ordered_schedule child parent).
Proof.
  intro checked. apply (well_founded_lt_compat _ (ordered_state_rank Σ)).
  intros child parent [valid call]. now apply concrete_ordered_rank_decreases.
Qed.

End ConcreteDescent.
