(* A staged call pays for the declarations above its certified suffix. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OrderedChecker TypingRuleRank SignatureRuleRank
  GeneratedSignatureRank LiftContractionRuleRank PointContractionRuleRank
  ArrowContractionRuleRank ResidualContractionRuleRank RenamingInduction.

Definition cached_context_rank cost (Γ : list ty) k :=
  context_rank cost (skipn (length Γ - k) Γ).

Definition ordered_state_rank Σ (st : ordered_state) :=
  raw_typing_rank Σ (fst st) -
    cached_context_rank (typing_symbol_cost Σ) (ordered_context (fst st)) (snd st).

Lemma cached_context_rank_extension cost Γ Δ k :
  k <= length Γ ->
  cached_context_rank cost (Δ ++ Γ) k = cached_context_rank cost Γ k.
Proof.
  intro within. unfold cached_context_rank. rewrite length_app, skipn_app.
  rewrite skipn_all2 by lia.
  replace (length Δ + length Γ - k - length Δ) with (length Γ - k) by lia.
  reflexivity.
Qed.

Lemma cached_context_rank_le cost Γ k :
  cached_context_rank cost Γ k <= context_rank cost Γ.
Proof.
  unfold cached_context_rank.
  pose proof (SignatureRuleRank.context_rank_app cost (firstn (length Γ - k) Γ) (skipn (length Γ - k) Γ)) as split.
  rewrite firstn_skipn in split. lia.
Qed.

Lemma ordered_state_rank_uncached Σ J :
  ordered_state_rank Σ (J, 0) = raw_typing_rank Σ J.
Proof.
  unfold ordered_state_rank, cached_context_rank. cbn [fst snd].
  rewrite Nat.sub_0_r, skipn_all. apply Nat.sub_0_r.
Qed.

Lemma ordered_state_rank_certified Σ J :
  ordered_state_rank Σ (J, length (ordered_context J)) =
  raw_typing_rank Σ J - context_rank (typing_symbol_cost Σ) (ordered_context J).
Proof.
  unfold ordered_state_rank, cached_context_rank. cbn [fst snd].
  now rewrite Nat.sub_diag.
Qed.

Lemma raw_rank_pays_context Σ J :
  context_rank (typing_symbol_cost Σ) (ordered_context J) <= raw_typing_rank Σ J.
Proof.
  destruct J; unfold raw_typing_rank; cbn [ordered_context judgment_rank]; try lia; reflexivity.
Qed.

Lemma ordered_state_rank_shared_suffix Σ Γ k J P Δ :
  k <= length Γ ->
  ordered_context J = Γ ->
  ordered_context P = Δ ++ Γ ->
  raw_typing_rank Σ P < raw_typing_rank Σ J ->
  ordered_state_rank Σ (P, k) < ordered_state_rank Σ (J, k).
Proof.
  intros within parent_ctx child_ctx lower.
  pose proof (raw_rank_pays_context Σ P) as pays.
  pose proof (cached_context_rank_le (typing_symbol_cost Σ) (ordered_context P) k) as bounded.
  unfold ordered_state_rank. cbn [fst snd]. rewrite parent_ctx, child_ctx.
  rewrite cached_context_rank_extension by exact within.
  rewrite child_ctx, cached_context_rank_extension in bounded by exact within.
  rewrite child_ctx in pays.
  lia.
Qed.

Lemma ordered_side_rank Σ g : ordered_state_rank Σ (j_side g, 0) = 0.
Proof. reflexivity. Qed.

Lemma ordered_term_rank_positive Σ Γ t A k :
  0 < ordered_state_rank Σ (j_tm Γ t A, k).
Proof.
  unfold ordered_state_rank, raw_typing_rank. cbn [fst snd ordered_context judgment_rank].
  pose proof (cached_context_rank_le (typing_symbol_cost Σ) Γ k).
  pose proof (TypingRuleRank.term_rank_positive (typing_symbol_cost Σ) t). lia.
Qed.

Definition accepted_before Σ J ps :=
  exists before after, ps = before ++ J :: after /\ Forall (derivable Σ) before.

Lemma accepted_before_member Σ J ps : accepted_before Σ J ps -> In J ps.
Proof. intros (before & after & -> & _). apply in_or_app. now right; left. Qed.

Lemma accepted_before_guard Σ J g ps :
  accepted_before Σ J (j_side g :: ps) ->
  J = j_side g \/ (side_holds g /\ In J ps).
Proof.
  intros ([|head before] & after & equal & passed); cbn [app] in equal.
  - left. congruence.
  - inversion equal; subst head ps.
    right. split.
    + exact (derivable_side_holds Σ g (Forall_inv passed)).
    + apply in_or_app. now right; left.
Qed.

Local Lemma morphism_prefix_bound Σ cost Γ P s K J :
  contracts_to Γ (eMor P s) = Some K ->
  accepted_before Σ J (premises K) ->
  judgment_rank cost J <= context_rank cost Γ + signature_rank cost P + arguments_rank cost s.
Proof.
  intro computed.
  apply (f_equal (option_map premises)) in computed.
  cbn [contracts_to] in computed.
  destruct (subst_ok Γ s (sg_ctx (entries P))) as [args|] eqn:built; [|discriminate].
  injection computed as <-. intro reached.
  apply accepted_before_guard in reached as [->|[placed listed]]; [cbn [judgment_rank]; lia|].
  destruct (any_signature_entries P placed) as [bz entries_ok].
  pose proof (placed_entries_context_fits cost _ _ _ _ _ entries_ok) as fits.
  change (In J (sg_ok Γ P ++ args)) in listed.
  apply in_app_or in listed as [signature|arguments].
  - pose proof (signature_premises_rank cost Γ P fits) as bound.
    apply Forall_forall with (x := J) in bound; [cbn beta in bound; lia|exact signature].
  - pose proof (flattened_arguments_decrease cost Γ s _ args built) as bound.
    unfold typing_rule_decreases in bound.
    apply Forall_forall with (x := J) in bound; [cbn [judgment_rank] in bound; lia|exact arguments].
Qed.

Local Lemma lift_prefix_bound Σ cost Γ P s K J :
  contracts_to Γ (eLift P s) = Some K ->
  accepted_before Σ J (premises K) ->
  judgment_rank cost J <= context_rank cost Γ + signature_rank cost P + arguments_rank cost s.
Proof.
  intros computed reached.
  destruct (lift_contraction_data Γ P s K computed) as (qs & built & row & _).
  rewrite row in reached.
  apply accepted_before_guard in reached as [->|[placed listed]]; [cbn [judgment_rank]; lia|].
  pose proof (lift_contraction_input_premises_rank cost Γ P s K computed placed) as bound.
  apply Forall_forall with (x := J) in bound; [exact bound|].
  rewrite row. now right.
Qed.

Local Lemma active_telescope_scale_positive P : 0 < morphism_telescope_scale P.
Proof.
  change (0 < if single_carrier_signature P then 16 else 1).
  destruct (single_carrier_signature P); lia.
Qed.

Local Lemma signature_input_pays_prefix cost P s :
  signature_rank cost P + arguments_rank cost s <= telescope_rank cost (eLift P s) /\
  signature_rank cost P + arguments_rank cost s <= telescope_rank cost (eMor P s).
Proof.
  pose proof (active_telescope_scale_positive P) as positive.
  split; cbn [telescope_rank].
  all: change (signature_rank cost P + arguments_rank cost s <=
    morphism_telescope_scale P * (1 + signature_rank cost P + arguments_rank cost s)).
  all: nia.
Qed.

Local Lemma prefix_bound_using_conb Σ cost Γ M K C p J :
  contracts_to Γ (motive_tel M) = Some K ->
  term_typing_rule_decreases Σ cost (conb M C p) ->
  In J (premises K) ->
  judgment_rank cost J < judgment_rank cost (j_tm Γ (conb M C p) star).
Proof.
  intros computed decreases listed.
  assert (row : exists A, rule_tm Σ Γ (conb M C p) =
    Some (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C;
      j_tm Γ p (C[^ point_ K])], A)).
  { cbn [rule_tm]. rewrite computed. now eexists. }
  destruct row as [A row].
  specialize (decreases Γ A _ row). unfold typing_rule_decreases in decreases.
  apply Forall_forall with (x := J) in decreases; [exact decreases|].
  apply in_or_app. now left.
Qed.

Lemma staged_contraction_prefix_rank Σ cost Γ M K C p J :
  contracts_to Γ (motive_tel M) = Some K ->
  accepted_before Σ J (premises K) ->
  judgment_rank cost J < judgment_rank cost (j_tm Γ (conb M C p) star).
Proof.
  intros computed reached.
  destruct M as [E|P s sources d F G]; cbn [motive_tel] in computed.
  - destruct E as [lf g A u|P s|P s|Xs Ys A bs a b r|lf A X Ws t].
    + eapply prefix_bound_using_conb; [exact computed| |].
      * exact (Logic.proj2 (point_contraction_typing_rules_decrease Σ cost lf g A u C p)).
      * now apply accepted_before_member in reached.
    + pose proof (lift_prefix_bound Σ cost Γ P s K J computed reached).
      pose proof (Logic.proj1 (signature_input_pays_prefix cost P s)).
      cbn [judgment_rank term_rank motive_rank]. lia.
    + pose proof (morphism_prefix_bound Σ cost Γ P s K J computed reached).
      pose proof (Logic.proj2 (signature_input_pays_prefix cost P s)).
      cbn [judgment_rank term_rank motive_rank]. lia.
    + eapply prefix_bound_using_conb; [exact computed| |].
      * exact (Logic.proj2 (arrow_contraction_typing_rules_decrease Σ cost Xs Ys A bs a b r C p)).
      * now apply accepted_before_member in reached.
    + eapply prefix_bound_using_conb; [exact computed| |].
      * exact (Logic.proj2 (residual_contraction_typing_rules_decrease Σ cost lf A X Ws t C p)).
      * now apply accepted_before_member in reached.
  - pose proof (morphism_prefix_bound Σ cost Γ P s K J computed reached) as below.
    pose proof (Logic.proj2 (signature_input_pays_prefix cost P s)) as paid.
    cbn [judgment_rank term_rank motive_rank].
    change (signature_rank cost P + arguments_rank cost s <=
      morphism_telescope_scale P * (1 + signature_rank cost P + arguments_rank cost s)) in paid.
    unfold arguments_rank in *. lia.
Qed.

Local Lemma relative_contraction_condition_rank Σ Γ M K C :
  contracts_to Γ (motive_tel M) = Some K ->
  let J := motive_condition Γ K M C in
  ordered_state_rank Σ (J, length (ordered_context J)) <=
    motive_rank (typing_symbol_cost Σ) M + type_rank (typing_symbol_cost Σ) C.
Proof.
  intro computed. cbv zeta. rewrite ordered_state_rank_certified.
  unfold raw_typing_rank. destruct M as [E|P s sources d F G]; cbn [motive_condition motive_tel] in *.
  - apply (f_equal (option_map (fun K => condition K C))) in computed.
    destruct E as [lf g A u|P s|P s|Xs Ys A bs a b r|lf A X Ws t];
      cbn [contracts_to] in computed.
    + injection computed as <-. cbn [condition judgment_rank ordered_context]. lia.
    + destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))); try discriminate;
        injection computed as <-; cbn [condition judgment_rank ordered_context]; lia.
    + destruct (subst_ok Γ s (sg_ctx (entries P))); try discriminate; injection computed as <-.
      cbn [condition judgment_rank ordered_context motive_rank].
      pose proof (Logic.proj2 (signature_input_pays_prefix (typing_symbol_cost Σ) P s)). lia.
    + injection computed as <-. cbn [condition judgment_rank ordered_context]. lia.
    + injection computed as <-. cbn [condition judgment_rank ordered_context]. lia.
  - cbn [judgment_rank ordered_context motive_rank].
    pose proof (Logic.proj2 (signature_input_pays_prefix (typing_symbol_cost Σ) P s)) as paid.
    change (signature_rank (typing_symbol_cost Σ) P + arguments_rank (typing_symbol_cost Σ) s <=
      morphism_telescope_scale P * (1 + signature_rank (typing_symbol_cost Σ) P + arguments_rank (typing_symbol_cost Σ) s)) in paid.
    unfold arguments_rank in *. lia.
Qed.

Lemma ordered_conb_pays_core Σ Γ M C p A k :
  motive_rank (typing_symbol_cost Σ) M + type_rank (typing_symbol_cost Σ) C +
    term_rank (typing_symbol_cost Σ) p <
  ordered_state_rank Σ (j_tm Γ (conb M C p) A, k).
Proof.
  pose proof (cached_context_rank_le (typing_symbol_cost Σ) Γ k).
  unfold ordered_state_rank, raw_typing_rank. cbn [fst snd ordered_context judgment_rank term_rank]. lia.
Qed.

Lemma staged_contraction_certified_core_rank Σ Γ M K C p A k J :
  contracts_to Γ (motive_tel M) = Some K ->
  In J [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p (C[^ point_ K])] ->
  ordered_state_rank Σ (J, length (ordered_context J)) < ordered_state_rank Σ (j_tm Γ (conb M C p) A, k).
Proof.
  intros computed [<-|[<-|[<-|[]]]].
  all: eapply Nat.le_lt_trans; [|apply ordered_conb_pays_core].
  - rewrite ordered_state_rank_certified. unfold raw_typing_rank. cbn [judgment_rank ordered_context]. lia.
  - eapply Nat.le_trans; [exact (relative_contraction_condition_rank Σ Γ M K C computed)|lia].
  - rewrite ordered_state_rank_certified. unfold raw_typing_rank. cbn [judgment_rank ordered_context]. lia.
Qed.

Lemma ordered_conb_rank_into_con Σ Γ M C p args A k :
  ordered_state_rank Σ (j_tm Γ (conb M C p) A, k) <=
  ordered_state_rank Σ (j_tm Γ (con M C p args) A, k).
Proof.
  unfold ordered_state_rank, raw_typing_rank. cbn [fst snd ordered_context judgment_rank term_rank]. lia.
Qed.

Lemma staged_certified_con_arguments_rank Σ Γ M K C p args A k :
  ordered_state_rank Σ (j_args Γ args (telescope K), length Γ) <
    ordered_state_rank Σ (j_tm Γ (con M C p args) A, k).
Proof.
  change (ordered_state_rank Σ (j_args Γ args (telescope K),
    length (ordered_context (j_args Γ args (telescope K)))) <
    ordered_state_rank Σ (j_tm Γ (con M C p args) A, k)).
  rewrite (ordered_state_rank_certified Σ (j_args Γ args (telescope K))).
  pose proof (cached_context_rank_le (typing_symbol_cost Σ) Γ k).
  unfold ordered_state_rank, raw_typing_rank. cbn [fst snd ordered_context judgment_rank term_rank].
  unfold arguments_rank. lia.
Qed.
