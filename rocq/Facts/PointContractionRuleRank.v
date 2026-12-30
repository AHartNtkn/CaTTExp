(* The point telescope copies its base type and endpoint under one
   binder. The terms introduced in requested premise types carry no
   separate charge in a term judgment. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions SignatureRuleRank.

Lemma point_telescope_rank cost Γ left g A u K :
  contracts_to Γ (ePt left g A u) = Some K ->
  context_rank cost (telescope K) <= telescope_rank cost (ePt left g A u).
Proof.
  cbn [contracts_to]. intros [= <-].
  pose proof (weakening_type_rank cost 1 A).
  pose proof (weakening_term_rank cost 1 u).
  destruct left; cbn [telescope context_rank sum_sizes fold_right type_rank telescope_rank term_rank]; lia.
Qed.

Local Lemma point_core_premises_rank cost Γ left g A u K C p :
  contracts_to Γ (ePt left g A u) = Some K ->
  Forall (fun J => judgment_rank cost J <=
    context_rank cost Γ + telescope_rank cost (ePt left g A u) + type_rank cost C + term_rank cost p)
    (premises K ++ [j_ty (telescope K ++ Γ) C; condition K C; j_tm Γ p (C[^ point_ K])]).
Proof.
  intro evaluates. pose proof (point_telescope_rank cost _ _ _ _ _ _ evaluates) as local_context.
  cbn [contracts_to] in evaluates. injection evaluates as <-.
  cbn [telescope telescope_rank] in local_context.
  cbn [premises condition app].
  repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank telescope]; rewrite ?SignatureRuleRank.context_rank_app;
    cbn [telescope_rank]; lia.
Qed.

Lemma contraction_typing_rules_decrease Σ cost M C p :
  (forall Γ K, contracts_to Γ (motive_tel M) = Some K ->
    Forall (fun J => judgment_rank cost J <=
      context_rank cost Γ + motive_rank cost M + type_rank cost C + term_rank cost p)
      (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p (C[^ point_ K])])) ->
  (forall args, term_typing_rule_decreases Σ cost (con M C p args)) /\
  term_typing_rule_decreases Σ cost (conb M C p).
Proof.
  intros core. split.
  - intros args Γ B ps row.
    destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:evaluates;
      cbn [rule_tm motive_tel] in row; rewrite evaluates in row; try discriminate.
    injection row as <- _.
    unfold typing_rule_decreases.
    change (Forall (fun J => judgment_rank cost J < judgment_rank cost (j_tm Γ (con M C p args) B))
      (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p (C[^ point_ K])] ++ [j_args Γ args (telescope K)])).
    rewrite app_assoc, Forall_app. split.
    + eapply Forall_impl; [|exact (core Γ K evaluates)].
      intros J lower. cbn beta in lower. cbn [judgment_rank term_rank motive_rank].
      unfold arguments_rank. lia.
    + apply Forall_cons; [|constructor].
      cbn [judgment_rank term_rank motive_rank]. unfold arguments_rank. lia.
  - intros Γ B ps row.
    destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:evaluates;
      cbn [rule_tm motive_tel] in row; rewrite evaluates in row; try discriminate.
    injection row as <- _.
    unfold typing_rule_decreases.
    eapply Forall_impl; [|exact (core Γ K evaluates)].
    intros J lower. cbn beta in lower. cbn [judgment_rank term_rank motive_rank]. lia.
Qed.

Lemma ordinary_contraction_typing_rules_decrease Σ cost E C p :
  (forall Γ K, contracts_to Γ E = Some K ->
    Forall (fun J => judgment_rank cost J <=
      context_rank cost Γ + telescope_rank cost E + type_rank cost C + term_rank cost p)
      (premises K ++ [j_ty (telescope K ++ Γ) C; condition K C; j_tm Γ p (C[^ point_ K])])) ->
  let M := ordinary_motive E in
  (forall args, term_typing_rule_decreases Σ cost (con M C p args)) /\
  term_typing_rule_decreases Σ cost (conb M C p).
Proof.
  intros core. cbv zeta. apply contraction_typing_rules_decrease.
  intros Γ K evaluates. apply Forall_impl with
    (P := fun J => judgment_rank cost J <= context_rank cost Γ + telescope_rank cost E + type_rank cost C + term_rank cost p).
  - intros J lower. cbn beta in lower. cbn [motive_rank]. lia.
  - exact (core Γ K evaluates).
Qed.

Theorem point_contraction_typing_rules_decrease Σ cost left g A u C p :
  let M := ordinary_motive (ePt left g A u) in
  (forall args, term_typing_rule_decreases Σ cost (con M C p args)) /\
  term_typing_rule_decreases Σ cost (conb M C p).
Proof.
  apply ordinary_contraction_typing_rules_decrease.
  intros Γ K evaluates. exact (point_core_premises_rank cost Γ left g A u K C p evaluates).
Qed.
