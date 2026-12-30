(* The residual telescope uses one plug in a fixed two-input coherence.
   Only its displayed list of remaining inputs varies in length. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingRuleRank SyntaxRankActions PostcomposeRank
  PartialSignatureRank SignatureRuleRank InverseResidualSubstitution PointContractionRuleRank.

Local Lemma residual_generator_rank cost left A C i :
  term_rank cost (gen (res_sg left A C) i) <= 7 + term_rank cost A + term_rank cost C.
Proof.
  rewrite InverseResidualSubstitution.residual_signature_shape.
  pose proof (weakening_term_rank cost 1 A).
  pose proof (weakening_term_rank cost 1 C).
  destruct left; cbn [term_rank signature_rank signature_prefix_rank entry_rank type_rank
    entry_prefix_multiplier reads_prefix sum_sizes fold_right]; lia.
Qed.

Local Lemma residual_evaluation_head left A C Ws f :
  eval_at left A C Ws f =
  let n := length Ws in
  let inputs := if left then [A; resid left A C] else [resid left A C; A] in
  let numbered := vs 3 n in
  gencoh ([star;star;star] ++ repeat star n ++
    [maps numbered (var (if left then 1 else 0)); maps [var 0;var 1] (var 2)])
    (maps (if left then var 0 :: numbered else numbered ++ [var 1]) (var 2))
    (inputs ++ [C] ++ Ws ++ [f; gen (res_sg left A C) 1]).
Proof.
  destruct left; unfold eval_at;
    cbn [whisk dim hom_of map_cel faces length whisk_ trivial forallb andb
      plug_obs plug_maps plug_ob_args plug_map_args flat_map inputs output face_args flat_ins
      base_of gap_of term app Nat.add generic combine seq map whisk_hom ty_of base_ty fold_left];
    change (vs 0 2) with [var 0; var 1];
    cbn [flat_ins repeat app]; repeat rewrite app_nil_r; reflexivity.
Qed.

Local Lemma argument_rank_numbered cost offset n :
  arguments_rank cost (vs offset n) = n.
Proof.
  assert (count : forall xs, arguments_rank cost (map var xs) = length xs).
  { intro xs. induction xs as [|i xs IH]; [reflexivity|].
    change (S (arguments_rank cost (map var xs)) = S (length xs)). now rewrite IH. }
  unfold vs. now rewrite count, length_seq.
Qed.

Local Lemma argument_rank_length cost xs :
  length xs <= arguments_rank cost xs.
Proof.
  induction xs as [|t xs IH]; [reflexivity|].
  change (S (length xs) <= term_rank cost t + arguments_rank cost xs).
  pose proof (TypingRuleRank.term_rank_positive cost t). lia.
Qed.

Lemma residual_evaluation_rank cost left A C Ws f :
  term_rank cost (eval_at left A C Ws f) <=
    34 + 5*arguments_rank cost Ws + 3*term_rank cost A + 3*term_rank cost C + term_rank cost f.
Proof.
  pose proof (residual_generator_rank cost left A C 0) as residual.
  change (term_rank cost (resid left A C) <= 7 + term_rank cost A + term_rank cost C) in residual.
  pose proof (residual_generator_rank cost left A C 1) as evaluation.
  pose proof (argument_rank_numbered cost 3 (length Ws)).
  pose proof (argument_rank_length cost Ws).
  rewrite residual_evaluation_head.
  eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
  destruct left; cbv beta iota zeta in *; cbn [type_rank].
  all: unfold context_rank, arguments_rank in *;
    rewrite !sum_sizes_app, PostcomposeRank.sum_sizes_repeat;
    cbn [sum_sizes fold_right type_rank];
    fold (arguments_rank cost (vs 3 (length Ws)));
    try change (fold_right (fun t n => term_rank cost t + n) 0 (vs 3 (length Ws)))
      with (arguments_rank cost (vs 3 (length Ws)));
    rewrite ?argument_rank_numbered;
    unfold arguments_rank;
    repeat match goal with |- context[term_rank ?weight (var ?i)] => change (term_rank weight (var i)) with 1 end; lia.
Qed.

Local Lemma weakened_arguments_rank cost n args :
  arguments_rank cost (wks n args) <= arguments_rank cost args.
Proof.
  induction args as [|t args IH]; [reflexivity|].
  change (term_rank cost (wk n t) + arguments_rank cost (wks n args) <=
    term_rank cost t + arguments_rank cost args).
  apply Nat.add_le_mono; [apply weakening_term_rank|exact IH].
Qed.

Local Lemma residual_input_rank cost (left : bool) A Ws :
  arguments_rank cost (if left then A :: Ws else Ws ++ [A]) =
    term_rank cost A + arguments_rank cost Ws.
Proof.
  destruct left; [reflexivity|]. unfold arguments_rank. rewrite sum_sizes_app.
  change (sum_sizes (term_rank cost) Ws + (term_rank cost A + 0) =
    term_rank cost A + sum_sizes (term_rank cost) Ws). lia.
Qed.

Local Lemma residual_map_type_rank cost (left : bool) A C Ws :
  type_rank cost (maps (if left then A :: Ws else Ws ++ [A]) C) =
    1 + term_rank cost A + arguments_rank cost Ws + term_rank cost C.
Proof.
  change (1 + arguments_rank cost (if left then A :: Ws else Ws ++ [A]) + term_rank cost C =
    1 + term_rank cost A + arguments_rank cost Ws + term_rank cost C).
  rewrite residual_input_rank. lia.
Qed.

Lemma residual_telescope_context_rank cost Γ left A C Ws t K :
  contracts_to Γ (eRes left A C Ws t) = Some K ->
  context_rank cost (telescope K) <= telescope_rank cost (eRes left A C Ws t).
Proof.
  cbn [contracts_to]. intros [= <-].
  pose proof (residual_generator_rank cost left A C 0) as residual.
  change (term_rank cost (resid left A C) <= 7 + term_rank cost A + term_rank cost C) in residual.
  pose proof (residual_evaluation_rank cost left (wk 1 A) (wk 1 C) (wks 1 Ws) (var 0)) as evaluation.
  change (term_rank cost (eval_at left (wk 1 A) (wk 1 C) (wks 1 Ws) (var 0)) <=
    34 + 5*arguments_rank cost (wks 1 Ws) + 3*term_rank cost (wk 1 A) + 3*term_rank cost (wk 1 C) + 1) in evaluation.
  pose proof (weakening_term_rank cost 1 A).
  pose proof (weakening_term_rank cost 1 C).
  pose proof (weakening_term_rank cost 1 t).
  pose proof (weakened_arguments_rank cost 1 Ws).
  cbn [telescope context_rank sum_sizes fold_right res_part].
  rewrite equality_type_rank.
  change (S (1 + (1 + arguments_rank cost
      (if left then wk 1 A :: wks 1 Ws else wks 1 Ws ++ [wk 1 A]) + term_rank cost (wk 1 C)) +
      term_rank cost (eval_at left (wk 1 A) (wk 1 C) (wks 1 Ws) (var 0)) + term_rank cost (wk 1 t)) +
      (S (1 + arguments_rank cost Ws + term_rank cost (resid left A C)) + 0) <=
      64 * (1 + (arguments_rank cost Ws + term_rank cost A + term_rank cost C + term_rank cost t))).
  rewrite residual_input_rank. lia.
Qed.

Theorem residual_contraction_typing_rules_decrease Σ cost left A C Ws t B p :
  let M := ordinary_motive (eRes left A C Ws t) in
  (forall args, term_typing_rule_decreases Σ cost (con M B p args)) /\
  term_typing_rule_decreases Σ cost (conb M B p).
Proof.
  apply ordinary_contraction_typing_rules_decrease.
  intros Γ K evaluates.
  pose proof (residual_telescope_context_rank cost Γ left A C Ws t K evaluates) as local_context.
  cbn [contracts_to] in evaluates. injection evaluates as <-.
  cbn [telescope telescope_rank] in local_context.
  cbn [premises condition app].
  repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank telescope]; rewrite ?SignatureRuleRank.context_rank_app, ?residual_map_type_rank;
    cbn [telescope_rank]; unfold arguments_rank in *; lia.
Qed.
