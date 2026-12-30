(* The first part of a family entry can use a derived total object. Its
   declared family is either El's list of variables or the empty fallback. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SignatureRuleRank ValueRankBuilders SignatureScope.

Local Lemma target_family_total_rank cost es A :
  term_rank cost (fam_total (wk_fam 0 (target_fam es A))) = 1.
Proof.
  unfold target_fam, el_of.
  destruct (locate es (target_of A)) as [[[[later e] earlier] index]|]; [|reflexivity].
  destruct later as [|first rest]; [reflexivity|].
  destruct first; try solve [destruct e; reflexivity].
  all: destruct rest as [|second rest]; [destruct e; reflexivity|].
  all: destruct second, e; reflexivity.
Qed.

Lemma first_value_context_rank cost es w r :
  context_rank cost (map (part_ty es (over_value_first w r))
    (rev (seq 0 (entry_size (over_value_first w r))))) <= entry_rank cost (over_value_first w r).
Proof.
  change (context_rank cost [part_ty es (over_value_first w r) 0] <= 3 + value_rank cost w).
  cbn [part_ty]. destruct (declared es) as [[A records] index]. rewrite wk_value_zero.
  pose proof (Logic.proj1 (value_totals_rank cost w)) as total.
  cbn [context_rank sum_sizes fold_right type_rank term_rank].
  rewrite target_family_total_rank. lia.
Qed.

Local Lemma normalized_type_rank cost g A : type_rank cost (ty_of (set_gap g (view A))) = type_rank cost A.
Proof.
  induction A as [|Xs Z|k h A IH t u]; [reflexivity|reflexivity|].
  unfold ty_of, set_gap in *. cbn [view faces base_of gap_of] in *.
  rewrite fold_left_app. cbn [fold_left type_rank]. now rewrite IH.
Qed.

Local Lemma equality_type_rank cost A t u :
  type_rank cost (eqT A t u) = 1 + type_rank cost A + term_rank cost t + term_rank cost u.
Proof.
  unfold eqT, eq_. cbn [type_rank].
  replace (last_gap (view A)) with (set_gap (gap_of (last_gap (view A))) (view A)) by
    (unfold last_gap; destruct (view A) as [b g [|f fs]]; reflexivity).
  now rewrite normalized_type_rank.
Qed.

Local Lemma iterated_equality_rank cost bs A :
  type_rank cost (fold_left (fun T ab => eqT T (fst ab) (snd ab)) bs A) =
    type_rank cost A + length bs + sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b)) bs.
Proof.
  revert A. induction bs as [|[t u] bs IH]; intros A.
  - cbn [length sum_sizes fold_right fold_left]. lia.
  - cbn [fold_left fst snd]. rewrite IH, equality_type_rank.
    change (1 + type_rank cost A + term_rank cost t + term_rank cost u + length bs +
      sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b)) bs =
      type_rank cost A + S (length bs) + (term_rank cost t + term_rank cost u +
      sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b)) bs)). lia.
Qed.

Lemma first_star_cell_context_rank cost es F G r bs :
  context_rank cost (map (part_ty es (star_cell_first F G r bs))
    (rev (seq 0 (entry_size (star_cell_first F G r bs))))) <= entry_rank cost (star_cell_first F G r bs).
Proof.
  change (context_rank cost [star_first_type F G bs] <=
    2 + length bs + value_rank cost F + value_rank cost G +
      sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b)) bs).
  change (S (type_rank cost (star_first_type F G bs)) + 0 <=
    2 + length bs + value_rank cost F + value_rank cost G +
      sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b)) bs).
  unfold star_first_type, star_ends. destruct (star_sign F G); rewrite iterated_equality_rank.
  all: pose proof (Logic.proj1 (value_totals_rank cost F)) as F_total.
  all: pose proof (Logic.proj1 (value_totals_rank cost G)) as G_total.
  all: cbn [type_rank sum_sizes fold_right]; unfold sum_sizes; lia.
Qed.

Lemma signature_with_first_parts_context_fits cost es :
  Forall (fun e => match e with
    | carrier | proj _ | field _ _ | over_value_first _ _ | star_cell_first _ _ _ _ => True
    | _ => False
    end) es -> signature_context_fits cost es.
Proof.
  induction 1 as [|e es covered _ IH]; [exact I|].
  split; [|exact IH]. eapply Nat.le_trans; [|apply Nat.le_add_r].
  destruct e; try contradiction.
  all: first [apply ordinary_entry_context_rank; exact I
    | apply first_value_context_rank | apply first_star_cell_context_rank].
Qed.

Theorem signature_with_first_parts_typing_rules_decrease Σ cost P :
  Forall (fun e => match e with
    | carrier | proj _ | field _ _ | over_value_first _ _ | star_cell_first _ _ _ _ => True
    | _ => False
    end) (entries P) ->
  (forall i, term_typing_rule_decreases Σ cost (gen P i)) /\
  (forall args i, term_typing_rule_decreases Σ cost (lft P args i)).
Proof.
  intros covered.
  pose proof (signature_with_first_parts_context_fits cost (entries P) covered) as fits.
  split; intros; [now apply generator_typing_rule_decreases|now apply lift_typing_rule_decreases].
Qed.
