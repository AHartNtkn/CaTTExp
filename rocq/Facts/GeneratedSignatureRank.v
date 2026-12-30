(* Generator and lift edges over signatures built from the covered declaration rows. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SignatureRuleRank PartialSignatureRank
  ElReserve OverDeclarationRank
  TransportDeclarationRank.

Definition directly_ranked_entry (e : entry) : Prop :=
  match e with
  | carrier | proj _ | field _ _ | over _ | el _ _ | over_value_first _ _ | star_cell_first _ _ _ _
  | over_cell_first _ _ | over_cell _ _ _ _ => True
  | _ => False
  end.

Lemma directly_ranked_signature_context cost es :
  Forall directly_ranked_entry es -> signature_context_fits cost es.
Proof.
  induction 1 as [|e es covered _ IH]; [exact I|].
  split; [|exact IH]. destruct e; try contradiction.
  - eapply Nat.le_trans; [apply ordinary_entry_context_rank; exact I|apply Nat.le_add_r].
  - eapply Nat.le_trans; [apply ordinary_entry_context_rank; exact I|apply Nat.le_add_r].
  - eapply Nat.le_trans; [apply el_entry_context_rank|apply Nat.le_add_r].
  - eapply Nat.le_trans; [apply ordinary_entry_context_rank; exact I|apply Nat.le_add_r].
  - apply over_declared_context_rank.
  - eapply Nat.le_trans; [apply over_cell_context_rank|apply Nat.le_add_l].
  - eapply Nat.le_trans; [apply first_value_context_rank|apply Nat.le_add_r].
  - apply over_cell_first_context_rank.
  - eapply Nat.le_trans; [apply first_star_cell_context_rank|apply Nat.le_add_r].
Qed.

Theorem directly_ranked_signature_typing_rules_decrease Σ cost P :
  Forall directly_ranked_entry (entries P) ->
  (forall i, term_typing_rule_decreases Σ cost (gen P i)) /\
  (forall args i, term_typing_rule_decreases Σ cost (lft P args i)).
Proof.
  intro covered.
  pose proof (directly_ranked_signature_context cost (entries P) covered) as fits.
  split; intros; [now apply generator_typing_rule_decreases|now apply lift_typing_rule_decreases].
Qed.
