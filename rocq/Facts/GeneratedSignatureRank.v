(* Generator and lift edges over signatures built from the covered declaration rows. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SignatureRuleRank PartialSignatureRank
  ElReserve OverDeclarationRank
  TransportDeclarationRank FullValueRank FullStarRank.

Definition directly_ranked_entry (e : entry) : Prop :=
  match e with
  | carrier | proj _ | field _ _ | over _ | el _ _ | over_value_first _ _ | star_cell_first _ _ _ _
  | over_cell_first _ _ | over_cell _ _ _ _ | over_value _ _ => True
  | _ => False
  end.

Local Lemma directly_ranked_entry_context cost e es :
  directly_ranked_entry e -> signature_context_fits cost es -> signature_context_fits cost (e :: es).
Proof.
  intros covered prefix.
  split; [|exact prefix]. destruct e; try contradiction.
  - eapply Nat.le_trans; [apply ordinary_entry_context_rank; exact I|apply Nat.le_add_r].
  - eapply Nat.le_trans; [apply ordinary_entry_context_rank; exact I|apply Nat.le_add_r].
  - eapply Nat.le_trans; [apply el_entry_context_rank|apply Nat.le_add_r].
  - eapply Nat.le_trans; [apply ordinary_entry_context_rank; exact I|apply Nat.le_add_r].
  - apply over_declared_context_rank.
  - eapply Nat.le_trans; [apply over_value_context_rank|apply Nat.le_add_r].
  - eapply Nat.le_trans; [apply over_cell_context_rank|apply Nat.le_add_l].
  - eapply Nat.le_trans; [apply first_value_context_rank|apply Nat.le_add_r].
  - apply over_cell_first_context_rank.
  - eapply Nat.le_trans; [apply first_star_cell_context_rank|apply Nat.le_add_r].
Qed.

Lemma directly_ranked_signature_context cost es :
  Forall directly_ranked_entry es -> signature_context_fits cost es.
Proof.
  induction 1; [exact I|now apply directly_ranked_entry_context].
Qed.

Lemma placed_entries_context_fits cost m vis hid bz es :
  all_entries m vis hid bz es -> signature_context_fits cost es.
Proof.
  induction 1; [exact I|].
  destruct e; try solve [apply directly_ranked_entry_context; [exact I|assumption]].
  split; [|assumption].
  match goal with
  | placed : entry_ok _ _ _ _ _ (star_cell _ _ _ _ _) |- _ => inversion placed; subst
  end.
  eapply Nat.le_trans; [eapply placed_star_cell_context_rank; eassumption|apply Nat.le_add_r].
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

(* Forms and lifts check the signature side judgment before using the
   generated context. Its placement covers the full star comparison row. *)
Theorem placed_signature_typing_rules_decrease Σ cost P :
  first_or_last P ->
  (forall i, term_typing_rule_decreases Σ cost (gen P i)) /\
  (forall args i, term_typing_rule_decreases Σ cost (lft P args i)).
Proof.
  intros [bz placed]%first_or_last_entries.
  pose proof (placed_entries_context_fits cost _ _ _ _ _ placed) as fits.
  split; intros; [now apply generator_typing_rule_decreases|now apply lift_typing_rule_decreases].
Qed.
