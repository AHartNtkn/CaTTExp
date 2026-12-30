(* The subjects of the fibration and inverse premises in a signature are
   displayed in its entries. Their requested types do not affect the rank.
   The remaining cost comes from forming the context of each prefix. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank.

Lemma fibration_part_rank cost G i :
  term_rank cost (part_of G i) <= 1 + arguments_rank cost G.
Proof.
  unfold part_of. destruct (Nat.lt_ge_cases (7 - i) (length G)) as [inside|outside].
  - pose proof (member_size_le_sum (term_rank cost) (nth (7 - i) G (var 0)) G
      (nth_In G (var 0) inside)) as listed.
    unfold arguments_rank. lia.
  - rewrite nth_overflow by exact outside. change (1 <= 1 + arguments_rank cost G). lia.
Qed.

Fixpoint value_family_subject_rank cost (w : value) {struct w} :
  forall f i, In f (value_families w) ->
    term_rank cost (part_of (data f) i) <= value_rank cost w
with family_subject_rank cost N (F : family) {struct F} :
  forall f i, In f (family_data N F) ->
    term_rank cost (part_of (data f) i) <= family_rank cost F.
Proof.
  - destruct w as [X t N F|N F|Z P]; cbn [value_families]; intros f i listed; try contradiction.
    all: pose proof (family_subject_rank cost N F f i listed) as below.
    all: cbn [value_rank]; lia.
  - destruct F as [v s G|w]; cbn [family_data]; intros f i listed.
    + destruct listed as [<-|[]]. exact (fibration_part_rank cost G i).
    + pose proof (value_family_subject_rank cost w f i listed) as below.
      cbn [family_rank]; lia.
Defined.

Lemma entry_family_subject_rank cost e f i :
  In f (entry_families e) -> term_rank cost (part_of (data f) i) <= entry_rank cost e.
Proof.
  destruct e; cbn [entry_families]; intros listed; try contradiction.
  all: try apply in_app_or in listed as [listed|listed].
  all: apply (value_family_subject_rank cost _ f i) in listed.
  all: cbn [entry_rank].
  all: try solve [unfold full_value_entry_limit; lia].
  all: match goal with
       | |- _ <= star_comparison_limit _ * ?operands =>
           eapply Nat.le_trans with (1 * operands); [lia|];
           apply Nat.mul_le_mono_r; unfold star_comparison_limit; lia
       end.
Qed.

Local Lemma entry_families_typing_rank cost Γ e :
  Forall (fun J => judgment_rank cost J <= context_rank cost Γ + entry_rank cost e)
    (families_ok Γ (entry_families e)).
Proof.
  apply Forall_forall. intros J [f [listed [i [<- _]]%in_map_iff]]%in_flat_map.
  cbn [judgment_rank]. pose proof (entry_family_subject_rank cost e f i listed). lia.
Qed.

Local Lemma entry_inverse_typing_rank cost Γ es e :
  Forall (fun J => judgment_rank cost J <= context_rank cost Γ + entry_rank cost e)
    (inverse_ok Γ es e).
Proof.
  destruct e; cbn [inverse_ok]; try constructor.
  destruct i as [|i2 [|i1 [|third rest]]]; try constructor.
  destruct (value_map es w c) as [[P Q] m].
  repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank entry_rank sum_sizes fold_right]; lia.
Qed.

(* The local increment can pay for syntax copied from earlier declarations.
   Family and inverse premise subjects still use only the displayed entry. *)
Fixpoint signature_context_fits cost es : Prop :=
  match es with
  | [] => True
  | e :: es =>
      context_rank cost (map (part_ty es e) (rev (seq 0 (entry_size e)))) <=
        entry_rank cost e + entry_prefix_multiplier e es *
        entry_prefix_charge_basis e (entry_rank cost e) (signature_prefix_rank (entry_rank cost) es) /\
      signature_context_fits cost es
  end.

Local Lemma context_rank_app cost Γ Δ :
  context_rank cost (Γ ++ Δ) = context_rank cost Γ + context_rank cost Δ.
Proof. unfold context_rank. apply sum_sizes_app. Qed.

Lemma signature_context_rank cost es :
  signature_context_fits cost es -> context_rank cost (sg_ctx es) <= signature_prefix_rank (entry_rank cost) es.
Proof.
  induction es as [|e es IH]; [intros _; reflexivity|].
  intros [entry prefix]. specialize (IH prefix).
  cbn [sg_ctx]. rewrite context_rank_app.
  change (context_rank cost (map (part_ty es e) (rev (seq 0 (entry_size e)))) +
    context_rank cost (sg_ctx es) <= entry_rank cost e +
      entry_prefix_multiplier e es *
        entry_prefix_charge_basis e (entry_rank cost e) (signature_prefix_rank (entry_rank cost) es) +
      signature_prefix_rank (entry_rank cost) es). lia.
Qed.

Lemma entry_premises_rank cost Γ es :
  signature_context_fits cost es ->
  Forall (fun P => judgment_rank cost P <= context_rank cost Γ + signature_prefix_rank (entry_rank cost) es)
    (entry_premises Γ es).
Proof.
  induction es as [|e es IH]; [constructor|].
  intros [_ prefix]. specialize (IH prefix).
  pose proof (signature_context_rank cost es prefix) as below.
  cbn [entry_premises]. rewrite !Forall_app.
  split; [|split].
  - eapply Forall_impl; [|exact (entry_families_typing_rank cost (sg_ctx es ++ Γ) e)].
    intros P P_below. rewrite context_rank_app in P_below.
    change (judgment_rank cost P <= context_rank cost Γ +
      (entry_rank cost e + entry_prefix_multiplier e es *
        entry_prefix_charge_basis e (entry_rank cost e) (signature_prefix_rank (entry_rank cost) es) +
        signature_prefix_rank (entry_rank cost) es)).
    lia.
  - eapply Forall_impl; [|exact (entry_inverse_typing_rank cost (sg_ctx es ++ Γ) es e)].
    intros P P_below. rewrite context_rank_app in P_below.
    change (judgment_rank cost P <= context_rank cost Γ +
      (entry_rank cost e + entry_prefix_multiplier e es *
        entry_prefix_charge_basis e (entry_rank cost e) (signature_prefix_rank (entry_rank cost) es) +
        signature_prefix_rank (entry_rank cost) es)). lia.
  - eapply Forall_impl; [|exact IH].
    intros P P_below. change (judgment_rank cost P <= context_rank cost Γ +
      (entry_rank cost e + entry_prefix_multiplier e es *
        entry_prefix_charge_basis e (entry_rank cost e) (signature_prefix_rank (entry_rank cost) es) +
        signature_prefix_rank (entry_rank cost) es)).
    cbn beta in P_below. lia.
Qed.

Lemma signature_premises_rank cost Γ P :
  signature_context_fits cost (entries P) ->
  Forall (fun J => judgment_rank cost J <= context_rank cost Γ + signature_rank cost P)
    (sg_ok Γ P).
Proof.
  destruct P as [d es]. intros fits. unfold sg_ok. cbn [entries signature_rank].
  apply Forall_cons.
  - cbn [judgment_rank]. rewrite context_rank_app.
    pose proof (signature_context_rank cost es fits). lia.
  - eapply Forall_impl; [|exact (entry_premises_rank cost Γ es fits)]. intros J below. cbn beta in below. lia.
Qed.

Lemma generator_typing_rule_decreases Σ cost P i :
  signature_context_fits cost (entries P) -> term_typing_rule_decreases Σ cost (gen P i).
Proof.
  intros fits Γ A ps evaluated. cbn [rule_tm] in evaluated.
  destruct (i <? sg_size P); [|discriminate]. injection evaluated as <- _.
  apply Forall_cons. { cbn [judgment_rank term_rank]; lia. }
  eapply Forall_impl; [|exact (signature_premises_rank cost Γ P fits)].
  intros J below. cbn beta in below. cbn [judgment_rank term_rank]; lia.
Qed.

Lemma lift_typing_rule_decreases Σ cost P s i :
  signature_context_fits cost (entries P) -> term_typing_rule_decreases Σ cost (lft P s i).
Proof.
  intros fits Γ A ps evaluated. cbn [rule_tm] in evaluated.
  destruct (i <? sg_mor P); [|discriminate]. destruct (dir_of P); injection evaluated as <- _.
  all: apply Forall_cons; [cbn [judgment_rank term_rank]; lia|].
  all: change (typing_rule_decreases cost (j_tm Γ (lft P s i) A)
    (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))])).
  all: unfold typing_rule_decreases; rewrite Forall_app; split.
  all: try solve [eapply Forall_impl; [|exact (signature_premises_rank cost Γ P fits)];
    intros J below; cbn beta in below; cbn [judgment_rank term_rank]; lia].
  all: apply Forall_cons; [|constructor].
  all: change (context_rank cost Γ + arguments_rank cost s + 1 <
    context_rank cost Γ + (1 + signature_rank cost P + arguments_rank cost s)).
  all: destruct P; cbn [signature_rank]; lia.
Qed.

Lemma ordinary_entry_context_rank cost es e :
  (match e with carrier | proj _ | field _ _ => True | _ => False end) ->
  context_rank cost (map (part_ty es e) (rev (seq 0 (entry_size e)))) <= entry_rank cost e.
Proof.
  destruct e; intros ordinary; try contradiction.
  all: cbn [part_ty entry_size rev seq app map entry_rank context_rank type_rank term_rank sum_sizes fold_right]; lia.
Qed.

Lemma ordinary_signature_context_fits cost es :
  Forall (fun e => match e with carrier | proj _ | field _ _ => True | _ => False end) es ->
  signature_context_fits cost es.
Proof.
  induction 1 as [|e es ordinary _ IH]; [exact I|].
  split; [|exact IH]. eapply Nat.le_trans; [now apply ordinary_entry_context_rank|lia].
Qed.
