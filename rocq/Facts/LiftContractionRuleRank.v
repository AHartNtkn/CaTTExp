(* The initial lift-contraction premises are those of the lift term,
   with its displayed arguments flattened by the rule table. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import RuleWidths LiftRenaming TypingRuleRank
  SignatureRuleRank GeneratedSignatureRank.

Lemma lift_contraction_data Γ P s K :
  contracts_to Γ (eLift P s) = Some K ->
  exists qs,
    subst_ok Γ s (sg_ctx (entries P)) = Some qs /\
    premises K = j_side (s_signature P) :: sg_ok Γ P ++ qs /\
    (forall C, condition K C = j_side (s_maps C)) /\
    (let '(sigma, tau) := match dir_of P with First => (gens P, s) | Last => (s, gens P) end in
     telescope K = mor_ctx P sigma tau (one_mor (dir_of P) (entries P) sigma)).
Proof.
  cbn [contracts_to].
  destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))) as [qs|]; try discriminate;
    intros [= <-]; exists qs; repeat split.
Qed.

Lemma lift_contraction_argument_width Γ P s K :
  contracts_to Γ (eLift P s) = Some K -> length s = sg_size P.
Proof.
  intros [qs [listed _]]%lift_contraction_data.
  apply subst_ok_length in listed. now rewrite sg_ctx_length in listed.
Qed.

Lemma lift_contraction_input_premises_rank cost Γ P s K :
  contracts_to Γ (eLift P s) = Some K -> first_or_last P ->
  Forall (fun J => judgment_rank cost J <= context_rank cost Γ + signature_rank cost P + arguments_rank cost s)
    (premises K).
Proof.
  intros [qs (listed & order & _)]%lift_contraction_data [bz placed]%first_or_last_entries.
  rewrite order. apply Forall_cons; [cbn [judgment_rank]; lia|].
  apply Forall_app. split.
  - pose proof (placed_entries_context_fits cost _ _ _ _ _ placed) as fits.
    eapply Forall_impl; [|exact (signature_premises_rank cost Γ P fits)].
    intros J below. cbn beta in below. lia.
  - pose proof (flattened_arguments_decrease cost Γ s _ qs listed) as below.
    unfold typing_rule_decreases in below.
    eapply Forall_impl; [|exact below]. intros J smaller.
    cbn [judgment_rank] in smaller. lia.
Qed.

Lemma lift_contraction_noncontext_premises_rank cost Γ P s K C t :
  contracts_to Γ (eLift P s) = Some K -> first_or_last P ->
  Forall (fun J => judgment_rank cost J <=
    context_rank cost Γ + signature_rank cost P + arguments_rank cost s + type_rank cost C + term_rank cost t)
    (premises K ++ [condition K C; j_tm Γ t (C[^ point_ K])]).
Proof.
  intros evaluates placed. apply Forall_app. split.
  - eapply Forall_impl; [|exact (lift_contraction_input_premises_rank cost Γ P s K evaluates placed)].
    intros J below. cbn beta in below. lia.
  - destruct (lift_contraction_data Γ P s K evaluates) as [qs (_ & _ & side & _)].
    rewrite side. repeat apply Forall_cons; try apply Forall_nil; cbn [judgment_rank]; lia.
Qed.
