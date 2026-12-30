(* A one-carrier frame has a single morphism type. Its raw rank pays
   for that type and for the signature inspected by naturality. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import PointContractionRuleRank SignatureRuleRank SyntaxRankActions TypingSyntaxRank.

Local Ltac reduce_carrier_frame := cbn [contracts_to entries dir_of sg_size sg_mor sg_ctx part_ty entry_size mor_size total
  subst_ok gens map rev seq app Nat.add Nat.sub Nat.leb
  mor_ctx mor_ty comp_ty wk_sg tr_sg tr_entry nth wks vs].

Local Lemma carrier_context_cons_rank cost A Γ :
  context_rank cost (A :: Γ) = S (type_rank cost A) + context_rank cost Γ.
Proof. reflexivity. Qed.

Local Lemma carrier_context_nil_rank cost : context_rank cost [] = 0.
Proof. reflexivity. Qed.

Local Ltac finish_carrier_premises :=
  cbn [premises telescope motive_condition condition sg_ok entry_premises families_ok entry_families inverse_ok app];
  reduce_carrier_frame; repeat apply Forall_cons; try apply Forall_nil;
  cbn [judgment_rank motive_rank telescope_rank morphism_telescope_scale checker_telescope_scale carrier_telescope_scale
    single_carrier_signature entries type_rank term_rank signature_rank signature_prefix_rank entry_rank
    entry_prefix_multiplier reads_prefix];
  rewrite ?SignatureRuleRank.context_rank_app, ?carrier_context_cons_rank, ?carrier_context_nil_rank;
  unfold arguments_rank; cbn [sum_sizes fold_right fst snd type_rank term_rank]; lia.

Lemma carrier_lift_typing_rules_decrease Σ cost d s C p :
  let M := ordinary_motive (eLift (Sg d [carrier]) s) in
  (forall args, term_typing_rule_decreases Σ cost (con M C p args)) /\
  term_typing_rule_decreases Σ cost (conb M C p).
Proof.
  apply ordinary_contraction_typing_rules_decrease. intros Γ K evaluates.
  destruct d; destruct s as [|x [|y s]];
    cbn [contracts_to dir_of entries sg_ctx entry_size seq map rev app subst_ok part_ty] in evaluates; try discriminate.
  all: injection evaluates as <-.
  all: pose proof (weakening_term_rank cost 0 x) as source.
  all: pose proof (weakening_term_rank cost 0 (gen (Sg First [carrier]) 0)) as first.
  all: pose proof (weakening_term_rank cost 0 (gen (Sg Last [carrier]) 0)) as last.
  all: cbn [term_rank signature_rank signature_prefix_rank entry_rank entry_prefix_multiplier reads_prefix] in first, last.
  all: cbn [telescope]; reduce_carrier_frame; finish_carrier_premises.
Qed.

Lemma carrier_morphism_typing_rules_decrease Σ cost M d s C p :
  motive_tel M = eMor (Sg d [carrier]) s ->
  (forall args, term_typing_rule_decreases Σ cost (con M C p args)) /\
  term_typing_rule_decreases Σ cost (conb M C p).
Proof.
  intros same. apply contraction_typing_rules_decrease. intros Γ K evaluates.
  rewrite same in evaluates.
  destruct s as [|x [|y s]]; cbn [contracts_to entries sg_ctx entry_size seq map rev app subst_ok part_ty] in evaluates; try discriminate.
  injection evaluates as <-.
  pose proof (weakening_term_rank cost 1 x) as shifted.
  pose proof (weakening_term_rank cost 0 (wk 1 x)) as source.
  assert (target : term_rank cost (wk 0 (var 0)) = 1) by reflexivity.
  destruct M as [E|P sigma sources variance F G]; cbn [motive_tel] in same.
  - subst E. reduce_carrier_frame. finish_carrier_premises.
  - injection same as signature arguments. subst P sigma.
    reduce_carrier_frame. finish_carrier_premises.
Qed.
