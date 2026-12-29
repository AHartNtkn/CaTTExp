(* A pullback is a fixed signature instantiated at five terms. Its two
   projections have the same weight as its total-object generator. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions SignatureRuleRank SourceSubstitution.

Local Lemma pull_template_rank cost i :
  term_rank cost (gen (pull_sg (var 4) (var 3) (var 2) (var 1) (var 0)) i) <= 128.
Proof. cbv. lia. Qed.

Lemma pull_part_rank cost E S_ X p f i :
  term_rank cost (gen (pull_sg E S_ X p f) i) <= 128 * (1 + arguments_rank cost [f; p; X; S_; E]).
Proof.
  set (args := [f; p; X; S_; E]).
  change (term_rank cost (gen (pull_sg (sub (at_ args) (var 4)) (sub (at_ args) (var 3))
    (sub (at_ args) (var 2)) (sub (at_ args) (var 1)) (sub (at_ args) (var 0))) i) <=
    128 * (1 + arguments_rank cost args)).
  rewrite <- subst_pull_part.
  eapply Nat.le_trans.
  - apply substituted_term_rank with (k := 1 + arguments_rank cost args); [lia|apply argument_at_rank].
  - apply Nat.mul_le_mono_r, pull_template_rank.
Qed.

Fixpoint value_totals_rank cost w {struct w} :
  term_rank cost (val_total w) <= value_rank cost w /\
  term_rank cost (val_map w) <= value_rank cost w
with family_totals_rank cost F {struct F} :
  term_rank cost (fam_total F) <= family_rank cost F /\
  term_rank cost (fam_map F) <= family_rank cost F.
Proof.
  - destruct w as [X t N F|N F|Z P]; cbn [val_total val_map value_rank].
    + pose proof (family_totals_rank cost F) as [total map_]. unfold pull.
      split; eapply Nat.le_trans; [apply pull_part_rank| |apply pull_part_rank|].
      all: cbn [arguments_rank sum_sizes fold_right]; lia.
    + pose proof (family_totals_rank cost F) as [total map_]. split; lia.
    + cbn [term_rank]; split; lia.
  - destruct F as [v s G|w]; cbn [fam_total fam_map family_rank].
    + split; apply fibration_part_rank.
    + pose proof (value_totals_rank cost w) as [total map_]. split; lia.
Defined.
