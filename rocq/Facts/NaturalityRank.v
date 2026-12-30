(* A naturality premise may check the total object of a displayed
   pullback, including the tensor of its displayed sources. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingRuleRank SignatureRuleRank SyntaxRankActions
  ValueRankBuilders FullValueRank DiskProjectionSubstitution.

Local Lemma tensor_source_rank cost X Y :
  term_rank cost (tensor X Y) <= 7 + term_rank cost X + term_rank cost Y.
Proof.
  unfold tensor. rewrite DiskProjectionSubstitution.tensor_signature_shape.
  pose proof (weakening_term_rank cost 1 X).
  pose proof (weakening_term_rank cost 1 Y).
  cbn [term_rank signature_rank signature_prefix_rank entry_rank type_rank
    entry_prefix_multiplier reads_prefix sum_sizes fold_right].
  lia.
Qed.

Lemma motive_source_rank cost sources :
  term_rank cost (motive_source sources) <= 4 + 8 * arguments_rank cost sources.
Proof.
  induction sources as [|X [|Y sources] IH].
  - change (4 <= 4). reflexivity.
  - change (term_rank cost X <= 4 + 8 * (term_rank cost X + 0)). lia.
  - change (term_rank cost (tensor X (motive_source (Y :: sources))) <=
      4 + 8 * (term_rank cost X + arguments_rank cost (Y :: sources))).
    pose proof (tensor_source_rank cost X (motive_source (Y :: sources))).
    pose proof (TypingRuleRank.term_rank_positive cost X). lia.
Qed.

Local Lemma displayed_value_rank cost F :
  value_rank cost (motive_value_term F) <= motive_value_rank cost F.
Proof. destruct F; cbn [motive_value_term motive_value_rank]; lia. Qed.

Lemma motive_total_rank cost sources F :
  term_rank cost (motive_total (motive_source sources) F) <=
  1024 * (1 + (arguments_rank cost sources + motive_value_rank cost F)).
Proof.
  destruct F as [w|w f]; cbn [motive_total motive_value_rank].
  - pose proof (value_totals_rank cost w) as [total _]. lia.
  - pose proof (pull_part_rank cost (val_total w) (motive_source sources) (val_source w) (val_map w) f 0) as pull_bound.
    change (term_rank cost (pull (val_total w) (motive_source sources) (val_source w) (val_map w) f) <=
      128 * (1 + (term_rank cost f + (term_rank cost (val_map w) + (term_rank cost (val_source w) +
        (term_rank cost (motive_source sources) + (term_rank cost (val_total w) + 0))))))) in pull_bound.
    pose proof (value_totals_rank cost w) as [total map_].
    pose proof (value_source_rank cost w).
    pose proof (motive_source_rank cost sources). lia.
Qed.

Local Lemma displayed_natural_payload_rank cost Γ sources d F G :
  Forall (fun J => judgment_rank cost J <= context_rank cost Γ +
    natural_family_reserve (arguments_rank cost sources + motive_value_rank cost F + motive_value_rank cost G))
    (natural_data_ok Γ (displayed_families sources d F G)).
Proof.
  pose proof (motive_total_rank cost sources F) as first.
  pose proof (motive_total_rank cost sources G) as second.
  pose proof (displayed_value_rank cost F) as F_size.
  pose proof (displayed_value_rank cost G) as G_size.
  unfold natural_family_reserve. apply Forall_forall. intros K listed.
  cbn [natural_data_ok natural_families] in listed.
  apply in_app_or in listed as [family|other].
  - apply in_flat_map in family as [f [family selected]].
    apply in_map_iff in selected as [i [<- _]].
    apply in_app_or in family as [left|right].
    + pose proof (value_family_subject_rank cost _ f i left).
      cbn [judgment_rank]. lia.
    + pose proof (value_family_subject_rank cost _ f i right).
      cbn [judgment_rank]. lia.
  - apply in_app_or in other as [source|total].
    + apply in_map_iff in source as [S_ [<- listed]].
      pose proof (member_size_le_sum (term_rank cost) S_ sources listed).
      cbn [judgment_rank]. unfold arguments_rank in *. lia.
    + destruct total as [<-|[<-|[]]]; cbn [judgment_rank]; lia.
Qed.

Lemma natural_typing_premises_decrease cost Γ P C D :
  typing_rule_decreases cost (j_natural Γ P C D) (natural_data_ok Γ D).
Proof.
  destruct D as [|sources d F G]; [constructor|].
  assert (positive : 0 < signature_rank cost P) by (destruct P; cbn [signature_rank]; lia).
  eapply Forall_impl; [|exact (displayed_natural_payload_rank cost Γ sources d F G)].
  intros J below. cbn beta in below. cbn [judgment_rank]. lia.
Qed.
