(* Recorded source covariance at the source entry’s cut. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient OrdinaryMorphismFormation RecordedSignatureSyntax
  RelativePlacementTransport SourceSubstitution.
From CaTTExp.Facts Require Export RelativePlaceLookup.
Import ListNotations.

Lemma variable_place_recorded_motive_covariance es r i :
  is_place es i -> recorded es (var i) (Some r) -> recorded_motive_target es r (var i).
Proof.
  intros place [_ [X weakened]].
  set (later := firstn (length es - r) es) in *.
  set (earlier := skipn (length es - r) es).
  destruct X as [j| | | | | | | | |]; try discriminate.
  change (var (total entry_size later + j) = var i) in weakened. injection weakened as <-.
  unfold recorded_motive_target, source_at_record, source_later, source_earlier. cbv beta iota zeta. fold later earlier.
  change (cov (dummies (total mor_size earlier) ++ earlier) [] None
    (wk (total mor_size earlier) (unwk (total entry_size later) (wk (total entry_size later) (var j))))).
  rewrite unwk_wk. apply cov_carrier.
  change (is_place (dummies (total mor_size earlier) ++ earlier) (total mor_size earlier + j)).
  change (is_place es (total entry_size later + j)) in place.
  rewrite <- (firstn_skipn (length es - r) es) in place at 1.
  fold later earlier in place.
  apply is_place_at_suffix in place.
  pose proof (NaturalityAmbient.dummies_entry_size (total mor_size earlier) []) as width.
  rewrite app_nil_r, Nat.add_0_r in width.
  replace (total mor_size earlier + j) with (total entry_size (dummies (total mor_size earlier)) + j) by lia.
  now apply is_place_at_suffix.
Qed.

Theorem recorded_covariant_motive_target es r X :
  cov es [] None X -> recorded es X (Some r) -> recorded_motive_target es r X.
Proof.
  intros covariance [_ [S lowered]].
  set (later := source_later es r) in *.
  set (earlier := source_earlier es r).
  change (wk (total entry_size later) S = X) in lowered. subst X.
  assert (layout : later ++ earlier = es) by apply firstn_skipn.
  unfold recorded_motive_target, source_at_record. fold earlier later.
  rewrite unwk_wk. apply covariance_after_morphism_dummies.
  apply (covariance_after_arbitrary_cut later). now rewrite layout.
Qed.

Lemma operation_source_from_covariance es X r :
  cov es [] None X -> recorded es X r -> operation_source es X r.
Proof.
  intros covariance record. destruct r as [r|].
  - apply recorded_operation_source; [exact record|exact covariance|].
    now apply recorded_covariant_motive_target.
  - destruct record as [Y <-]. apply omitted_operation_source.
Qed.

Lemma recorded_source_after_entry es e X r :
  recorded es X r -> recorded (e :: es) (wk (entry_size e) X) r.
Proof.
  destruct r as [r|].
  - intros [bound [Y <-]]. split; [cbn [length]; lia|].
    exists Y. cbn [length]. replace (S (length es) - r) with (S (length es - r)) by lia.
    cbn [firstn total]. now rewrite wk_add.
  - intros [Y <-]. exists Y. cbn [total]. now rewrite wk_add.
Qed.

Lemma operation_source_after_entry es e X r :
  operation_source es X r -> operation_source (e :: es) (wk (entry_size e) X) r.
Proof.
  destruct 1 as [Y|Y r record covariance motive].
  - rewrite wk_add. apply omitted_operation_source.
  - apply recorded_operation_source.
    + now apply recorded_source_after_entry.
    + pose proof (covariance_after_prefix [e] es Y covariance) as shifted.
      cbn [app total] in shifted. now rewrite Nat.add_0_r in shifted.
    + destruct record as [bound [W <-]].
      unfold recorded_motive_target, source_at_record, source_later, source_earlier in motive |- *.
      cbn [length]. replace (S (length es) - r) with (S (length es - r)) by lia.
      cbn [firstn skipn total]. rewrite wk_add, !unwk_wk. now rewrite unwk_wk in motive.
Qed.

Lemma operation_sources_from_recorded es Xs R :
  Forall2 (recorded es) Xs R ->
  (forall X r, In X Xs -> recorded es X (Some r) -> operation_source es X (Some r)) ->
  Forall2 (operation_source es) Xs R.
Proof.
  induction 1 as [|X r Xs R head tail IH]; intros resolve; [constructor|].
  constructor.
  - destruct r as [r|].
    + apply resolve; [now left|exact head].
    + destruct head as [W <-]. apply omitted_operation_source.
  - apply IH. intros S q member record. apply resolve; [now right|exact record].
Qed.
