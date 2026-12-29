(* The actual recorded source motive at a variable place. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient RecordedSignatureSyntax SourceSubstitution.
Import ListNotations.

Local Definition locate_part later es i :=
  option_map (fun '(_, e, _, j) => (e, j)) (locate_ later es i).

Local Lemma locate_part_ignores_later later later' es i :
  locate_part later es i = locate_part later' es i.
Proof.
  revert later later' i. induction es as [|e es IH]; intros later later' i; [reflexivity|].
  unfold locate_part. cbn [locate_]. destruct (i <? entry_size e); [reflexivity|].
  apply IH.
Qed.

Local Lemma locate_part_after_prefix before es i :
  locate_part [] (before ++ es) (total entry_size before + i) = locate_part [] es i.
Proof.
  induction before as [|e before IH]; [reflexivity|].
  unfold locate_part at 1. cbn [app total locate_].
  assert (outside : (entry_size e + total entry_size before + i <? entry_size e) = false)
    by (apply Nat.ltb_ge; lia).
  rewrite outside.
  replace (entry_size e + total entry_size before + i - entry_size e) with
    (total entry_size before + i) by lia.
  change (locate_part [e] (before ++ es) (total entry_size before + i) = locate_part [] es i).
  rewrite (locate_part_ignores_later [e] []). exact IH.
Qed.

Local Lemma locate_part_before_suffix later es after i :
  i < total entry_size es ->
  locate_part later (es ++ after) i = locate_part later es i.
Proof.
  revert later i. induction es as [|e es IH]; intros later i inside.
  - cbn [total] in inside. lia.
  - unfold locate_part. cbn [app locate_ total] in *.
    destruct (i <? entry_size e) eqn:found; [reflexivity|].
    apply IH. apply Nat.ltb_ge in found. lia.
Qed.

Local Definition place_at_part x : Prop :=
  match x with
  | Some (carrier, _) => True
  | Some (el _ _, j) => S j = fib_size
  | _ => False
  end.

Local Lemma place_at_part_iff es i :
  is_place es i <-> place_at_part (locate_part [] es i).
Proof.
  unfold is_place, comp_index, locate, locate_part.
  destruct (locate_ [] es i) as [[[[after e] before] j]|]; [|simpl; tauto].
  destruct e; cbn [option_map place_at_part]; try (split; [intro H; now apply H|contradiction]).
  - intuition discriminate.
  - destruct (S j =? fib_size) eqn:at_part.
    + apply Nat.eqb_eq in at_part. intuition discriminate.
    + apply Nat.eqb_neq in at_part. intuition.
Qed.

Lemma is_place_at_suffix before es i :
  is_place (before ++ es) (total entry_size before + i) <-> is_place es i.
Proof. now rewrite !place_at_part_iff, locate_part_after_prefix. Qed.

Lemma is_place_before_suffix before es i :
  i < total entry_size before -> (is_place (before ++ es) i <-> is_place before i).
Proof. intro inside. now rewrite !place_at_part_iff, locate_part_before_suffix. Qed.

Local Lemma carrier_at_part es i :
  is_carrier es i =
  match locate_part [] es i with Some (carrier, _) => true | _ => false end.
Proof.
  unfold is_carrier, locate, locate_part.
  destruct (locate_ [] es i) as [[[[after e] before] j]|]; [now destruct e|reflexivity].
Qed.

Lemma carrier_at_suffix before es i :
  carrier_at (before ++ es) (total entry_size before + i) <-> carrier_at es i.
Proof.
  rewrite <- !SourceMap.is_carrier_iff, !carrier_at_part.
  now rewrite locate_part_after_prefix.
Qed.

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
