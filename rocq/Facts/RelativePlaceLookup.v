(* Relative lookup across a split in an entry list. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import SourceMap.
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

(* No projection or El companion straddles the split when the last newer
   entry is neither kind of companion. *)
Definition detached_prefix (before : list entry) : Prop :=
  match rev before with proj _ :: _ | el _ _ :: _ => False | _ => True end.

Lemma detached_prefix_append before tail :
  detached_prefix before -> detached_prefix tail -> detached_prefix (before ++ tail).
Proof.
  unfold detached_prefix. intros first second. rewrite rev_app_distr.
  destruct (rev tail) as [|e rest]; [exact first|]. exact second.
Qed.

Local Lemma locate_accumulated later es i :
  locate_ later es i = option_map (fun '(newer, e, earlier, j) => (newer ++ later, e, earlier, j)) (locate_ [] es i).
Proof.
  assert (aligned : forall left right es i,
    locate_ (left ++ right) es i =
    option_map (fun '(newer, e, earlier, j) => (newer ++ right, e, earlier, j)) (locate_ left es i)).
  { intros left right es0. induction es0 as [|e es0 IH] in left |- *; intros j; [reflexivity|].
    cbn [locate_]. destruct (j <? entry_size e); [reflexivity|].
    exact (IH (e :: left) _). }
  exact (aligned [] later es i).
Qed.

Local Lemma locate_past_prefix later before es i :
  locate_ later (before ++ es) (total entry_size before + i) =
  locate_ (rev before ++ later) es i.
Proof.
  induction before as [|e before IH] in later |- *; [reflexivity|].
  cbn [app total locate_ rev].
  assert (past : (entry_size e + total entry_size before + i <? entry_size e) = false) by
    (apply Nat.ltb_ge; lia).
  rewrite past. replace (entry_size e + total entry_size before + i - entry_size e) with
    (total entry_size before + i) by lia.
  now rewrite IH, <- app_assoc.
Qed.

Local Lemma locate_before_suffix later before es i :
  i < total entry_size before ->
  locate_ later (before ++ es) i =
  option_map (fun '(newer, e, earlier, j) => (newer, e, earlier ++ es, j))
    (locate_ later before i).
Proof.
  induction before as [|e before IH] in later, i |- *; intros inside.
  - cbn [total] in inside. lia.
  - cbn [app locate_]. destruct (i <? entry_size e) eqn:local; [reflexivity|].
    apply IH. apply Nat.ltb_ge in local. cbn [total] in inside. lia.
Qed.

Lemma el_of_before_suffix before es i :
  i < total entry_size before -> el_of (before ++ es) i = el_of before i.
Proof.
  intro inside. unfold el_of, locate. rewrite locate_before_suffix by exact inside.
  destruct (locate_ [] before i) as [[[[newer e] earlier] j]|]; [|reflexivity].
  now destruct newer as [|e0 [|e1 newer]], e.
Qed.

Local Lemma wk_fam_variables k v s start n :
  wk_fam k (Fam v s (vs start n)) = Fam v s (vs (k + start) n).
Proof.
  unfold vs. cbn [wk_fam tr_fam]. f_equal. rewrite map_map.
  induction n as [|n IH] in start |- *; [reflexivity|].
  cbn [seq map]. rewrite IH, Nat.add_succ_r. reflexivity.
Qed.

Local Definition entry_el i newer e :=
  match newer, e with
  | el v s :: _, carrier => Some (Fam v s (vs (i - fib_size) fib_size))
  | proj _ :: el v s :: _, carrier => Some (Fam v s (vs (i - 1 - fib_size) fib_size))
  | _, _ => None
  end.

Local Lemma noncarrier_has_no_el i newer e : e <> carrier -> entry_el i newer e = None.
Proof.
  intro different. destruct newer as [|a [|b tail]]; [reflexivity| |].
  - destruct a; try reflexivity. destruct e; try contradiction; reflexivity.
  - destruct a,b; try reflexivity; destruct e; try contradiction; reflexivity.
Qed.

Definition el_lookup_neutral prefix :=
  match rev prefix with
  | el _ _ :: _ | proj _ :: el _ _ :: _ => False
  | _ => True
  end.

Lemma detached_prefix_el_lookup_neutral prefix :
  detached_prefix prefix -> el_lookup_neutral prefix.
Proof.
  unfold detached_prefix, el_lookup_neutral.
  destruct (rev prefix) as [|e tail]; [exact id|].
  destruct e; tauto.
Qed.

Lemma el_lookup_neutral_append before band :
  detached_prefix before -> el_lookup_neutral band -> el_lookup_neutral (before ++ band).
Proof.
  unfold detached_prefix, el_lookup_neutral. rewrite rev_app_distr.
  destruct (rev band) as [|e rest].
  - cbn [app]. destruct (rev before) as [|a tail]; [tauto|].
    destruct a; tauto.
  - destruct e; cbn [app]; try solve [tauto].
    destruct rest as [|a rest].
    + cbn [app]. destruct (rev before) as [|b tail]; [tauto|]. destruct b; tauto.
    + destruct a; tauto.
Qed.

Lemma el_of_at_neutral_suffix before es i :
  el_lookup_neutral before ->
  el_of (before ++ es) (total entry_size before + i) =
    option_map (wk_fam (total entry_size before)) (el_of es i).
Proof.
  intro neutral. unfold el_of, locate.
  rewrite locate_past_prefix, locate_accumulated, app_nil_r.
  destruct (locate_ [] es i) as [[[[newer e] earlier] j]|] eqn:found; [|reflexivity].
  change (entry_el (total entry_size before + i) (newer ++ rev before) e =
    option_map (wk_fam (total entry_size before)) (entry_el i newer e)).
  destruct e; try (now rewrite !noncarrier_has_no_el by discriminate).
  pose proof (locate_decomposition _ _ _ _ _ _ _ found) as (_ & _ & offset).
  destruct newer as [|e newer].
  - unfold el_lookup_neutral in neutral.
    destruct (rev before) as [|e tail]; [reflexivity|].
    destruct e; try reflexivity; try contradiction.
    destruct tail as [|e tail]; [reflexivity|]. destruct e; try reflexivity; contradiction.
  - destruct e; try reflexivity.
    + destruct newer as [|e newer].
      * unfold el_lookup_neutral in neutral.
        destruct (rev before) as [|e tail]; [reflexivity|].
        destruct e; try reflexivity; contradiction.
      * destruct e; try reflexivity.
        cbn [entry_el app option_map]. rewrite wk_fam_variables.
        cbn [total entry_size] in offset.
        replace (total entry_size before + i - 1 - fib_size)
          with (total entry_size before + (i - 1 - fib_size)) by lia.
        reflexivity.
    + cbn [entry_el app option_map]. rewrite wk_fam_variables.
      cbn [total entry_size] in offset.
      replace (total entry_size before + i - fib_size)
        with (total entry_size before + (i - fib_size)) by lia.
      reflexivity.
Qed.

Lemma el_of_at_detached_suffix before es i :
  detached_prefix before ->
  el_of (before ++ es) (total entry_size before + i) =
    option_map (wk_fam (total entry_size before)) (el_of es i).
Proof.
  intro detached. now apply el_of_at_neutral_suffix, detached_prefix_el_lookup_neutral.
Qed.

Lemma detached_prefix_nonempty_suffix before es :
  es <> [] -> (detached_prefix (before ++ es) <-> detached_prefix es).
Proof.
  intros nonempty. unfold detached_prefix. rewrite rev_app_distr.
  destruct (rev es) as [|e es'] eqn:empty; [|reflexivity].
  exfalso. apply nonempty. rewrite <- (rev_involutive es), empty. reflexivity.
Qed.

Definition no_base_entry (e : entry) : Prop :=
  match e with proj _ | el _ _ => False | _ => True end.

Local Lemma locate_no_base_prefix es : forall latest i,
  Forall no_base_entry latest -> Forall no_base_entry es ->
  match locate_ latest es i with
  | Some (before, _, _, _) => Forall no_base_entry before
  | None => True
  end.
Proof.
  induction es as [|e es IH]; intros latest i L R; [exact I|].
  cbn [locate_]. destruct (i <? entry_size e); [exact L|].
  apply IH; [constructor; [exact (Forall_inv R)|exact L]|exact (Forall_inv_tail R)].
Qed.

Lemma no_base_lookups es i : Forall no_base_entry es ->
  proj_of es i = None /\ el_of es i = None.
Proof.
  intro plain. unfold proj_of, el_of, locate.
  pose proof (locate_no_base_prefix es [] i (Forall_nil _) plain) as found.
  destruct (locate_ [] es i) as [[[[latest e] earlier] j]|]; [|now split].
  destruct latest as [|a more]; [now destruct e|].
  pose proof (Forall_inv found) as first.
  destruct a; try contradiction; now destruct e.
Qed.

Lemma no_base_entries_detached es :
  Forall no_base_entry es -> detached_prefix es.
Proof.
  intro plain. apply Forall_rev in plain.
  unfold detached_prefix. destruct (rev es) as [|e rest]; [exact I|].
  pose proof (Forall_inv plain) as head. now destruct e.
Qed.
