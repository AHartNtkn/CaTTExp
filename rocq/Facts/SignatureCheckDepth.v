(* A fixed signature-checking depth rejects arbitrarily long formed signatures. *)
From Stdlib Require Import List Lia.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Kernel Require Import Judgments.
Import ListNotations.

Lemma entries_b_length_bound fuel m vis hid bz es :
  entries_b fuel m vis hid bz es = true -> length es < fuel.
Proof.
  revert es. induction fuel as [|fuel IH]; intro es; [discriminate|].
  destruct es as [|e es]; [cbn [length]; lia|].
  change (entries_b fuel m vis hid bz es && entry_b fuel m vis hid bz es e = true ->
    S (length es) < S fuel).
  rewrite andb_true_iff. intros [accepted _]. apply IH in accepted. lia.
Qed.

Lemma placed_b_length_bound fuel m vis hid bz P :
  placed_b fuel m vis hid bz P = true -> S (length (entries P)) < fuel.
Proof.
  destruct fuel as [|fuel]; [discriminate|].
  change (entries_b fuel m vis hid bz (entries P) && forallb full_entry_b (entries P) &&
    closed_b (entries P) = true -> S (length (entries P)) < S fuel).
  rewrite !andb_true_iff. intros [[accepted _] _].
  apply entries_b_length_bound in accepted. lia.
Qed.

Lemma has_entries_count n es : has_entries n es = (n <=? length es).
Proof.
  revert es. induction n as [|n IH]; intros [|e es]; try reflexivity.
  exact (IH es).
Qed.

Lemma signature_budget_short_count fuel P :
  side_budget_short fuel (s_signature P) = (fuel <=? S (length (entries P))).
Proof. destruct fuel; [reflexivity|apply has_entries_count]. Qed.

Lemma side_budget_short_rejects fuel s :
  side_budget_short fuel s = true -> side_b_at fuel s = false.
Proof.
  destruct s as [| | | |P|P]; try discriminate.
  - rewrite signature_budget_short_count. intro short. apply Nat.leb_le in short.
    change (first_or_last_b fuel P = false).
    destruct (first_or_last_b fuel P) eqn:result; [|reflexivity].
    unfold first_or_last_b in result. apply orb_true_iff in result as [ordinary|slice].
    + apply placed_b_length_bound in ordinary. lia.
    + destruct (signature_core_arg (entries P)); [|discriminate].
      apply andb_true_iff in slice as [placed _].
      apply andb_true_iff in placed as [placed _].
      apply placed_b_length_bound in placed. lia.
  - cbn [side_budget_short]. rewrite has_entries_count. intro short. apply Nat.leb_le in short.
    change (any_signature_b fuel P = false).
    destruct (any_signature_b fuel P) eqn:result; [|reflexivity].
    unfold any_signature_b in result. apply andb_true_iff in result as [placed _].
    apply orb_true_iff in placed as [ordinary|slice].
    + apply entries_b_length_bound in ordinary. lia.
    + destruct (signature_core_arg (entries P)); [|discriminate].
      apply andb_true_iff in slice as [placed _].
      apply entries_b_length_bound in placed. lia.
Qed.

Local Lemma repeated_carriers_placed n :
  all_entries FirstOnly [] [] None (repeat carrier n).
Proof.
  induction n as [|n IH]; [constructor|].
  cbn [repeat]. constructor; [exact IH|].
  apply ok_carrier. now destruct n.
Qed.

Local Lemma repeated_carriers_full n : Forall full_entry (repeat carrier n).
Proof. induction n; [constructor|]. cbn [repeat]. now constructor. Qed.

Local Lemma repeated_carriers_context n : derivable [] (j_ctx (sg_ctx (repeat carrier n))).
Proof.
  induction n as [|n IH].
  - eapply derive; [apply r_empty|constructor].
  - change (derivable [] (j_ctx (star :: sg_ctx (repeat carrier n)))).
    eapply derive; [apply r_ext|]. constructor; [|constructor].
    eapply derive; [apply r_star|now constructor].
Qed.

Local Lemma repeated_carriers_entry_premises n :
  entry_premises [] (repeat carrier n) = [].
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (entry_premises [] (repeat carrier n) = []). exact IH.
Qed.

Local Lemma repeated_carriers_signature n :
  signature_over [] [] First (repeat carrier n).
Proof.
  apply signature_formation.
  - apply ordinary_signature, placed_sg.
    + apply repeated_carriers_placed.
    + apply repeated_carriers_full.
    + destruct n; reflexivity.
  - unfold sg_ok. cbn [entries]. rewrite app_nil_r, repeated_carriers_entry_premises.
    constructor; [apply repeated_carriers_context|constructor].
Qed.

Local Lemma repeated_carriers_no_core n :
  signature_core_arg (repeat carrier n) = None.
Proof. unfold signature_core_arg. rewrite rev_repeat. now destruct n as [|[|n]]. Qed.

(* This failure is independent of how the checker decodes slice projections. *)
Theorem fixed_signature_depth_incomplete fuel :
  exists es, signature_over [] [] First es /\ first_or_last_b fuel (Sg First es) = false.
Proof.
  exists (repeat carrier fuel). split; [apply repeated_carriers_signature|].
  unfold first_or_last_b. cbn [entries]. rewrite repeated_carriers_no_core, orb_false_r.
  destruct (placed_b fuel _ [] [] None _) eqn:placed; [|reflexivity].
  apply placed_b_length_bound in placed. cbn [entries] in placed.
  rewrite repeat_length in placed. lia.
Qed.

Local Lemma repeated_carriers_closed n : closed_b (repeat carrier n) = true.
Proof. now destruct n. Qed.

Local Lemma repeated_carriers_full_b n : forallb full_entry_b (repeat carrier n) = true.
Proof. induction n; [reflexivity|exact IHn]. Qed.

Local Lemma repeated_carriers_entries_b n fuel :
  n < fuel -> entries_b fuel FirstOnly [] [] None (repeat carrier n) = true.
Proof.
  revert fuel. induction n as [|n IH]; intros [|fuel] bound; try lia; [reflexivity|].
  change (entries_b fuel FirstOnly [] [] None (repeat carrier n) &&
    entry_b fuel FirstOnly [] [] None (repeat carrier n) carrier = true).
  apply andb_true_iff. split; [apply IH; lia|].
  destruct fuel as [|fuel]; [lia|].
  change (closed_b (repeat carrier n) = true). apply repeated_carriers_closed.
Qed.

Lemma repeated_carriers_signature_b n fuel :
  S n < fuel -> first_or_last_b fuel (Sg First (repeat carrier n)) = true.
Proof.
  intros bound. unfold first_or_last_b. apply orb_true_iff. left.
  destruct fuel as [|fuel]; [lia|].
  change (entries_b fuel FirstOnly [] [] None (repeat carrier n) &&
    forallb full_entry_b (repeat carrier n) && closed_b (repeat carrier n) = true).
  rewrite repeated_carriers_entries_b by lia.
  now rewrite repeated_carriers_full_b, repeated_carriers_closed.
Qed.

Theorem checker_repeated_carrier_signature n fuel :
  let J := j_side (s_signature (Sg First (repeat carrier n))) in
  derivable [] J /\
    (fuel <= S n -> run [] fuel [] J = out_of_fuel) /\
    (S n < fuel -> run [] fuel [] J = fine).
Proof.
  cbv zeta. split.
  - destruct (repeated_carriers_signature n) as [es formed _].
    eapply derive; [now apply r_side|constructor].
  - destruct fuel as [|fuel]; [split; [reflexivity|lia]|].
    assert (bound : side_budget_short (S fuel) (s_signature (Sg First (repeat carrier n))) =
      (S fuel <=? S n)).
    { rewrite signature_budget_short_count. cbn [entries]. now rewrite repeat_length. }
    unfold run. rewrite !run_at_side. unfold side_result_at.
    rewrite bound. split.
    + intro short. apply Nat.leb_le in short. now rewrite short.
    + intro enough. cbn [side_b_at]. rewrite repeated_carriers_signature_b by exact enough.
      apply Nat.leb_gt in enough. now rewrite enough.
Qed.
