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

Corollary checker_signature_side_is_incomplete :
  exists P, derivable [] (j_side (s_signature P)) /\
    forall fuel, run [] (S fuel) [] (j_side (s_signature P)) = side_fails (j_side (s_signature P)).
Proof.
  destruct (fixed_signature_depth_incomplete depth) as (es & formed & refused).
  exists (Sg First es). split.
  - inversion formed; subst. eapply derive; [now apply r_side|constructor].
  - intro fuel. change
      ((if first_or_last_b depth (Sg First es) then fine
        else side_fails (j_side (s_signature (Sg First es)))) =
        side_fails (j_side (s_signature (Sg First es)))).
    now rewrite refused.
Qed.
