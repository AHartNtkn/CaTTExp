(* Assembling the template only reverses the declaration order, lowers its
   indices, and fills in source records. None of these actions costs rank. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions.

Lemma sum_sizes_map {X Y : Type} (size : Y -> nat) (f : X -> Y) xs :
  sum_sizes size (map f xs) = sum_sizes (fun x => size (f x)) xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (size (f x) + sum_sizes size (map f xs) =
    size (f x) + sum_sizes (fun x => size (f x)) xs).
  now rewrite IH.
Qed.

Local Lemma ranked_template_context cost rec es width initial :
  (forall prior e, entry_rank cost (rec prior e) <= entry_rank cost e) ->
  sum_sizes (entry_rank cost)
    (fold_left (fun prior e => rec prior (lower_entry (width + total entry_size prior) e) :: prior) es initial) <=
  sum_sizes (entry_rank cost) es + sum_sizes (entry_rank cost) initial.
Proof.
  revert initial; induction es as [|e es IH]; intros initial records.
  - reflexivity.
  - cbn [fold_left]. eapply Nat.le_trans; [apply IH; exact records|].
    change (sum_sizes (entry_rank cost) es +
      (entry_rank cost (rec initial (lower_entry (width + total entry_size initial) e)) +
        sum_sizes (entry_rank cost) initial) <=
      (entry_rank cost e + sum_sizes (entry_rank cost) es) + sum_sizes (entry_rank cost) initial).
    specialize (records initial (lower_entry (width + total entry_size initial) e)).
    pose proof (lowered_entry_rank cost (width + total entry_size initial) e). lia.
Qed.

Lemma prefix_rank_for_plain_entries weight es :
  Forall (fun e => reads_prefix e = false) es ->
  signature_prefix_rank weight es = sum_sizes weight es.
Proof.
  induction 1 as [|e es ordinary _ IH]; [reflexivity|].
  cbn [signature_prefix_rank]. unfold entry_prefix_multiplier. rewrite ordinary, IH.
  change (weight e + 0 + sum_sizes weight es = weight e + sum_sizes weight es). lia.
Qed.

Local Lemma recorded_template_plain es width initial :
  Forall (fun e => reads_prefix e = false) es ->
  Forall (fun e => reads_prefix e = false) initial ->
  Forall (fun e => reads_prefix e = false)
    (fold_left (fun prior e => record prior (lower_entry (width + total entry_size prior) e) :: prior) es initial).
Proof.
  intro each. revert initial. induction each as [|e es plain _ IH]; intros initial prev; [exact prev|].
  cbn [fold_left]. apply IH. constructor; [|exact prev]. now destruct e.
Qed.

Local Lemma reverse_list_rank {X} (size : X -> nat) xs : sum_sizes size (rev xs) = sum_sizes size xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn [rev]. rewrite sum_sizes_app, IH.
  change (sum_sizes size xs + (size x + 0) = size x + sum_sizes size xs). lia.
Qed.

Lemma signature_template_rank cost d es width args :
  Forall (fun e => reads_prefix e = false) es ->
  signature_rank cost (sig d width es args) <=
  (1 + sum_sizes (entry_rank cost) es) * (1 + arguments_rank cost args).
Proof.
  intro plain. unfold sig, sig_with. eapply Nat.le_trans.
  - apply substituted_signature_rank with (k := 1 + arguments_rank cost args); [lia|].
    intro i. eapply Nat.le_trans; [apply argument_at_rank|].
    unfold arguments_rank. now rewrite reverse_list_rank.
  - apply Nat.mul_le_mono_r. cbn [signature_rank].
    rewrite prefix_rank_for_plain_entries by (apply recorded_template_plain; [exact plain|constructor]).
    pose proof (ranked_template_context cost record es width []) as template.
    assert (ranks_same : forall prior e, entry_rank cost (record prior e) <= entry_rank cost e).
    { intros prior e. destruct e; reflexivity. }
    specialize (template ranks_same).
    change (sum_sizes (entry_rank cost)
      (fold_left (fun prior e => record prior (lower_entry (width + total entry_size prior) e) :: prior) es []) <=
      sum_sizes (entry_rank cost) es + 0) in template. lia.
Qed.

Lemma signature_template_generator_rank cost d es width args i :
  Forall (fun e => reads_prefix e = false) es ->
  term_rank cost (gen (sig d width es args) i) <=
  (2 + sum_sizes (entry_rank cost) es) * (1 + arguments_rank cost args).
Proof.
  intro plain. cbn [term_rank]. eapply Nat.le_trans.
  - apply Nat.add_le_mono_l, signature_template_rank, plain.
  - rewrite Nat.mul_add_distr_r. lia.
Qed.
