(* The general morphism component uses a shorter prefix, including when
   the last entry is replaced by its first part. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingRuleRank.

Lemma morphism_cut_size_strict e j es :
  mor_size e <= 2 -> j < mor_size e ->
  total mor_size (cut e j es) < total mor_size (e :: es).
Proof.
  destruct e; cbn [mor_size]; intros size index;
    destruct j as [|[|j]]; cbn [cut first_part total mor_size] in *; lia.
Qed.

Lemma morphism_cut_geometry e j es :
  sum_sizes entry_geometry (cut e j es) <= sum_sizes entry_geometry (e :: es).
Proof.
  destruct j as [|[|j]]; cbn [cut sum_sizes fold_right]; try lia.
  destruct e; cbn [first_part entry_geometry]; reflexivity.
Qed.

Lemma suffix_total_le f count es : total f (skipn count es) <= total f es.
Proof.
  revert es. induction count as [|count IH]; intros [|e es]; cbn [skipn total]; try lia.
  pose proof (IH es). lia.
Qed.

Lemma suffix_size_sum_le {X : Type} (weight : X -> nat) count xs :
  sum_sizes weight (skipn count xs) <= sum_sizes weight xs.
Proof.
  revert xs. induction count as [|count IH]; intros [|x xs]; try reflexivity.
  change (sum_sizes weight (skipn count xs) <= weight x + sum_sizes weight xs).
  pose proof (IH xs). lia.
Qed.

Lemma signature_prefix_rank_skipn cost es count :
  signature_prefix_rank (entry_rank cost) (skipn count es) <=
    signature_prefix_rank (entry_rank cost) es.
Proof.
  revert es. induction count as [|count IH]; intros [|e es]; cbn [skipn signature_prefix_rank]; try lia.
  pose proof (IH es). lia.
Qed.

Local Lemma first_star_faces_rank cost bs :
  length (first_star_faces bs) +
    sum_sizes (fun b : tm * tm => term_rank cost (fst b) + term_rank cost (snd b)) (first_star_faces bs) <=
    sum_sizes (fun b : tm * tm => term_rank cost (fst b) + term_rank cost (snd b)) bs.
Proof.
  revert bs. fix IH 1. intros [|[a a'] [|[b b'] bs]].
  - reflexivity.
  - cbn [first_star_faces length sum_sizes fold_right]. lia.
  - specialize (IH bs).
    set (face_weight := fun b : tm * tm => term_rank cost (fst b) + term_rank cost (snd b)) in *.
    change (S (length (first_star_faces bs)) +
      (term_rank cost a + term_rank cost b + sum_sizes face_weight (first_star_faces bs)) <=
      term_rank cost a + term_rank cost a' + (term_rank cost b + term_rank cost b' + sum_sizes face_weight bs)).
    pose proof (TypingRuleRank.term_rank_positive cost a'). lia.
Qed.

Local Lemma first_part_prefix_rank cost e es :
  signature_prefix_rank (entry_rank cost) (first_part e :: es) <=
    signature_prefix_rank (entry_rank cost) (e :: es).
Proof.
  destruct e as [|B|v side|A records|w|w record|w c inv record|k F G record bs|w record|w record|F G record bs];
    try reflexivity;
    cbn [first_part signature_prefix_rank entry_rank entry_prefix_multiplier entry_prefix_charge_basis reads_prefix].
  - assert (positive : 4 <= full_value_entry_limit).
    { unfold full_value_entry_limit. rewrite Nat.mul_add_distr_l, Nat.mul_1_r. lia. }
    assert (available : 4*(1+value_rank cost w) <= full_value_entry_limit*(1+value_rank cost w))
      by now apply Nat.mul_le_mono_r.
    lia.
  - set (prior := signature_prefix_rank (entry_rank cost) es).
    set (template := transported_prefix_template_limit es).
    set (own := 1 + sum_sizes (term_rank cost) (w :: c :: inv)).
    assert (term_small : 1 + term_rank cost w <= own) by (unfold own; cbn [sum_sizes fold_right]; lia).
    assert (coefficient_small : S template <= full_transport_declaration_limit es).
    { unfold full_transport_declaration_limit. fold template. lia. }
    assert (generated : S template * S prior <= full_transport_declaration_limit es * S (prior+own)).
    { apply Nat.mul_le_mono; [exact coefficient_small|lia]. }
    lia.
  - pose proof (first_star_faces_rank cost bs) as boundaries.
    set (reserve := star_comparison_limit (length bs)).
    assert (positive : 2 <= reserve) by (unfold reserve, star_comparison_limit; lia).
    set (counted := sum_sizes (fun b : tm * tm => term_rank cost (fst b) + term_rank cost (snd b)) bs) in *.
    set (displayed := value_rank cost F + value_rank cost G) in *.
    assert (available : 2 * (1 + 3*(displayed+counted)) <= reserve * (1 + 3*(displayed+counted)))
      by now apply Nat.mul_le_mono_r.
    unfold displayed in available. lia.
Qed.

Lemma morphism_cut_signature_rank cost dir e j es :
  signature_rank cost (Sg dir (cut e j es)) <= signature_rank cost (Sg dir (e :: es)).
Proof.
  destruct j as [|[|j]]; cbn [cut signature_rank].
  - cbn [signature_prefix_rank]. lia.
  - pose proof (first_part_prefix_rank cost e es). lia.
  - reflexivity.
Qed.

Lemma signature_suffix_rank cost dir es count :
  signature_rank cost (Sg dir (skipn count es)) <= signature_rank cost (Sg dir es).
Proof. cbn [signature_rank]. pose proof (signature_prefix_rank_skipn cost es count). lia. Qed.

Lemma entry_size_below_rank cost e : entry_size e <= entry_rank cost e.
Proof.
  destruct e as [|B|v side|A records|w|w record|w c inv record|k F G record bs|w record|w record|F G record bs];
    cbn [entry_size entry_rank]; try lia.
  - unfold el_entry_limit. rewrite Nat.mul_add_distr_l, Nat.mul_1_r. lia.
  - unfold full_value_entry_limit. rewrite Nat.mul_add_distr_l, Nat.mul_1_r. lia.
  - cbn [sum_sizes fold_right]. pose proof (TypingRuleRank.term_rank_positive cost w). lia.
  - assert (bounded : entry_size (star_cell k F G record bs) <= 4) by (destruct k, bs; cbn [entry_size]; lia).
    assert (reserve : 4 <= star_comparison_limit (length bs)) by (unfold star_comparison_limit; lia).
    eapply Nat.le_trans; [exact bounded|]. rewrite Nat.mul_add_distr_l, Nat.mul_1_r. lia.
Qed.

Lemma signature_size_below_rank cost P : sg_size P <= signature_rank cost P.
Proof.
  destruct P as [d es].
  change (total entry_size es <= 1 + signature_prefix_rank (entry_rank cost) es).
  assert (below : total entry_size es <= signature_prefix_rank (entry_rank cost) es).
  { induction es as [|e es IH]; [reflexivity|]. cbn [total signature_prefix_rank].
    pose proof (entry_size_below_rank cost e). lia. }
  lia.
Qed.

Lemma signature_generator_arguments_rank cost P :
  arguments_rank cost (gens P) = sg_size P * (1 + signature_rank cost P).
Proof.
  unfold gens, arguments_rank.
  assert (sum : forall indices, sum_sizes (term_rank cost) (map (gen P) indices) = length indices * (1 + signature_rank cost P)).
  { induction indices as [|i indices IH]; [reflexivity|].
    change ((1 + signature_rank cost P) + sum_sizes (term_rank cost) (map (gen P) indices) =
      S (length indices) * (1 + signature_rank cost P)). now rewrite IH. }
  rewrite sum, length_rev, length_seq. reflexivity.
Qed.
