(* The supports of 1_x, 1 ; f and f ; 1 in the Gray side condition, in every
   dimension. Both composites have the support of f, so f ≡ 1 ; f and f ; 1 ≡ f
   are coherences of the coherence case. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax GraySupport GraySupportFacts DesArity DesIdentity DesComposition DesUnits StrictReach StrictHomIndex StrictRowAttachment StrictTensorRows StrictSubstitution Pasting OneCellCases.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.

Section Laws.
Context {K : Type}.
Local Notation C n := (composition_context (K:=K) n).

Lemma identity_top n bd (x : Tm K) : top_support (identity n bd x) = match n with 0 => [[]] | _ => [] end.
Proof.
  unfold identity. erewrite coh_value by exact (same_only _ (disk_pasting n) _ _ _ (disk_top_cell n) (disk_top_cell n) (disk_identity_coherence n)).
  now destruct n.
Qed.

Lemma composition_top_chain n : top_chain (homs (C (S n))) = [[2 + (S n + S n)]; [4 + (S n + S n)]].
Proof.
  unfold top_chain. rewrite <- chain_at_top, composition_height, composition_homs, chain_single_hom, composition_row_formula. unfold composition_levels.
  destruct (Nat.ltb_spec (S n) n); [lia|]. destruct (Nat.eqb_spec (S n) n); [lia|]. rewrite Nat.eqb_refl.
  replace (4 + (n + n)) with (2 + (S n + S n)) by lia. now replace (6 + (n + n)) with (4 + (S n + S n)) by lia.
Qed.
Lemma tops_len (s : Sub K) : length (sub_tops s) = sub_len K s.
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_tops sub_len]. rewrite length_app, IH. cbn. lia. Qed.
Lemma composition_image n (bd : Sub K) x y p z q : sub_len K bd = n + n ->
  let tops := sub_tops (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend bd x) y) p) z) q) in
  nth (2 + (n + n)) tops [] = top_support p /\ nth (4 + (n + n)) tops [] = top_support q.
Proof.
  intros l tops. unfold tops. cbn [sub_tops]. pose proof (tops_len bd) as e. rewrite l in e. rewrite <- !app_assoc. cbn [app].
  split; rewrite app_nth2 by lia; rewrite e; [replace (2 + (n + n) - (n + n)) with 2 by lia|replace (4 + (n + n) - (n + n)) with 4 by lia]; reflexivity.
Qed.
(* The value of a composite is both cells, in one order or the other *)
Lemma composition_top n bd x y p z q : sub_len K bd = n + n -> match n with
  | 0 => top_support (composition n bd x y p z q) = product_support (top_support p) (top_support q)
  | _ => top_support (composition n bd x y p z q) = top_support p ++ top_support q \/ top_support (composition n bd x y p z q) = top_support q ++ top_support p end.
Proof.
  intros l. destruct (composition_image n bd x y p z q l) as [a b]. unfold composition. set (s := sub_extend _ q) in *. destruct (composition_ends_cells (K:=K) n) as [ct cu].
  destruct (total_only _ (composition_pasting n) _ _ _ ct cu) as (c & e & h); [destruct n as [|n]; [now split|exact (composition_total n)]|].
  rewrite (coh_value _ _ _ _ s _ e). destruct n as [|n].
  - change (top_chain (homs (C 0))) with [[2; 4]] in h. apply Permutation_sym, Permutation_length_1_inv in h as ->.
    unfold image_support. cbn [flat_map image_tuple]. cbn [Nat.add] in a, b. rewrite a, b, product_right_unit. apply app_nil_r.
  - rewrite composition_top_chain in h. apply Permutation_sym, Permutation_length_2_inv in h as [->| ->];
      unfold image_support; cbn [flat_map image_tuple]; rewrite a, b, !product_right_unit, app_nil_r; auto.
Qed.
Theorem right_unit_top n bd x y p z b' w v : sub_len K bd = n + n -> top_support p = [[v]] -> top_support (composition n bd x y p z (identity n b' w)) = [[v]].
Proof.
  intros l e. pose proof (composition_top n bd x y p z (identity n b' w) l) as h. rewrite identity_top, e in h. destruct n; [exact h|now destruct h].
Qed.
Theorem left_unit_top n bd x y q z b' w v : sub_len K bd = n + n -> top_support q = [[v]] -> top_support (composition n bd x y (identity n b' w) z q) = [[v]].
Proof.
  intros l e. pose proof (composition_top n bd x y (identity n b' w) z q l) as h. rewrite identity_top, e in h. destruct n; [exact h|now destruct h].
Qed.
End Laws.
