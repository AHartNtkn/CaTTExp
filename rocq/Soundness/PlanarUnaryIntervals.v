(* Subtrees of a unit-labelled chain in the kernel's planar-tree
   representation. Edges have even names and each vertex has its own
   odd name for the single generating multimap. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List.
From CaTTExp.Kernel Require Import PastingDeclarations.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Fixpoint planar_unary_interval (first length : nat) : tree :=
  match length with
  | 0 => Edge (2 * first)
  | S n => Vertex (Glob (2 * (first + n) + 1) []) 0 (2 * (first + S n))
      [planar_unary_interval first n]
  end.

Lemma planar_unary_interval_root a n :
  root (planar_unary_interval a n) = 2 * (a + n).
Proof. destruct n; cbn; lia. Qed.

Lemma planar_unary_interval_inputs a n :
  tree_inputs (planar_unary_interval a n) = [2 * a].
Proof. induction n; cbn; [reflexivity|]. now rewrite IHn. Qed.

Lemma planar_unary_interval_is_unary a n : unary_pasting (planar_unary_interval a n).
Proof. induction n; cbn; now constructor. Qed.

Theorem rooted_cut_of_planar_unary_interval a n T :
  rooted_cut T (planar_unary_interval a n) ->
  exists d, d <= n /\ T = planar_unary_interval (a + d) (n - d).
Proof.
  revert T. induction n as [|n IH]; intros T cut.
  - inversion cut; subst. exists 0. split; [lia|]. cbn. repeat f_equal; lia.
  - change (rooted_cut T (Vertex (Glob (2 * (a + n) + 1) []) 0 (2 * (a + S n))
      [planar_unary_interval a n])) in cut.
    inversion cut as [U | P g Y Ss Ts children]; subst.
    + exists (S n). split; [lia|]. replace (S n - S n) with 0 by lia. reflexivity.
    + inversion children as [|trim child left_tail right_tail cut_child cut_tail]; subst.
      inversion cut_tail; subst.
      destruct (IH _ cut_child) as [d [bound shape]].
      exists d. split; [lia|]. rewrite shape.
      replace (S n - d) with (S (n - d)) by lia. cbn.
      f_equal; try reflexivity; try lia. f_equal. lia.
Qed.

Theorem connected_subtree_of_planar_unary_interval a n T :
  connected_subtree T (planar_unary_interval a n) ->
  exists first length, a <= first /\ first + length <= a + n /\    T = planar_unary_interval first length.
Proof.
  revert T. induction n as [|n IH]; intros T cut.
  - inversion cut as [U at_root | P g Y Ts child inside child_cut]; subst.
    destruct (rooted_cut_of_planar_unary_interval a 0 T at_root) as [d [bound shape]].
    exists (a + d), (0 - d). repeat split; try lia; exact shape.
  - change (connected_subtree T (Vertex (Glob (2 * (a + n) + 1) []) 0 (2 * (a + S n))
      [planar_unary_interval a n])) in cut.
    inversion cut as [U at_root | P g Y Ts child inside child_cut]; subst.
    + destruct (rooted_cut_of_planar_unary_interval a (S n) T at_root) as [d [bound shape]].
      exists (a + d), (S n - d). repeat split; try lia; exact shape.
    + destruct inside as [<- | []].
      destruct (IH _ child_cut) as [first [length [lower [upper shape]]]].
      exists first, length. repeat split; try lia; exact shape.
Qed.

Corollary connected_unary_interval_endpoints a n T :
  connected_subtree T (planar_unary_interval a n) ->
  exists first last, a <= first /\ first <= last /\ last <= a + n /\    tree_inputs T = [2 * first] /\ root T = 2 * last.
Proof.
  intros cut. destruct (connected_subtree_of_planar_unary_interval _ _ _ cut)
    as [first [length [lower [upper ->]]]].
  exists first, (first + length). rewrite planar_unary_interval_inputs, planar_unary_interval_root.
  repeat split; try lia.
Qed.

Theorem planar_unary_interval_root_cut a n d :
  d <= n -> rooted_cut (planar_unary_interval (a + d) (n - d)) (planar_unary_interval a n).
Proof.
  induction n as [|n IH]; intros bound.
  - replace d with 0 in * by lia. replace (a + 0) with a by lia.
    exact (cut_edge (planar_unary_interval a 0)).
  - destruct (Nat.eq_dec d (S n)) as [-> | proper].
    + replace (S n - S n) with 0 by lia. exact (cut_edge (planar_unary_interval a (S n))).
    + assert (inside : d <= n) by lia.
      replace (S n - d) with (S (n - d)) by lia.
      cbn. replace (a + d + (n - d)) with (a + n) by lia.
      replace (a + d + S (n - d)) with (a + S n) by lia.
      apply cut_vertex. constructor; [now apply IH | constructor].
Qed.

Theorem planar_unary_interval_connected a n d count :
  d + count <= n ->
  connected_subtree (planar_unary_interval (a + d) count) (planar_unary_interval a n).
Proof.
  induction n as [|n IH]; intros times.
  - replace count with (0 - d) by lia.
    apply connected_at_root. apply planar_unary_interval_root_cut. lia.
  - destruct (Nat.eq_dec (d + count) (S n)) as [at_root | below].
    + replace count with (S n - d) by lia.
      apply connected_at_root. apply planar_unary_interval_root_cut. lia.
    + cbn. eapply connected_in_branch with (T := planar_unary_interval a n).
      * now left.
      * apply IH. lia.
Qed.

Theorem planar_unary_connected_interval_exact n T first last :
  connected_subtree T (planar_unary_interval 0 n) ->
  tree_inputs T = [2 * first] ->
  root T = 2 * last ->
  first <= last /\ last <= n /\ T = planar_unary_interval first (last - first).
Proof.
  intros cut source target.
  destruct (connected_subtree_of_planar_unary_interval _ _ _ cut)
    as [a [count [lower [upper shape]]]].
  subst T. rewrite planar_unary_interval_inputs in source. rewrite planar_unary_interval_root in target.
  injection source as source. assert (a = first) by lia. subst a.
  assert (first + count = last) by lia. subst last.
  replace (first + count - first) with count by lia. repeat split; lia.
Qed.
