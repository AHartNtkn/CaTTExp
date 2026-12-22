From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Weakening DerivedWithBase StrictInterpret.

Section PastingOrder.
Context {K : Type}.

Definition orients (G : Ctx K) (r : nat -> nat) :=
  forall i A l u, lookup G i = Some (arr A (var l) (var u)) ->
    r l < r i /\ r i < r u.

Definition raise_after cut n := if Nat.leb n cut then n else n + 2.

Lemma raise_after_order cut n m : n < m -> raise_after cut n < raise_after cut m.
Proof.
  unfold raise_after.
  destruct (Nat.leb n cut) eqn:lo, (Nat.leb m cut) eqn:hi;
    apply Nat.leb_le in lo || apply Nat.leb_gt in lo;
    apply Nat.leb_le in hi || apply Nat.leb_gt in hi;
    lia.
Qed.

Definition extend_rank (G : Ctx K) (r : nat -> nat) i k :=
  if Nat.eqb k (len G) then r i + 2
  else if Nat.eqb k (S (len G)) then r i + 1
  else raise_after (r i) (r k).

Lemma extend_rank_old G r i k : k < len G ->
  extend_rank G r i k = raise_after (r i) (r k).
Proof.
  intros bound. unfold extend_rank.
  destruct (Nat.eqb k (len G)) eqn:first, (Nat.eqb k (S (len G))) eqn:second; try reflexivity;
    try (apply Nat.eqb_eq in first; lia); apply Nat.eqb_eq in second; lia.
Qed.

Lemma extend_rank_target G r i : extend_rank G r i (len G) = r i + 2.
Proof. unfold extend_rank. now rewrite Nat.eqb_refl. Qed.

Lemma extend_rank_cell G r i : extend_rank G r i (S (len G)) = r i + 1.
Proof. unfold extend_rank. assert (next : Nat.eqb (S (len G)) (len G) = false) by (apply Nat.eqb_neq; lia).
  now rewrite next, Nat.eqb_refl. Qed.

Lemma extend_orients G r i A :
  pasting_invariant G -> lookup G i = Some A -> orients G r ->
  orients (extend (extend G A) (arr A (var i) (var (len G)))) (extend_rank G r i).
Proof.
  intros inv found oriented k B l u lookup_k.
  cbn [lookup len] in lookup_k.
  destruct (Nat.eqb k (S (len G))) eqn:is_cell.
  - injection lookup_k as <- <- <-. apply Nat.eqb_eq in is_cell as ->.
    rewrite extend_rank_cell, extend_rank_target,
      (extend_rank_old G r i i (lookup_bound G i A found)).
    unfold raise_after. rewrite Nat.leb_refl. lia.
  - destruct (Nat.eqb k (len G)) eqn:is_target.
    + apply Nat.eqb_eq in is_target as ->. injection lookup_k as type_i.
      subst A. pose proof (oriented i B l u found) as [lower higher].
      destruct (inv i _ found) as (x & y & eq_l & eq_u & found_l & found_u).
      injection eq_l as <-. injection eq_u as <-.
      rewrite extend_rank_target, !extend_rank_old by eauto using lookup_bound.
      unfold raise_after.
      assert (low : Nat.leb (r l) (r i) = true) by (apply Nat.leb_le; lia).
      assert (high : Nat.leb (r u) (r i) = false) by (apply Nat.leb_gt; lia).
      rewrite low, high. lia.
    + destruct (inv k _ lookup_k) as (x & y & eq_l & eq_u & found_l & found_u).
      injection eq_l as <-. injection eq_u as <-.
      rewrite !extend_rank_old by eauto using lookup_bound.
      destruct (oriented k B l u lookup_k) as [lower higher].
      split; now apply raise_after_order.
Qed.

Theorem pasting_order G : pasting G -> exists r, orients G r.
Proof.
  intros [D i d]. induction d as [|D i A d [r order]|D i A x y d IH].
  - exists (fun i => i). unfold orients. intros i A l u found.
    destruct i; discriminate.
  - exists (extend_rank D r i).
    destruct (pasting_dangling_invariant D i A d) as [inv found].
    exact (extend_orients D r i A inv found order).
  - exact IH.
Qed.

End PastingOrder.
