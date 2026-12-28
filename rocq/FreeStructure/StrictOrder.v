From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting Weakening DerivedWithBase StrictInterpret GraySupport StrictCell StrictComplex.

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

Section TensorOrder.
Context {K : Type} (G : Ctx K) (r : nat -> nat).

Definition variable_lt a b := r a < r b \/ (r a = r b /\ a < b).
Definition oriented_lt (positive : bool) a b := if positive then variable_lt a b else variable_lt b a.

Lemma oriented_lt_trans positive a b c :
  oriented_lt positive a b -> oriented_lt positive b c -> oriented_lt positive a c.
Proof. destruct positive; unfold oriented_lt, variable_lt; lia. Qed.

Lemma oriented_lt_irrefl positive a : ~ oriented_lt positive a a.
Proof. destruct positive; unfold oriented_lt, variable_lt; lia. Qed.

Fixpoint tensor_lt positive (xs ys : tuple) : Prop :=
  match xs, ys with
  | nil, nil => False
  | nil, _ :: _ => positive = true
  | _ :: _, nil => positive = false
  | x :: xs', y :: ys' =>
      oriented_lt positive x y \/
      (x = y /\ tensor_lt (flip (hom_degree G x) positive) xs' ys')
  end.

Lemma tensor_lt_irrefl positive xs : ~ tensor_lt positive xs xs.
Proof.
  revert positive. induction xs as [|x xs IH]; simpl; [tauto|].
  intros positive [head|[_ tail]].
  - exact (oriented_lt_irrefl positive x head).
  - exact (IH _ tail).
Qed.

Lemma tensor_lt_trans positive xs ys zs :
  tensor_lt positive xs ys -> tensor_lt positive ys zs -> tensor_lt positive xs zs.
Proof.
  revert positive ys zs.
  induction xs as [|x xs IH]; intros positive [|y ys] [|z zs]; simpl; try tauto; try congruence.
  intros [left|[-> left]] [right|[-> right]].
  - left. exact (oriented_lt_trans positive x y z left right).
  - now left.
  - now left.
  - right. split; [reflexivity|]. exact (IH _ _ _ left right).
Qed.

Lemma tensor_reverse positive xs ys :
  tensor_lt positive xs ys <-> tensor_lt (negb positive) ys xs.
Proof.
  revert positive ys.
  induction xs as [|x xs IH]; intros positive [|y ys]; simpl; try solve [destruct positive; simpl; intuition discriminate].
  assert (heads : oriented_lt positive x y <-> oriented_lt (negb positive) y x)
    by (now destruct positive).
  rewrite heads. split; intros [head|[same tail]]; [now left|right|now left|right].
  - subst y. rewrite flip_not. split; [reflexivity|now apply IH].
  - subst y. rewrite flip_not in tail. split; [reflexivity|now apply IH in tail].
Qed.

Lemma coordinate_face_order :
  orients G r ->
  forall positive i xs w, In w (coordinate_face G positive i xs) ->
  tensor_lt (negb positive) w (i :: xs).
Proof.
  intros oriented positive i xs w present. unfold coordinate_face in present.
  destruct (lookup G i) as [[|A t u]|] eqn:found; try contradiction.
  destruct A as [|B a b], t, u; try contradiction.
  destruct present as [<-|impossible]; [|contradiction].
  pose proof (oriented i (arr B a b) n n0 found) as [src dst].
  destruct positive; cbn [negb tensor_lt oriented_lt]; left; unfold variable_lt; lia.
Qed.

Theorem tensor_face_order :
  orients G r ->
  forall positive w a, In a (tensor_boundary G positive w) ->
  tensor_lt (negb positive) a w.
Proof.
  intros oriented positive w. revert positive.
  induction w as [|i w IH]; intros positive a present; [contradiction|].
  cbn [tensor_boundary] in present. apply in_app_iff in present as [head|tail].
  - exact (coordinate_face_order oriented positive i w a head).
  - apply in_map_iff in tail as (a' & <- & tail).
    simpl. right. split; [reflexivity|].
    rewrite flip_not. now apply IH.
Qed.

Lemma oriented_lt_dec positive x y : {oriented_lt positive x y} + {~ oriented_lt positive x y}.
Proof.
  destruct positive; unfold oriented_lt, variable_lt;
    destruct (lt_dec (r x) (r y)), (lt_dec (r y) (r x)),
      (lt_dec x y), (lt_dec y x);
    first [left; lia|right; lia].
Defined.

Fixpoint tensor_lt_dec positive xs ys : {tensor_lt positive xs ys} + {~ tensor_lt positive xs ys}.
Proof.
  destruct xs as [|x xs], ys as [|y ys]; cbn [tensor_lt].
  - now right.
  - destruct positive; auto; right; discriminate.
  - destruct positive; auto; right; discriminate.
  - destruct (oriented_lt_dec positive x y) as [earlier|not_earlier]; [now left; left|].
    destruct (Nat.eq_dec x y) as [->|different]; [|right; tauto].
    destruct (tensor_lt_dec (flip (hom_degree G y) positive) xs ys); [left|right]; tauto.
Defined.

End TensorOrder.
