From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import GraySupport GraySupportFacts.
Import ListNotations.

(* Unions and products remain factored. Comparing derivatives follows
   prefixes on demand instead of constructing the list of product tuples. *)
Inductive expression :=
| zero
| epsilon
| literal : nat -> expression
| union : expression -> expression -> expression
| product : expression -> expression -> expression.

Fixpoint expr_eqb e f :=
  match e, f with
  | zero, zero | epsilon, epsilon => true
  | literal a, literal b => Nat.eqb a b
  | union a b, union c d | product a b, product c d =>
      expr_eqb a c && expr_eqb b d
  | _, _ => false
  end.

Lemma expr_eqb_sound e f : expr_eqb e f = true -> e = f.
Proof.
  revert f. induction e; destruct f; simpl; try discriminate; try reflexivity.
  - now rewrite Nat.eqb_eq; intros ->.
  - rewrite andb_true_iff. intros [left right]. now rewrite (IHe1 f1 left), (IHe2 f2 right).
  - rewrite andb_true_iff. intros [left right]. now rewrite (IHe1 f1 left), (IHe2 f2 right).
Qed.

Fixpoint denotes (e : expression) (xs : tuple) : Prop :=
  match e with
  | zero => False
  | epsilon => xs = []
  | literal a => xs = [a]
  | union l r => denotes l xs \/ denotes r xs
  | product l r => exists u v, denotes l u /\ denotes r v /\ xs = u ++ v
  end.

Definition combine l r :=
  match l, r with zero, _ => r | _, zero => l | _, _ => union l r end.
Definition concatenate l r :=
  match l, r with
  | zero, _ | _, zero => zero
  | epsilon, _ => r
  | _, epsilon => l
  | _, _ => product l r
  end.

Lemma combine_spec l r xs : denotes (combine l r) xs <-> denotes (union l r) xs.
Proof. destruct l, r; simpl; tauto. Qed.

Local Lemma product_epsilon_l r xs : denotes (product epsilon r) xs <-> denotes r xs.
Proof.
  simpl. split.
  - intros (u & v & -> & right & ->). exact right.
  - intros right. now exists [], xs.
Qed.

Local Lemma product_epsilon_r l xs : denotes (product l epsilon) xs <-> denotes l xs.
Proof.
  simpl. split.
  - intros (u & v & left & -> & ->). now rewrite app_nil_r.
  - intros left. exists xs, []. now rewrite app_nil_r.
Qed.

Lemma concatenate_spec l r xs : denotes (concatenate l r) xs <-> denotes (product l r) xs.
Proof.
  destruct l, r; cbn [concatenate]; try reflexivity;
    first [symmetry; apply product_epsilon_l
          | symmetry; apply product_epsilon_r
          | simpl; firstorder].
Qed.

Fixpoint nullable e :=
  match e with
  | zero | literal _ => false
  | epsilon => true
  | union l r => nullable l || nullable r
  | product l r => nullable l && nullable r
  end.

Lemma nullable_spec e : nullable e = true <-> denotes e [].
Proof.
  induction e; simpl.
  - split; [discriminate|contradiction].
  - split; reflexivity.
  - split; discriminate.
  - rewrite orb_true_iff, IHe1, IHe2. tauto.
  - rewrite andb_true_iff, IHe1, IHe2. split.
    + intros [left right]. now exists [], [].
    + intros (u & v & left & right & equal).
      symmetry in equal. apply app_eq_nil in equal as [-> ->]. now split.
Qed.

Fixpoint next_letters e : list nat :=
  match e with
  | zero | epsilon => []
  | literal a => [a]
  | union l r => next_letters l ++ next_letters r
  | product l r => if nullable l then next_letters l ++ next_letters r else next_letters l
  end.

Lemma next_letters_complete e a xs : denotes e (a :: xs) -> In a (next_letters e).
Proof.
  revert a xs. induction e; simpl; intros a xs accepts; try discriminate; try contradiction.
  - injection accepts as ->. now left.
  - apply in_or_app. destruct accepts; [left; eauto | right; eauto].
  - destruct accepts as (u & v & left & right & equal).
    destruct u as [|b u].
    + simpl in equal. subst v.
      rewrite (proj2 (nullable_spec e1) left). apply in_or_app. right. now apply IHe2 in right.
    + injection equal as head_eq tail_eq; subst a xs.
      specialize (IHe1 b u left).
      destruct (nullable e1); [apply in_or_app; now left|exact IHe1].
Qed.

Fixpoint derivative e a :=
  match e with
  | zero | epsilon => zero
  | literal b => if Nat.eqb a b then epsilon else zero
  | union l r => combine (derivative l a) (derivative r a)
  | product l r =>
      let left := concatenate (derivative l a) r in
      if nullable l then combine left (derivative r a) else left
  end.

Local Lemma derivative_product_left l r a xs :
  (forall tail, denotes (derivative l a) tail <-> denotes l (a :: tail)) ->
  denotes (concatenate (derivative l a) r) xs <->
  exists u v, denotes l (a :: u) /\ denotes r v /\ xs = u ++ v.
Proof.
  intros IH. rewrite concatenate_spec. simpl. split.
  - intros (u & v & left & right & equal). exists u, v. now rewrite IH in left.
  - intros (u & v & left & right & equal). exists u, v. now rewrite IH.
Qed.

Theorem derivative_spec e a xs :
  denotes (derivative e a) xs <-> denotes e (a :: xs).
Proof.
  revert xs. induction e; intros xs; cbn [derivative].
  - reflexivity.
  - simpl. split; [contradiction|discriminate].
  - destruct (Nat.eqb a n) eqn:test; simpl.
    + apply Nat.eqb_eq in test. subst. split; congruence.
    + apply Nat.eqb_neq in test. split; [contradiction|congruence].
  - rewrite combine_spec. simpl. now rewrite IHe1, IHe2.
  - destruct (nullable e1) eqn:empty_left.
    + rewrite combine_spec. cbn [denotes].
      rewrite derivative_product_left by exact IHe1.
      rewrite IHe2. split.
      * intros [(u & v & left & right & equal) | right].
        -- exists (a :: u), v. subst xs. now repeat split.
        -- exists [], (a :: xs). repeat split; [now apply nullable_spec | exact right].
      * intros (u & v & left & right & equal).
        destruct u as [|b u].
        -- right. now simpl in equal; subst v.
        -- left. injection equal as head_eq tail_eq; subst a xs. now exists u, v.
    + rewrite derivative_product_left by exact IHe1.
      cbn [denotes]. split.
      * intros (u & v & left & right & equal).
        exists (a :: u), v. subst xs. now repeat split.
      * intros (u & v & left & right & equal).
        destruct u as [|b u].
        -- apply nullable_spec in left. congruence.
        -- injection equal as head_eq tail_eq; subst a xs. now exists u, v.
Qed.

Fixpoint width e :=
  match e with
  | zero | epsilon => 0
  | literal _ => 1
  | union l r => Nat.max (width l) (width r)
  | product l r => width l + width r
  end.

Lemma width_sound e xs : denotes e xs -> length xs <= width e.
Proof.
  revert xs. induction e; simpl; intros xs accepts; try contradiction.
  - subst. reflexivity.
  - subst. reflexivity.
  - destruct accepts as [left|right]; [specialize (IHe1 xs left)|specialize (IHe2 xs right)]; lia.
  - destruct accepts as (u & v & left & right & equal). subst xs.
    rewrite length_app. specialize (IHe1 u left). specialize (IHe2 v right). lia.
Qed.

Fixpoint equal_up_to n e f : bool :=
  if expr_eqb e f then true else
  Bool.eqb (nullable e) (nullable f) &&
  match n with
  | 0 => true
  | S k => forallb (fun a => equal_up_to k (derivative e a) (derivative f a))
                   (nodup Nat.eq_dec (next_letters e ++ next_letters f))
  end.

Lemma equal_up_to_spec n e f :
  equal_up_to n e f = true <->
  forall xs, length xs <= n -> (denotes e xs <-> denotes f xs).
Proof.
  revert e f. induction n as [|n IH]; intros e f; cbn [equal_up_to].
  - destruct (expr_eqb e f) eqn:identical.
    { apply expr_eqb_sound in identical. subst f. tauto. }
    rewrite andb_true_r, Bool.eqb_true_iff. split.
    + intros equal [|a xs] bound; [|simpl in bound; lia].
      now rewrite <- !nullable_spec, equal.
    + intros same. specialize (same [] ltac:(simpl; lia)).
      rewrite <- !nullable_spec in same. destruct (nullable e), (nullable f); intuition discriminate.
  - destruct (expr_eqb e f) eqn:identical.
    { apply expr_eqb_sound in identical. subst f. tauto. }
    rewrite andb_true_iff, Bool.eqb_true_iff, forallb_forall. split.
    + intros [nullable_eq compare] [|a xs] bound.
      * now rewrite <- !nullable_spec, nullable_eq.
      * split; intros accepts.
        -- assert (occurs : In a (next_letters e ++ next_letters f)).
           { apply in_or_app. left. exact (next_letters_complete e a xs accepts). }
           apply nodup_In with (decA := Nat.eq_dec) in occurs.
           apply derivative_spec in accepts. apply derivative_spec.
           apply (proj1 (IH _ _) (compare a occurs) xs); [simpl in bound; lia|exact accepts].
        -- assert (occurs : In a (next_letters e ++ next_letters f)).
           { apply in_or_app. right. exact (next_letters_complete f a xs accepts). }
           apply nodup_In with (decA := Nat.eq_dec) in occurs.
           apply derivative_spec in accepts. apply derivative_spec.
           apply (proj1 (IH _ _) (compare a occurs) xs); [simpl in bound; lia|exact accepts].
    + intros compare. split.
      * specialize (compare [] ltac:(simpl; lia)).
        rewrite <- !nullable_spec in compare. destruct (nullable e), (nullable f);
          intuition discriminate.
      * intros a _. apply IH. intros xs small.
        rewrite !derivative_spec. apply compare. simpl. lia.
Qed.

Definition symbolic_equal e f := equal_up_to (Nat.max (width e) (width f)) e f.

Theorem symbolic_equal_spec e f :
  symbolic_equal e f = true <-> forall xs, denotes e xs <-> denotes f xs.
Proof.
  unfold symbolic_equal. rewrite equal_up_to_spec. split.
  - intros same xs. split; intros accepts.
    + apply same; [pose proof (width_sound e xs accepts); lia|exact accepts].
    + apply same; [pose proof (width_sound f xs accepts); lia|exact accepts].
  - intros same xs _. apply same.
Qed.
