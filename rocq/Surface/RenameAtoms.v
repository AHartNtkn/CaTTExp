(* Renaming the atoms of a normal form: it commutes with all operations of NormalForm.v,
   and is injective when the renaming is. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp Require Import Surface.NormalForm.
Section Rename.
Context {A B : Type} (f : A -> B).
Fixpoint map_seq (s : @seq A) : @seq B := match s with nil => nil | cons b s => cons (map_block b) (map_seq s) end
with map_block (b : @block A) : @block B := match b with
  | At u x v => At (map_seq u) (f x) (map_seq v) | Whisker j l N r => Whisker j (map_seq l) (map_seq N) (map_seq r) end.
Fixpoint map_value (v : @value A) : @value B := match v with Pt x => Pt (f x) | Word n s => Word n (map_seq s) | Unit v => Unit (map_value v) end.
Lemma map_dim v : vdim (map_value v) = vdim v. Proof. induction v; cbn; congruence. Qed.
Lemma map_app s t : map_seq (app s t) = app (map_seq s) (map_seq t). Proof. induction s; cbn; congruence. Qed.
Lemma map_before u : (forall s, map_seq (before u s) = before (map_seq u) (map_seq s)) /\ (forall b, map_block (before_block u b) = before_block (map_seq u) (map_block b)).
Proof. apply seq_block_ind; cbn; intros; rewrite ?map_app; congruence. Qed.
Lemma map_after u : (forall s, map_seq (after u s) = after (map_seq u) (map_seq s)) /\ (forall b, map_block (after_block u b) = after_block (map_seq u) (map_block b)).
Proof. apply seq_block_ind; cbn; intros; rewrite ?map_app; congruence. Qed.
Lemma map_left j a s : map_seq (left_whisker j a s) = left_whisker j (map_seq a) (map_seq s).
Proof. destruct s as [|[u x v|i l N r] [|b s]]; try reflexivity. cbn. destruct (Nat.eqb j i); cbn; now rewrite ?map_app. Qed.
Lemma map_right j a s : map_seq (right_whisker j a s) = right_whisker j (map_seq a) (map_seq s).
Proof. destruct s as [|[u x v|i l N r] [|b s]]; try reflexivity. cbn. destruct (Nat.eqb j i); cbn; now rewrite ?map_app. Qed.
Lemma map_join p s q t : map_value (join p s q t) = join p (map_seq s) q (map_seq t).
Proof.
  unfold join, join_left, join_right. destruct (Nat.eqb p q); [cbn; now rewrite map_app|]. destruct (Nat.ltb p q); cbn [map_value]; f_equal.
  - destruct (Nat.eqb p 1); [apply map_before|apply map_left].
  - destruct (Nat.eqb q 1); [apply map_after|apply map_right].
Qed.
Lemma map_cmp a b : map_value (cmp a b) = cmp (map_value a) (map_value b).
Proof.
  assert (w : forall a, map_value (cmp_word a b) = cmp_word (map_value a) (map_value b)).
  { clear a. intros a. induction b as [y|q t|b IH]; cbn [cmp_word map_value]; [reflexivity|destruct a; try reflexivity; apply map_join|]. cbn [vdim]. rewrite !map_dim. destruct (Nat.leb (S (vdim b)) (vdim a)); [reflexivity|]. cbn. now rewrite IH. }
  induction a as [x|p s|a IH]; [apply w|apply w|]. cbn [cmp map_value vdim]. rewrite !map_dim. destruct (Nat.leb (S (vdim a)) (vdim b)); [reflexivity|]. cbn. now rewrite IH.
Qed.
Lemma map_leaf (d : A -> nat) (e : B -> nat) x : e (f x) = d x -> map_value (leaf d x) = leaf e (f x).
Proof. intros h. unfold leaf. rewrite h. now destruct (d x). Qed.
Hypothesis injective : forall x y, f x = f y -> x = y.
Lemma map_seq_injective : (forall s t, map_seq s = map_seq t -> s = t) /\ (forall b c, map_block b = map_block c -> b = c).
Proof.
  apply seq_block_ind.
  - intros [|c t]; cbn; congruence.
  - intros b Ib s Is [|c t]; cbn; [discriminate|]. intros [= e e']. f_equal; auto.
  - intros u Iu x v Iv [u' x' v'|j l N r]; cbn; [|discriminate]. intros [= e e' e'']. f_equal; auto.
  - intros j l Il N IN r Ir [u' x' v'|j' l' N' r']; cbn; [discriminate|]. intros [= -> e e' e'']. f_equal; auto.
Qed.
Lemma map_injective v w : map_value v = map_value w -> v = w.
Proof.
  revert w. induction v as [x|n s|v IH]; intros [y|m t|w]; cbn; try discriminate; intros [=]; f_equal; auto. now apply map_seq_injective.
Qed.
End Rename.
