From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp Require Import Surface.NormalForm.

(* The converse of [nf_equal] of NormalForm.v: two typed words with the same normal
   form are equal. So the normal form decides equality by (A), (U) and (D₀) of typed
   words over atoms, in every dimension ([equal_iff_nf]).

   First, every word can be rewritten to its normal form, by an induction on the
   computation of the normal form. Then each rewriting step from a typed word is an
   equality of typed words. The second part is an induction on dimension, because a
   composite is typed when two faces of lower dimension have one normal form, and
   the unit laws need these faces to be equal.

   A signature gives each atom two faces, which are words. The hypotheses are that
   they have the right dimension, are typed, and satisfy the globular equations up
   to normal form.

   Clause (ii) of the note is in TrivialCoherences.v. The words are not yet connected to
   the raw terms of Words.v. *)
Section Rewriting.
Context {Atom : Type} (adim : Atom -> nat).
Local Abbreviation expr := (@expr Atom).
Local Abbreviation edim := (edim adim).
Local Abbreviation three := (three adim).
Local Abbreviation nf := (nf adim).
Local Abbreviation seq := (@seq Atom).

(* Rewriting by the laws. The laws for units are used only to remove a unit, and
   without the condition that the unit is on a face of the other factor. For
   typed words that condition holds: this is the second half of the file. *)
Inductive rewrites : expr -> expr -> Prop :=
| r_refl a : rewrites a a
| r_trans a b c : rewrites a b -> rewrites b c -> rewrites a c
| r_one a b : rewrites a b -> rewrites (One a) (One b)
| r_comp a b a' b' : rewrites a a' -> rewrites b b' -> rewrites (Comp a b) (Comp a' b')
| r_assoc a b c : three a b c -> rewrites (Comp (Comp a b) c) (Comp a (Comp b c))
| r_assoc_back a b c : three a b c -> rewrites (Comp a (Comp b c)) (Comp (Comp a b) c)
| r_unit_left e c : S (edim e) <= edim c -> rewrites (Comp (One e) c) c
| r_unit_right e c : S (edim e) <= edim c -> rewrites (Comp c (One e)) c
| r_whisker_right c d : edim d <= edim c -> rewrites (Comp (One c) d) (One (Comp c d))
| r_whisker_left c d : edim c <= edim d -> rewrites (Comp c (One d)) (One (Comp c d))
| r_distribute_left f a b : edim f = 1 -> 2 <= edim a -> 2 <= edim b ->
    rewrites (Comp f (Comp a b)) (Comp (Comp f a) (Comp f b))
| r_distribute_right f a b : edim f = 1 -> 2 <= edim a -> 2 <= edim b ->
    rewrites (Comp (Comp a b) f) (Comp (Comp a f) (Comp b f)).

(* ** Sequences as expressions. An empty sequence is no expression. *)
Definition join a b : option expr :=
  match a, b with None, b => b | a, None => a | Some a, Some b => Some (Comp a b) end.
Inductive to : option expr -> option expr -> Prop :=
| to_none : to None None | to_some a b : rewrites a b -> to (Some a) (Some b).
Lemma to_refl a : to a a. Proof. destruct a; constructor. constructor. Qed.
Lemma to_trans a b c : to a b -> to b c -> to a c.
Proof. intros []; [auto|]. intros two. inversion two; subst. constructor. eauto using rewrites. Qed.
Lemma to_join a b a' b' : to a a' -> to b b' -> to (join a b) (join a' b').
Proof. intros [] []; cbn; constructor; eauto using rewrites. Qed.
Lemma join_none a : join a None = a. Proof. now destruct a. Qed.

Definition of_dim n (a : option expr) := forall e, a = Some e -> edim e = n.
Lemma of_dim_join p q a b : of_dim p a -> of_dim q b -> p <= q -> b <> None -> of_dim q (join a b).
Proof.
  intros pa pb le some e. destruct a as [a|], b as [b|]; try easy; cbn; [|apply pb].
  intros [= <-]. cbn. rewrite (pa a eq_refl), (pb b eq_refl). lia.
Qed.
Lemma of_dim_join_right p q a b : of_dim p a -> of_dim q b -> p <= q -> b <> None -> of_dim q (join b a).
Proof.
  intros pa pb le some e. destruct a as [a|], b as [b|]; try easy; cbn; [|apply pb].
  intros [= <-]. cbn. rewrite (pa a eq_refl), (pb b eq_refl). lia.
Qed.
Lemma join_some a b : b <> None -> join a b <> None. Proof. now destruct a, b. Qed.
Lemma join_some_left a b : a <> None -> join a b <> None. Proof. now destruct a, b. Qed.

Lemma join_assoc m p q r a b c : along m p q r -> of_dim p a -> of_dim q b -> of_dim r c ->
  to (join (join a b) c) (join a (join b c)) /\ to (join a (join b c)) (join (join a b) c).
Proof.
  intros dims da db dc. destruct a as [a|], b as [b|], c as [c|]; cbn; split; try apply to_refl;
    constructor; constructor; exists m; now rewrite (da a eq_refl), (db b eq_refl), (dc c eq_refl).
Qed.
Lemma join_distribute_left q r f a b : of_dim 1 f -> of_dim q a -> of_dim r b -> 2 <= q -> 2 <= r ->
  a <> None -> b <> None -> to (join f (join a b)) (join (join f a) (join f b)).
Proof.
  intros df da db lq lr. destruct f as [f|], a as [a|], b as [b|]; try easy; intros _ _; cbn; [|apply to_refl].
  constructor. constructor; [now apply df|rewrite (da a eq_refl); lia|rewrite (db b eq_refl); lia].
Qed.
Lemma join_distribute_right q r f a b : of_dim 1 f -> of_dim q a -> of_dim r b -> 2 <= q -> 2 <= r ->
  a <> None -> b <> None -> to (join (join a b) f) (join (join a f) (join b f)).
Proof.
  intros df da db lq lr. destruct f as [f|], a as [a|], b as [b|]; try easy; intros _ _; cbn; [|apply to_refl].
  constructor. constructor; [now apply df|rewrite (da a eq_refl); lia|rewrite (db b eq_refl); lia].
Qed.

Fixpoint read (s : seq) : option expr :=
  match s with nil => None | cons b s => join (read_block b) (read s) end
with read_block b := match b with
  | At u x v => join (join (read u) (Some (Leaf x))) (read v)
  | Whisker _ l N r => join (join (read l) (read N)) (read r) end.

(* A sequence of blocks of dimension n *)
Fixpoint sized n (s : seq) : Prop :=
  match s with nil => True | cons b s => sized_block n b /\ sized n s end
with sized_block n b : Prop := match b with
  | At u x v => adim x = n /\ 1 <= n /\ sized 1 u /\ sized 1 v /\ (n = 1 -> u = nil /\ v = nil)
  | Whisker j l N r => 2 <= j < n /\ sized j l /\ sized n N /\ N <> nil /\ sized j r end.

Lemma read_dim : (forall s n, sized n s -> of_dim n (read s) /\ (s <> nil -> read s <> None)) /\
  (forall b n, sized_block n b -> of_dim n (read_block b) /\ read_block b <> None).
Proof.
  apply seq_block_ind; cbn [read read_block sized sized_block].
  - now split.
  - intros b Ib s Is n [sb ss]. destruct (Ib n sb) as [db nb]. destruct (Is n ss) as [ds _].
    split; [|intros _; now apply join_some_left]. now apply (of_dim_join_right n n).
  - intros u Iu x v Iv n (dx & pos & su & sv & _). destruct (Iu 1 su) as [du _]. destruct (Iv 1 sv) as [dv _].
    assert (leaf : of_dim n (Some (Leaf x))) by (intros e [= <-]; exact dx).
    split; [|now apply join_some_left, join_some].
    apply (of_dim_join_right 1 n); [exact dv|now apply (of_dim_join 1 n)|exact pos|now apply join_some].
  - intros j l Il N IN r Ir n (lt & sl & sN & some & sr). destruct (Il j sl) as [dl _].
    destruct (IN n sN) as [dN nN]. destruct (Ir j sr) as [dr _]. specialize (nN some).
    split; [|now apply join_some_left, join_some].
    apply (of_dim_join_right j n); [exact dr|apply (of_dim_join j n); try assumption; lia|lia|now apply join_some].
Qed.
Definition read_of n s sized := proj1 (proj1 read_dim s n sized).
Definition read_some n s sized := proj2 (proj1 read_dim s n sized).
Definition block_of n b sized := proj1 (proj2 read_dim b n sized).
Definition block_some n b sized := proj2 (proj2 read_dim b n sized).

Lemma sized_app n s t : sized n s -> sized n t -> sized n (app s t).
Proof. induction s as [|b s IH]; cbn; [auto|]. intros [? ?] ?. auto. Qed.
Lemma read_app n s t : 1 <= n -> sized n s -> sized n t -> to (join (read s) (read t)) (read (app s t)).
Proof.
  intros pos. induction s as [|b s IH]; intros ss st; cbn [read app sized] in *; [apply to_refl|]. destruct ss as [sb ss].
  eapply to_trans; [apply (join_assoc n n n n); [unfold along; lia|now apply block_of|now apply read_of|now apply read_of]|].
  apply to_join; [apply to_refl|now apply IH].
Qed.

(* ** 1-cells go to the atoms *)
Lemma before_nil (u s : seq) : before u s = nil <-> s = nil. Proof. now destruct s. Qed.
Lemma after_nil (u s : seq) : after u s = nil <-> s = nil. Proof. now destruct s. Qed.
Lemma sized_before u : sized 1 u -> (forall s n, 2 <= n -> sized n s -> sized n (before u s)) /\
  (forall b n, 2 <= n -> sized_block n b -> sized_block n (before_block u b)).
Proof.
  intros su. apply seq_block_ind; cbn [sized sized_block before before_block]; try tauto.
  - intros b Ib s Is n le [? ?]. auto.
  - intros u' _ x v _ n le (? & ? & ? & ? & _). repeat split; try lia; auto using sized_app; intros; exfalso; lia.
  - intros j l Il N IN r Ir n le (? & ? & ? & some & ?). repeat split; auto; try lia; try (apply Il; auto; lia); try (apply Ir; auto; lia).
    intros e. now apply before_nil in e.
Qed.
Lemma sized_after u : sized 1 u -> (forall s n, 2 <= n -> sized n s -> sized n (after u s)) /\
  (forall b n, 2 <= n -> sized_block n b -> sized_block n (after_block u b)).
Proof.
  intros su. apply seq_block_ind; cbn [sized sized_block after after_block]; try tauto.
  - intros b Ib s Is n le [? ?]. auto.
  - intros u' _ x v _ n le (? & ? & ? & ? & _). repeat split; try lia; auto using sized_app; intros; exfalso; lia.
  - intros j l Il N IN r Ir n le (? & ? & ? & some & ?). repeat split; auto; try lia; try (apply Il; auto; lia); try (apply Ir; auto; lia).
    intros e. now apply after_nil in e.
Qed.

(* u ∗ (a ∗ b), when a or b may be missing. [a'] stands for u ∗ a when a is there. *)
Lemma distribute_left_at q r u a b a' b' : of_dim 1 u -> of_dim q a -> of_dim r b -> 2 <= q -> 2 <= r ->
  (a = None /\ a' = None \/ a <> None /\ to (join u a) a') ->
  (b = None /\ b' = None \/ b <> None /\ to (join u b) b') -> a <> None \/ b <> None ->
  to (join u (join a b)) (join a' b').
Proof.
  intros du da db lq lr [[-> ->]|[na ha]] [[-> ->]|[nb hb]] some; rewrite ?join_none; try assumption; [tauto|].
  eapply to_trans; [now apply (join_distribute_left q r)|now apply to_join].
Qed.
Lemma distribute_right_at q r u a b a' b' : of_dim 1 u -> of_dim q a -> of_dim r b -> 2 <= q -> 2 <= r ->
  (a = None /\ a' = None \/ a <> None /\ to (join a u) a') ->
  (b = None /\ b' = None \/ b <> None /\ to (join b u) b') -> a <> None \/ b <> None ->
  to (join (join a b) u) (join a' b').
Proof.
  intros du da db lq lr [[-> ->]|[na ha]] [[-> ->]|[nb hb]] some; rewrite ?join_none; try assumption; [tauto|].
  eapply to_trans; [now apply (join_distribute_right q r)|now apply to_join].
Qed.

Lemma read_before u : sized 1 u ->
  (forall s n, 2 <= n -> sized n s -> s = nil \/ to (join (read u) (read s)) (read (before u s))) /\
  (forall b n, 2 <= n -> sized_block n b -> to (join (read u) (read_block b)) (read_block (before_block u b))).
Proof.
  intros su. pose proof (read_of 1 u su) as du.
  assert (part : forall n s, sized n s -> s = nil \/ to (join (read u) (read s)) (read (before u s)) ->
    read s = None /\ read (before u s) = None \/ read s <> None /\ to (join (read u) (read s)) (read (before u s))).
  { intros n s ss [->|h]; [now left|]. destruct s as [|b s]; [now left|right]. split; [|exact h].
    now apply (read_some n). }
  apply seq_block_ind.
  - now left.
  - intros b Ib s Is n le [sb ss]. right. cbn [read before].
    apply (distribute_left_at n n); try assumption; [now apply block_of|now apply read_of| | |].
    + right. split; [now apply (block_some n)|now apply (Ib n)].
    + apply (part n s ss), (Is n le ss).
    + left. now apply (block_some n).
  - intros u' _ x v _ n le (dx & _ & su' & sv & _). cbn [read_block before_block].
    assert (leaf : of_dim n (Some (Leaf x))) by (intros e [= <-]; exact dx).
    eapply to_trans; [apply (join_assoc 1 1 n 1);
      [unfold along; lia|exact du|apply (of_dim_join 1 n); [now apply read_of|exact leaf|lia|easy]|now apply read_of]|].
    apply to_join; [|apply to_refl].
    eapply to_trans; [apply (join_assoc 1 1 1 n); [unfold along; lia|exact du|now apply read_of|exact leaf]|].
    apply to_join; [now apply (read_app 1)|apply to_refl].
  - intros j l Il N IN r Ir n le (lt & sl & sN & some & sr). cbn [read_block before_block].
    assert (nN : read N <> None) by now apply (read_some n).
    assert (hN : read N <> None /\ to (join (read u) (read N)) (read (before u N)))
      by (split; [exact nN|destruct (IN n le sN); [easy|assumption]]).
    apply (distribute_left_at n j); try assumption; try lia; [|now apply read_of| | |].
    + apply (of_dim_join j n); [now apply read_of|now apply read_of|lia|exact nN].
    + right. split; [now apply join_some|].
      apply (distribute_left_at j n); try assumption; try lia; [now apply read_of|now apply read_of| | |now right].
      * apply (part j l sl), (Il j); [lia|exact sl].
      * now right.
    + apply (part j r sr), (Ir j); [lia|exact sr].
    + left. now apply join_some.
Qed.

Lemma read_after u : sized 1 u ->
  (forall s n, 2 <= n -> sized n s -> s = nil \/ to (join (read s) (read u)) (read (after u s))) /\
  (forall b n, 2 <= n -> sized_block n b -> to (join (read_block b) (read u)) (read_block (after_block u b))).
Proof.
  intros su. pose proof (read_of 1 u su) as du.
  assert (part : forall n s, sized n s -> s = nil \/ to (join (read s) (read u)) (read (after u s)) ->
    read s = None /\ read (after u s) = None \/ read s <> None /\ to (join (read s) (read u)) (read (after u s))).
  { intros n s ss [->|h]; [now left|]. destruct s as [|b s]; [now left|right]. split; [|exact h].
    now apply (read_some n). }
  apply seq_block_ind.
  - now left.
  - intros b Ib s Is n le [sb ss]. right. cbn [read after].
    apply (distribute_right_at n n); try assumption; [now apply block_of|now apply read_of| | |].
    + right. split; [now apply (block_some n)|now apply (Ib n)].
    + apply (part n s ss), (Is n le ss).
    + left. now apply (block_some n).
  - intros u' _ x v _ n le (dx & _ & su' & sv & _). cbn [read_block after_block].
    assert (leaf : of_dim n (Some (Leaf x))) by (intros e [= <-]; exact dx).
    eapply to_trans; [apply (join_assoc 1 n 1 1);
      [unfold along; lia|apply (of_dim_join 1 n); [now apply read_of|exact leaf|lia|easy]|now apply read_of|exact du]|].
    apply to_join; [apply to_refl|]. now apply (read_app 1).
  - intros j l Il N IN r Ir n le (lt & sl & sN & some & sr). cbn [read_block after_block].
    assert (nN : read N <> None) by now apply (read_some n).
    assert (hN : read N <> None /\ to (join (read N) (read u)) (read (after u N)))
      by (split; [exact nN|destruct (IN n le sN); [easy|assumption]]).
    apply (distribute_right_at n j); try assumption; try lia; [|now apply read_of| | |].
    + apply (of_dim_join j n); [now apply read_of|now apply read_of|lia|exact nN].
    + right. split; [now apply join_some|].
      apply (distribute_right_at j n); try assumption; try lia; [now apply read_of|now apply read_of| | |now right].
      * apply (part j l sl), (Il j); [lia|exact sl].
      * now right.
    + apply (part j r sr), (Ir j); [lia|exact sr].
    + left. now apply join_some.
Qed.

(* ** Whiskers of higher dimension *)
Lemma sized_left_whisker j n a s : 2 <= j < n -> sized j a -> sized n s -> s <> nil -> sized n (left_whisker j a s).
Proof.
  intros lt sa ss some. assert (new : sized n (cons (Whisker j a s nil) nil)) by (cbn; tauto).
  destruct s as [|[u x v|i l N r] [|c t]]; try exact new; try easy. cbn [left_whisker].
  destruct (Nat.eqb_spec j i) as [<-|]; [|exact new]. cbn in ss |- *. destruct ss as [(? & ? & ? & ? & ?) _].
  repeat split; try assumption; try lia. now apply sized_app.
Qed.
Lemma sized_right_whisker j n a s : 2 <= j < n -> sized j a -> sized n s -> s <> nil -> sized n (right_whisker j a s).
Proof.
  intros lt sa ss some. assert (new : sized n (cons (Whisker j nil s a) nil)) by (cbn; tauto).
  destruct s as [|[u x v|i l N r] [|c t]]; try exact new; try easy. cbn [right_whisker].
  destruct (Nat.eqb_spec j i) as [<-|]; [|exact new]. cbn in ss |- *. destruct ss as [(? & ? & ? & ? & ?) _].
  repeat split; try assumption; try lia. now apply sized_app.
Qed.

Lemma read_left_whisker j n a s : 2 <= j < n -> sized j a -> sized n s -> s <> nil ->
  to (join (read a) (read s)) (read (left_whisker j a s)).
Proof.
  intros lt sa ss some.
  assert (new : to (join (read a) (read s)) (read (cons (Whisker j a s nil) nil)))
    by (cbn [read read_block]; rewrite !join_none; apply to_refl).
  destruct s as [|[u x v|i l N r] [|c t]]; try exact new; try easy. cbn [left_whisker].
  destruct (Nat.eqb_spec j i) as [<-|]; [|exact new]. clear new.
  cbn [sized sized_block] in ss. destruct ss as [(_ & sl & sN & nN & sr) _].
  cbn [read read_block]. rewrite !join_none.
  pose proof (read_of j a sa) as da. pose proof (read_of j l sl) as dl. pose proof (read_of n N sN) as dN.
  pose proof (read_of j r sr) as dr. pose proof (read_some n N sN nN) as here.
  eapply to_trans; [apply (join_assoc j j n j); [unfold along; lia|exact da|apply (of_dim_join j n); auto; lia|exact dr]|].
  apply to_join; [|apply to_refl].
  eapply to_trans; [apply (join_assoc j j j n); [unfold along; lia|exact da|exact dl|exact dN]|].
  apply to_join; [|apply to_refl]. apply (read_app j); [lia|assumption|assumption].
Qed.
Lemma read_right_whisker j n a s : 2 <= j < n -> sized j a -> sized n s -> s <> nil ->
  to (join (read s) (read a)) (read (right_whisker j a s)).
Proof.
  intros lt sa ss some.
  assert (new : to (join (read s) (read a)) (read (cons (Whisker j nil s a) nil)))
    by (cbn [read read_block]; rewrite !join_none; apply to_refl).
  destruct s as [|[u x v|i l N r] [|c t]]; try exact new; try easy. cbn [right_whisker].
  destruct (Nat.eqb_spec j i) as [<-|]; [|exact new]. clear new.
  cbn [sized sized_block] in ss. destruct ss as [(_ & sl & sN & nN & sr) _].
  cbn [read read_block]. rewrite !join_none.
  pose proof (read_of j a sa) as da. pose proof (read_of j l sl) as dl. pose proof (read_of n N sN) as dN.
  pose proof (read_of j r sr) as dr. pose proof (read_some n N sN nN) as here.
  eapply to_trans; [apply (join_assoc j n j j); [unfold along; lia|apply (of_dim_join j n); auto; lia|exact dr|exact da]|].
  apply to_join; [apply to_refl|]. apply (read_app j); [lia|assumption|assumption].
Qed.

(* ** An expression that rewrites to a normal form *)
Fixpoint reaches (e : expr) (v : value) : Prop :=
  match v with
  | Pt x => adim x = 0 /\ e = Leaf x
  | Word n s => 1 <= n /\ sized n s /\ s <> nil /\ to (Some e) (read s)
  | Unit v => exists e', rewrites e (One e') /\ reaches e' v
  end.

Lemma rewrites_dim a b : rewrites a b -> edim a = edim b.
Proof. induction 1; cbn [NormalForm.edim] in *; try lia. Qed.
Lemma reaches_dim e v : reaches e v -> edim e = vdim v.
Proof.
  revert e. induction v as [x|n s|v IH]; intros e; cbn [reaches vdim].
  - now intros [d ->].
  - intros (_ & ss & _ & steps). inversion steps as [|a b step]; subst. rewrite (rewrites_dim _ _ step).
    now apply (read_of n s ss).
  - intros (e' & step & rest). rewrite (rewrites_dim _ _ step). cbn. now rewrite (IH e' rest).
Qed.
Lemma reaches_back a b v : rewrites a b -> reaches b v -> reaches a v \/ exists x, v = Pt x.
Proof.
  intros step. destruct v as [x|n s|v]; cbn [reaches]; [eauto|left|left].
  - destruct H as (? & ? & ? & rest). repeat split; try assumption. exact (to_trans _ _ _ (to_some _ _ step) rest).
  - destruct H as (e' & more & rest). exists e'. split; [eauto using rewrites|exact rest].
Qed.
Lemma reaches_step a b v : 1 <= edim b -> rewrites a b -> reaches b v -> reaches a v.
Proof.
  intros pos step rest. destruct (reaches_back a b v step rest) as [done|[x ->]]; [exact done|].
  cbn in rest. destruct rest as [d ->]. cbn in pos. lia.
Qed.

Lemma reaches_words a b p s q t : reaches a (Word p s) -> reaches b (Word q t) ->
  reaches (Comp a b) (NormalForm.join p s q t).
Proof.
  intros (pp & ss & ns & ha) (pq & st & nt & hb).
  assert (start : to (Some (Comp a b)) (join (read s) (read t))) by exact (to_join _ _ _ _ ha hb).
  unfold NormalForm.join. destruct (Nat.eqb_spec p q) as [<-|other].
  - split; [exact pp|]. split; [now apply sized_app|]. split; [now destruct s|].
    eapply to_trans; [exact start|now apply (read_app p)].
  - destruct (Nat.ltb_spec p q); unfold join_left, join_right.
    + split; [exact pq|]. destruct (Nat.eqb_spec p 1) as [->|].
      * split; [apply sized_before; auto; lia|]. split; [now rewrite before_nil|].
        eapply to_trans; [exact start|]. destruct (proj1 (read_before s ss) t q ltac:(lia) st); [easy|assumption].
      * split; [apply sized_left_whisker; auto; lia|].
        split; [destruct t as [|[]  []]; cbn; try destruct (Nat.eqb _ _); discriminate|].
        eapply to_trans; [exact start|apply (read_left_whisker p q); auto; lia].
    + split; [exact pp|]. destruct (Nat.eqb_spec q 1) as [->|].
      * split; [apply sized_after; auto; lia|]. split; [now rewrite after_nil|].
        eapply to_trans; [exact start|]. destruct (proj1 (read_after t st) s p ltac:(lia) ss); [easy|assumption].
      * split; [apply sized_right_whisker; auto; lia|].
        split; [destruct s as [|[]  []]; cbn; try destruct (Nat.eqb _ _); discriminate|].
        eapply to_trans; [exact start|apply (read_right_whisker q p); auto; lia].
Qed.

Lemma reaches_comp v w a b : 1 <= edim a -> 1 <= edim b -> reaches a v -> reaches b w -> reaches (Comp a b) (cmp v w).
Proof.
  revert w a b. induction v as [x|p s|v IHv]; intros w a b pa pb ha hb.
  - rewrite (reaches_dim _ _ ha) in pa. cbn in pa. lia.
  - revert a b pa pb ha hb. induction w as [y|q t|w IHw]; intros a b pa pb ha hb.
    + rewrite (reaches_dim _ _ hb) in pb. cbn in pb. lia.
    + now apply reaches_words.
    + pose proof (reaches_dim _ _ ha) as da. pose proof (reaches_dim _ _ hb) as db.
      destruct hb as (e & step & he). pose proof (reaches_dim _ _ he) as de. cbn [vdim] in da, db.
      destruct (Nat.le_gt_cases (vdim (Unit w)) p) as [small|big].
      * rewrite cmp_word_small by exact small. cbn [vdim] in small. apply (reaches_step _ a); [exact pa| |exact ha].
        eapply r_trans; [apply r_comp; [constructor|exact step]|]. apply r_unit_right. lia.
      * cbn [vdim] in big. rewrite cmp_right_big by (cbn [vdim]; lia). exists (Comp a e). split.
        -- eapply r_trans; [apply r_comp; [constructor|exact step]|]. apply r_whisker_left. lia.
        -- apply IHw; try assumption. lia.
  - pose proof (reaches_dim _ _ ha) as da. pose proof (reaches_dim _ _ hb) as db.
    destruct ha as (e & step & he). pose proof (reaches_dim _ _ he) as de. cbn [vdim] in da.
    destruct (Nat.le_gt_cases (vdim (Unit v)) (vdim w)) as [small|big].
    + rewrite cmp_left_small by exact small. cbn [vdim] in small. apply (reaches_step _ b); [exact pb| |exact hb].
      eapply r_trans; [apply r_comp; [exact step|constructor]|]. apply r_unit_left. lia.
    + cbn [vdim] in big. rewrite cmp_left_big by lia. exists (Comp e b). split.
      * eapply r_trans; [apply r_comp; [exact step|constructor]|]. apply r_whisker_right. lia.
      * apply IHv; try assumption. lia.
Qed.

(* The factors of composites have dimension ≥ 1 *)
Fixpoint composites (e : expr) : Prop := match e with
  | Leaf _ => True | One e => composites e
  | Comp a b => composites a /\ composites b /\ 1 <= edim a /\ 1 <= edim b end.

Theorem rewrites_to_nf e : composites e -> reaches e (nf e).
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn [composites NormalForm.nf]; intros ok.
  - unfold leaf. destruct (adim x) as [|n] eqn:d; cbn; [now split|].
    repeat split; try lia; try assumption; try easy. do 2 constructor.
  - exists e. split; [constructor|now apply IH].
  - destruct ok as (ca & cb & pa & pb). now apply reaches_comp; auto.
Qed.

(* Two expressions that reach one normal form rewrite to one expression *)
Lemma reaches_meet a b v : reaches a v -> reaches b v -> exists c, rewrites a c /\ rewrites b c.
Proof.
  revert a b. induction v as [x|n s|v IH]; intros a b; cbn [reaches].
  - intros [_ ->] [_ ->]. exists (Leaf x). split; constructor.
  - intros (_ & _ & _ & ha) (_ & _ & _ & hb). inversion ha as [|a' c sa e e']. subst. rewrite <- e' in hb.
    inversion hb; subst. eauto.
  - intros (a' & sa & ha) (b' & sb & hb). destruct (IH a' b' ha hb) as (c & ca & cb).
    exists (One c). split; eauto using rewrites.
Qed.
Corollary same_nf_meet a b : composites a -> composites b -> nf a = nf b ->
  exists c, rewrites a c /\ rewrites b c.
Proof.
  intros ca cb same. apply (reaches_meet a b (nf a)); [now apply rewrites_to_nf|].
  rewrite same. now apply rewrites_to_nf.
Qed.
End Rewriting.

(* ** Typed words

   For typed words every rewriting step is one of the laws of NormalForm.v. *)
Section Typed.
Context {Atom : Type} (adim : Atom -> nat).
Local Abbreviation expr := (@expr Atom).
Local Abbreviation edim := (edim adim).
Local Abbreviation nf := (nf adim).
Context (aface : bool -> Atom -> expr).
Local Abbreviation face := (face adim aface).
Local Abbreviation faces := (faces adim aface).
Local Abbreviation fits := (fits adim aface).
Local Abbreviation rewrites := (rewrites adim).

(* A composite along dimension k is typed when the k-target of the first factor
   and the k-source of the second have the same normal form. *)
Fixpoint typed (e : expr) : Prop := match e with
  | Leaf _ => True
  | One e => typed e
  | Comp a b => typed a /\ typed b /\ 1 <= edim a /\ 1 <= edim b /\
      nf (faces true (S (edim a - edim b)) a) = nf (faces false (S (edim b - edim a)) b)
  end.

(* Equality of typed words: [NormalForm.equal] with every word in a chain typed, not
   only fitting *)
Inductive equal : expr -> expr -> Prop :=
| equal_refl a : typed a -> equal a a
| equal_sym a b : equal a b -> equal b a
| equal_trans a b c : equal a b -> equal b c -> equal a c
| equal_law a b : typed a -> typed b -> law adim aface a b -> equal a b
| equal_one a b : equal a b -> equal (One a) (One b)
| equal_comp a b a' b' : typed (Comp a b) -> typed (Comp a' b') ->
    equal a a' -> equal b b' -> equal (Comp a b) (Comp a' b').

(* The signature is typed and globular *)
Hypothesis aface_dim : forall l x, edim (aface l x) = pred (adim x).
Hypothesis aface_typed : forall l x, 1 <= adim x -> typed (aface l x).
Hypothesis aface_globular : forall l x, 2 <= adim x ->
  nf (face l (aface true x)) = nf (face l (aface false x)).

Lemma typed_fits e : typed e -> fits e.
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn [typed NormalForm.fits]; auto.
  intros (ta & tb & pa & pb & meet). repeat split; auto. intros same.
  rewrite same, Nat.sub_diag in meet. exact meet.
Qed.
Lemma typed_composites e : typed e -> composites adim e.
Proof. induction e; cbn [typed composites]; tauto. Qed.
Lemma face_dim l e : typed e -> edim (face l e) = pred (edim e).
Proof. intros t. now apply edim_face, typed_fits. Qed.
Lemma nf_dim e : typed e -> vdim (nf e) = edim e.
Proof. intros t. now apply (vdim_nf adim aface), typed_fits. Qed.

Lemma face_same l a b : edim a = edim b -> face l (Comp a b) = if l then face true b else face false a.
Proof. intros e. cbn [NormalForm.face]. rewrite (proj2 (Nat.eqb_eq _ _) e). now destruct l. Qed.
Lemma face_right l a b : edim a < edim b -> face l (Comp a b) = Comp a (face l b).
Proof.
  intros lt. cbn [NormalForm.face]. destruct (Nat.eqb_spec (edim a) (edim b)); [lia|].
  destruct (Nat.ltb_spec (edim a) (edim b)); [reflexivity|lia].
Qed.
Lemma face_left l a b : edim b < edim a -> face l (Comp a b) = Comp (face l a) b.
Proof.
  intros lt. cbn [NormalForm.face]. destruct (Nat.eqb_spec (edim a) (edim b)); [lia|].
  destruct (Nat.ltb_spec (edim a) (edim b)); [lia|reflexivity].
Qed.
Lemma faces_add l i j e : faces l (i + j) e = faces l j (faces l i e).
Proof. revert e. induction i as [|i IH]; intros e; [reflexivity|]. cbn. apply IH. Qed.
Lemma faces_last l i e : faces l (S i) e = face l (faces l i e).
Proof. rewrite <- Nat.add_1_r. now rewrite faces_add. Qed.

(* ** One dimension at a time *)
Section Step.
Context (d : nat).
(* What is known below dimension d *)
Hypothesis below : forall x y, edim x < d -> typed x -> typed y -> nf x = nf y ->
  equal x y /\ (1 <= edim x -> forall l, nf (face l x) = nf (face l y)).

Hypothesis lower : forall e, edim e < d -> typed e ->
  (1 <= edim e -> forall l, typed (face l e)) /\
  (2 <= edim e -> forall l, nf (face l (face true e)) = nf (face l (face false e))).

(* Words with one normal form have faces with one normal form *)
Lemma deep l i x y : edim x < d -> i <= edim x -> typed x -> typed y -> nf x = nf y ->
  nf (faces l i x) = nf (faces l i y).
Proof.
  revert x y. induction i as [|i IH]; intros x y small le tx ty same; [exact same|]. cbn [NormalForm.faces].
  assert (dims : edim x = edim y) by (rewrite <- !nf_dim by assumption; now rewrite same).
  apply IH.
  - rewrite face_dim by assumption. lia.
  - rewrite face_dim by assumption. lia.
  - apply lower; [exact small|exact tx|lia].
  - apply lower; [lia|exact ty|lia].
  - now apply below; [| | | |lia].
Qed.

(* The faces of a face do not depend on the side of the face *)
Lemma face_side l l' j e : edim e <= d -> typed e -> S (S j) <= edim e ->
  (forall m, typed (face m e)) -> (forall m, nf (face m (face true e)) = nf (face m (face false e))) ->
  nf (faces l (S j) (face l' e)) = nf (faces l (S j) (face true e)).
Proof.
  intros le t big faced globe. destruct l'; [reflexivity|]. symmetry. cbn [NormalForm.faces].
  assert (dims : forall m, edim (face m e) = pred (edim e)) by (intros m; now apply face_dim).
  apply deep; [rewrite face_dim, dims by auto; lia|rewrite face_dim, dims by auto; lia| | |apply globe];
    (apply lower; [rewrite dims; lia|apply faced|rewrite dims; lia]).
Qed.

Lemma faces_and_globes e : edim e <= d -> typed e ->
  (1 <= edim e -> forall l, typed (face l e)) /\
  (2 <= edim e -> forall l, nf (face l (face true e)) = nf (face l (face false e))).
Proof.
  induction e as [x|e IH|a IHa b IHb]; intros le t.
  - split; intros pos l; [now apply aface_typed|now apply aface_globular].
  - split; intros pos l; [exact t|reflexivity].
  - pose proof t as (ta & tb & pa & pb & meet). cbn [NormalForm.edim] in le |- *.
    destruct (IHa ltac:(lia) ta) as [fa ga]. destruct (IHb ltac:(lia) tb) as [fb gb].
    specialize (fa pa). specialize (fb pb).
    pose proof (fun l => face_dim l a ta) as da. pose proof (fun l => face_dim l b tb) as db.
    destruct (Nat.lt_trichotomy (edim a) (edim b)) as [lt|[same|lt]].
    + split; intros pos l.
      * rewrite face_right by exact lt. cbn [typed]. rewrite db. repeat split; auto; try lia.
        replace (edim a - pred (edim b)) with (edim a - edim b) by lia. rewrite meet.
        replace (S (edim b - edim a)) with (S (S (pred (edim b) - edim a))) by lia.
        change (faces false (S (S (pred (edim b) - edim a))) b) with (faces false (S (pred (edim b) - edim a)) (face false b)).
        rewrite (face_side false l), (face_side false false); auto; try lia; apply gb; lia.
      * rewrite (face_right true a b lt), (face_right false a b lt). destruct (Nat.eq_dec (edim a) (pred (edim b))) as [next|].
        -- rewrite (face_same l a (face true b)), (face_same l a (face false b)) by (now rewrite db). destruct l; [apply gb; lia|reflexivity].
        -- rewrite (face_right l a (face true b)), (face_right l a (face false b)) by (rewrite db; lia). cbn [NormalForm.nf]. now rewrite gb by lia.
    + split; intros pos l; [rewrite face_same by exact same; now destruct l|].
      rewrite (face_same true a b same), (face_same false a b same).
      rewrite same, Nat.sub_diag in meet. cbn [NormalForm.faces] in meet.
      rewrite <- (ga ltac:(lia) l). rewrite (gb ltac:(lia) l). symmetry.
      apply below; auto; rewrite da; lia.
    + split; intros pos l.
      * rewrite face_left by exact lt. cbn [typed]. rewrite da. repeat split; auto; try lia.
        replace (edim b - pred (edim a)) with (edim b - edim a) by lia. rewrite <- meet.
        replace (S (edim a - edim b)) with (S (S (pred (edim a) - edim b))) by lia.
        change (faces true (S (S (pred (edim a) - edim b))) a) with (faces true (S (pred (edim a) - edim b)) (face true a)).
        apply face_side; auto; try lia. apply ga; lia.
      * rewrite (face_left true a b lt), (face_left false a b lt). destruct (Nat.eq_dec (edim b) (pred (edim a))) as [next|].
        -- rewrite (face_same l (face true a) b), (face_same l (face false a) b) by (now rewrite da). destruct l; [reflexivity|apply ga; lia].
        -- rewrite (face_left l (face true a) b), (face_left l (face false a) b) by (rewrite da; lia). cbn [NormalForm.nf]. now rewrite ga by lia.
Qed.

(* ** The faces of composites *)
Lemma faces_typed l i e : edim e <= d -> typed e -> i <= edim e -> typed (faces l i e) /\ edim (faces l i e) = edim e - i.
Proof.
  revert e. induction i as [|i IH]; intros e le t small; cbn [NormalForm.faces]; [split; [exact t|lia]|].
  destruct (IH (face l e)) as [tf df]; rewrite ?face_dim by exact t; try lia.
  - apply faces_and_globes; auto; lia.
  - split; [exact tf|]. rewrite df, face_dim by exact t. lia.
Qed.

Lemma faces_dim l i e : edim e <= d -> typed e -> i <= edim e -> edim (faces l i e) = edim e - i.
Proof. intros le t small. now apply faces_typed. Qed.

(* A face along which a and b are not composed *)
Lemma faces_right l i a b : edim b <= d -> typed b -> i + edim a <= edim b ->
  faces l i (Comp a b) = Comp a (faces l i b).
Proof.
  revert b. induction i as [|i IH]; intros b le tb small; [reflexivity|]. cbn [NormalForm.faces].
  rewrite face_right by lia. destruct (Nat.eq_dec (edim b) 0); [lia|].
  apply IH; rewrite ?face_dim by exact tb; try lia. apply faces_and_globes; auto; lia.
Qed.
Lemma faces_left l i a b : edim a <= d -> typed a -> i + edim b <= edim a ->
  faces l i (Comp a b) = Comp (faces l i a) b.
Proof.
  revert a. induction i as [|i IH]; intros a le ta small; [reflexivity|]. cbn [NormalForm.faces].
  rewrite face_left by lia. destruct (Nat.eq_dec (edim a) 0); [lia|].
  apply IH; rewrite ?face_dim by exact ta; try lia. apply faces_and_globes; auto; lia.
Qed.

(* The k-faces of a composite along dimension k *)
Lemma faces_comp a b i : edim a <= d -> edim b <= d -> typed a -> typed b -> 1 <= edim a -> 1 <= edim b ->
  i = (edim a - edim b) + (edim b - edim a) ->
  faces true (S i) (Comp a b) = faces true (S (edim b - edim a)) b /\
  faces false (S i) (Comp a b) = faces false (S (edim a - edim b)) a.
Proof.
  intros la lb ta tb pa pb ->. rewrite !faces_last. destruct (Nat.le_gt_cases (edim a) (edim b)) as [le|lt].
  - replace (edim a - edim b) with 0 by lia. cbn [Nat.add]. rewrite !(faces_right _ (edim b - edim a)) by (auto; lia).
    rewrite !face_same by (rewrite faces_dim by (auto; lia); lia). split; reflexivity.
  - replace (edim b - edim a) with 0 by lia. rewrite Nat.add_0_r. rewrite !(faces_left _ (edim a - edim b)) by (auto; lia).
    rewrite !face_same by (rewrite faces_dim by (auto; lia); lia). split; reflexivity.
Qed.

(* Below the first dimension, a face does not depend on the sides of the earlier ones *)
Lemma faces_side l l' i j e : edim e <= d -> typed e -> i + S j <= edim e ->
  nf (faces l (S j) (faces l' i e)) = nf (faces l (i + S j) e).
Proof.
  revert e. induction i as [|i IH]; intros e le t small; [reflexivity|]. cbn [NormalForm.faces Nat.add].
  destruct (faces_and_globes e le t) as [faced globe]. specialize (faced ltac:(lia)). specialize (globe ltac:(lia)).
  assert (dims : forall m, edim (face m e) = pred (edim e)) by (intros m; now apply face_dim).
  change (faces l j (face l (faces l' i (face l' e)))) with (faces l (S j) (faces l' i (face l' e))).
  rewrite IH by (rewrite ?dims; auto; lia). replace (i + S j) with (S (i + j)) by lia.
  rewrite (face_side l l'), <- (face_side l l) by (auto; lia). reflexivity.
Qed.

(* ** Each rewriting step is a law *)
Definition good a b := typed b /\ nf a = nf b /\ (1 <= edim a -> forall l, nf (face l a) = nf (face l b)) /\ equal a b.

Lemma same_dim a b : typed a -> typed b -> nf a = nf b -> edim a = edim b.
Proof. intros ta tb same. rewrite <- !nf_dim by assumption. now rewrite same. Qed.

(* A law between typed words, with the right faces, is good *)
Lemma good_law a b : typed a -> typed b -> law adim aface a b ->
  (1 <= edim a -> forall l, nf (face l a) = nf (face l b)) -> good a b.
Proof.
  intros ta tb step faced. pose proof (typed_fits a ta). pose proof (typed_fits b tb).
  split; [exact tb|]. split; [now apply (nf_law adim aface aface_dim)|]. split; [exact faced|now apply equal_law].
Qed.

Lemma good_comp a b a' b' : edim (Comp a b) <= d -> typed (Comp a b) -> good a a' -> good b b' -> good (Comp a b) (Comp a' b').
Proof.
  intros le t (ta' & na & fa & ea) (tb' & nb & fb & eb). pose proof t as (ta & tb & pa & pb & meet).
  cbn [NormalForm.edim] in le. specialize (fa pa). specialize (fb pb).
  pose proof (same_dim a a' ta ta' na) as da. pose proof (same_dim b b' tb tb' nb) as db.
  assert (t' : typed (Comp a' b')).
  { cbn [typed]. rewrite <- da, <- db. repeat split; auto. cbn [NormalForm.faces] in *.
    transitivity (nf (faces true (edim a - edim b) (face true a))); [symmetry|rewrite meet].
    - apply deep; auto; rewrite ?face_dim by assumption; try lia; apply faces_and_globes; auto; lia.
    - apply deep; auto; rewrite ?face_dim by assumption; try lia; apply faces_and_globes; auto; lia. }
  split; [exact t'|]. split; [cbn; congruence|]. split.
  - intros _ l. destruct (Nat.lt_trichotomy (edim a) (edim b)) as [lt|[same|lt]].
    + rewrite !face_right by lia. cbn [NormalForm.nf]. now rewrite na, fb.
    + rewrite !face_same by lia. destruct l; auto.
    + rewrite !face_left by lia. cbn [NormalForm.nf]. now rewrite nb, fa.
  - now apply equal_comp.
Qed.

Ltac by_dim := cbn [NormalForm.edim]; rewrite ?face_dim by assumption; lia.

Lemma typed_assoc a b c : edim a <= d -> edim b <= d -> edim c <= d -> three adim a b c ->
  typed (Comp (Comp a b) c) <-> typed (Comp a (Comp b c)).
Proof.
  intros la lb lc (m & dims). unfold along in dims. cbn [typed NormalForm.edim]. split.
  - intros ((ta & tb & pa & pb & ab) & tc & _ & pc & abc).
    replace (Nat.max (edim a) (edim b) - edim c) with ((edim a - edim b) + (edim b - edim a)) in abc by lia.
    rewrite (proj1 (faces_comp a b _ la lb ta tb pa pb eq_refl)) in abc.
    replace (edim c - Nat.max (edim a) (edim b)) with (edim c - edim b) in abc by lia.
    replace (edim b - edim a) with (edim b - edim c) in abc by lia.
    repeat split; auto; try lia.
    replace (Nat.max (edim b) (edim c) - edim a) with ((edim b - edim c) + (edim c - edim b)) by lia.
    rewrite (proj2 (faces_comp b c _ lb lc tb tc pb pc eq_refl)).
    replace (edim a - Nat.max (edim b) (edim c)) with (edim a - edim b) by lia.
    replace (edim b - edim c) with (edim b - edim a) by lia. exact ab.
  - intros (ta & (tb & tc & pb & pc & bc) & pa & _ & abc).
    replace (Nat.max (edim b) (edim c) - edim a) with ((edim b - edim c) + (edim c - edim b)) in abc by lia.
    rewrite (proj2 (faces_comp b c _ lb lc tb tc pb pc eq_refl)) in abc.
    replace (edim a - Nat.max (edim b) (edim c)) with (edim a - edim b) in abc by lia.
    replace (edim b - edim c) with (edim b - edim a) in abc by lia.
    repeat split; auto; try lia.
    replace (Nat.max (edim a) (edim b) - edim c) with ((edim a - edim b) + (edim b - edim a)) by lia.
    rewrite (proj1 (faces_comp a b _ la lb ta tb pa pb eq_refl)).
    replace (edim c - Nat.max (edim a) (edim b)) with (edim c - edim b) by lia.
    replace (edim b - edim a) with (edim b - edim c) by lia. exact bc.
Qed.

Lemma assoc_faces a b c l : edim a <= d -> edim b <= d -> edim c <= d -> typed a -> typed b -> typed c ->
  three adim a b c -> nf (face l (Comp (Comp a b) c)) = nf (face l (Comp a (Comp b c))).
Proof.
  intros la lb lc ta tb tc (m & dims). unfold along in dims.
  assert (faced : forall e, edim e <= d -> typed e -> 1 <= edim e -> vdim (nf (face l e)) = pred (edim e)).
  { intros e le t pos. rewrite nf_dim by (apply faces_and_globes; auto; lia). now apply face_dim. }
  assert (cut : edim a = m /\ edim b = m /\ edim c = m \/ m < edim a /\ edim b = m /\ edim c = m \/
    edim a = m /\ m < edim b /\ edim c = m \/ edim a = m /\ edim b = m /\ m < edim c) by lia.
  destruct cut as [(ea & eb & ec)|[(ea & eb & ec)|[(ea & eb & ec)|(ea & eb & ec)]]].
  - rewrite (face_same l (Comp a b) c), (face_same l a (Comp b c)) by by_dim.
    destruct l; rewrite face_same by by_dim; reflexivity.
  - rewrite (face_left l (Comp a b) c), (face_left l a b), (face_left l a (Comp b c)) by by_dim.
    cbn [NormalForm.nf]. apply (cmp_assoc m). unfold along. rewrite faced, !nf_dim by (auto; lia). lia.
  - rewrite (face_left l (Comp a b) c), (face_right l a b), (face_right l a (Comp b c)), (face_left l b c) by by_dim.
    cbn [NormalForm.nf]. apply (cmp_assoc m). unfold along. rewrite faced, !nf_dim by (auto; lia). lia.
  - rewrite (face_right l (Comp a b) c), (face_right l a (Comp b c)), (face_right l b c) by by_dim.
    cbn [NormalForm.nf]. apply (cmp_assoc m). unfold along. rewrite faced, !nf_dim by (auto; lia). lia.
Qed.

(* The faces of a composite of dimension below the one it is composed along *)
Lemma low_faces l a b : edim a <= d -> edim b <= d -> typed (Comp a b) -> 2 <= edim a -> 2 <= edim b ->
  nf (faces l (edim a) a) = nf (faces l (edim (Comp a b)) (Comp a b)) /\
  nf (faces l (edim b) b) = nf (faces l (edim (Comp a b)) (Comp a b)).
Proof.
  intros la lb t pa pb. pose proof t as (ta & tb & _).
  destruct (faces_comp a b _ la lb ta tb ltac:(lia) ltac:(lia) eq_refl) as [last first].
  set (j := Nat.min (edim a) (edim b) - 2).
  assert (le : edim (Comp a b) <= d) by by_dim.
  replace (edim (Comp a b)) with (S (edim a - edim b + (edim b - edim a)) + S j) by by_dim. split.
  - rewrite <- (faces_side l false _ j (Comp a b)), first by (auto; by_dim). rewrite faces_side by (auto; lia).
    f_equal. f_equal. lia.
  - rewrite <- (faces_side l true _ j (Comp a b)), last by (auto; by_dim). rewrite faces_side by (auto; lia).
    f_equal. f_equal. lia.
Qed.

Lemma good_unit_left e c : edim c <= d -> typed (Comp (One e) c) -> S (edim e) <= edim c -> good (Comp (One e) c) c.
Proof.
  intros le t small. pose proof t as (te & tc & _ & pc & meet). cbn [typed] in te. cbn [NormalForm.edim] in meet.
  replace (S (edim e) - edim c) with 0 in meet by lia.
  change (nf e = nf (faces false (S (edim c - S (edim e))) c)) in meet.
  set (n := edim c - S (edim e)) in *.
  destruct (faces_typed false (S n) c le tc ltac:(lia)) as [ts ds].
  assert (same : nf (Comp (One e) c) = nf c).
  { cbn [NormalForm.nf]. apply cmp_left_small. cbn [vdim]. rewrite !nf_dim by assumption. exact small. }
  split; [exact tc|]. split; [exact same|]. split.
  - intros _ l. destruct (Nat.eq_dec (S (edim e)) (edim c)) as [top|].
    + rewrite face_same by exact top. destruct l; [reflexivity|]. cbn [NormalForm.face].
      rewrite meet. unfold n. rewrite top, Nat.sub_diag. reflexivity.
    + rewrite face_right by by_dim. cbn [NormalForm.nf]. apply cmp_left_small. cbn [vdim].
      rewrite !nf_dim, face_dim by (auto; apply faces_and_globes; auto; lia). lia.
  - destruct (below e (faces false (S n) c) ltac:(lia) te ts meet) as [eq _].
    assert (t' : typed (Comp (One (faces false (S n) c)) c)).
    { cbn [typed NormalForm.edim]. repeat split; auto; try lia. rewrite ds.
      replace (S (edim c - S n) - edim c) with 0 by lia.
      change (nf (faces false (S n) c) = nf (faces false (S (edim c - S (edim c - S n))) c)).
      f_equal. f_equal. lia. }
    eapply equal_trans; [apply equal_comp; [exact t|exact t'|now apply equal_one|]|].
    + now apply equal_refl.
    + apply equal_law; [exact t'|exact tc|]. apply unit_left; [lia|].
      intros i small'. apply typed_fits. apply faces_typed; auto; lia.
Qed.
Lemma unit_right_value e c : edim c <= d -> typed e -> typed c -> S (edim e) <= edim c ->
  nf e = nf (faces true (S (edim c - S (edim e))) c) -> cmp (nf c) (Unit (nf e)) = nf c.
Proof.
  intros le te tc small meet. set (n := edim c - S (edim e)) in *. rewrite meet.
  destruct (faces_typed true (S n) c le tc ltac:(lia)) as [ts ds].
  apply (nf_law adim aface aface_dim (Comp c (One (faces true (S n) c))) c).
  - apply typed_fits. cbn [typed NormalForm.edim]. repeat split; auto; try lia. rewrite ds.
    replace (S (edim c - S n) - edim c) with 0 by lia.
    change (nf (faces true (S (edim c - S (edim c - S n))) c) = nf (faces true (S n) c)).
    f_equal. f_equal. lia.
  - now apply typed_fits.
  - apply unit_right; [lia|]. intros i small'. apply typed_fits. apply faces_typed; auto; lia.
Qed.
Lemma good_unit_right e c : edim c <= d -> typed (Comp c (One e)) -> S (edim e) <= edim c -> good (Comp c (One e)) c.
Proof.
  intros le t small. pose proof t as (tc & te & pc & _ & meet). cbn [typed] in te. cbn [NormalForm.edim] in meet.
  replace (S (edim e) - edim c) with 0 in meet by lia.
  change (nf (faces true (S (edim c - S (edim e))) c) = nf e) in meet. symmetry in meet.
  set (n := edim c - S (edim e)) in *.
  destruct (faces_typed true (S n) c le tc ltac:(lia)) as [ts ds].
  split; [exact tc|]. split; [now apply unit_right_value|]. split.
  - intros _ l. destruct (Nat.eq_dec (S (edim e)) (edim c)) as [top|].
    + rewrite face_same by (symmetry; exact top). destruct l; [|reflexivity]. cbn [NormalForm.face].
      rewrite meet. unfold n. rewrite top, Nat.sub_diag. reflexivity.
    + rewrite face_left by by_dim. cbn [NormalForm.nf]. assert (small' : S (edim e) <= edim (face l c)) by (rewrite face_dim by assumption; lia).
      apply unit_right_value; auto; [rewrite face_dim by assumption; lia|apply faces_and_globes; auto; lia|].
      rewrite meet, face_dim by assumption. unfold n.
      replace (edim c - S (edim e)) with (S (pred (edim c) - S (edim e))) by lia.
      symmetry. exact (faces_side true l 1 (pred (edim c) - S (edim e)) c le tc ltac:(lia)).
  - destruct (below e (faces true (S n) c) ltac:(lia) te ts meet) as [eq _].
    assert (t' : typed (Comp c (One (faces true (S n) c)))).
    { cbn [typed NormalForm.edim]. repeat split; auto; try lia. rewrite ds.
      replace (S (edim c - S n) - edim c) with 0 by lia.
      change (nf (faces true (S (edim c - S (edim c - S n))) c) = nf (faces true (S n) c)).
      f_equal. f_equal. lia. }
    eapply equal_trans; [apply equal_comp; [exact t|exact t'| |now apply equal_one]|].
    + now apply equal_refl.
    + apply equal_law; [exact t'|exact tc|]. apply unit_right; [lia|].
      intros i small'. apply typed_fits. apply faces_typed; auto; lia.
Qed.

Lemma good_whisker_right c e : typed (Comp (One c) e) -> edim e <= edim c -> good (Comp (One c) e) (One (Comp c e)).
Proof.
  intros t small. pose proof t as (tc & te & _ & pe & meet). cbn [typed] in tc. cbn [NormalForm.edim] in meet.
  replace (S (edim c) - edim e) with (S (edim c - edim e)) in meet by lia.
  replace (edim e - S (edim c)) with (edim e - edim c) in meet by lia.
  apply good_law; [exact t| |now constructor|].
  - cbn [typed]. repeat split; auto. lia.
  - intros _ l. rewrite face_left by by_dim. reflexivity.
Qed.
Lemma good_whisker_left c e : typed (Comp c (One e)) -> edim c <= edim e -> good (Comp c (One e)) (One (Comp c e)).
Proof.
  intros t small. pose proof t as (tc & te & pc & _ & meet). cbn [typed] in te. cbn [NormalForm.edim] in meet.
  replace (S (edim e) - edim c) with (S (edim e - edim c)) in meet by lia.
  replace (edim c - S (edim e)) with (edim c - edim e) in meet by lia.
  apply good_law; [exact t| |now constructor|].
  - cbn [typed]. repeat split; auto. lia.
  - intros _ l. rewrite face_right by by_dim. reflexivity.
Qed.

Lemma good_distribute_left f a b : edim a <= d -> edim b <= d -> typed (Comp f (Comp a b)) ->
  edim f = 1 -> 2 <= edim a -> 2 <= edim b -> good (Comp f (Comp a b)) (Comp (Comp f a) (Comp f b)).
Proof.
  intros la lb t df pa pb. pose proof t as (tf & tab & _ & _ & meet). pose proof tab as (ta & tb & _ & _ & ab).
  destruct (low_faces false a b la lb tab pa pb) as [low_a low_b].
  assert (faced : forall l e, edim e <= d -> typed e -> 1 <= edim e -> vdim (nf (face l e)) = pred (edim e)).
  { intros l e le' t' pos. rewrite nf_dim by (apply faces_and_globes; auto; lia). now apply face_dim. }
  assert (whisker : forall e, typed e -> 2 <= edim e ->
    nf (faces false (edim e) e) = nf (faces false (edim (Comp a b)) (Comp a b)) -> typed (Comp f e)).
  { intros e te pe low. cbn [typed]. rewrite df. repeat split; auto; try lia.
    replace (1 - edim e) with 0 by lia. replace (S (edim e - 1)) with (edim e) by lia. rewrite low.
    rewrite df in meet. replace (1 - edim (Comp a b)) with 0 in meet by by_dim.
    replace (S (edim (Comp a b) - 1)) with (edim (Comp a b)) in meet by by_dim. exact meet. }
  apply good_law; [exact t| |now constructor|].
  - cbn [typed]. split; [now apply (whisker a)|]. split; [now apply (whisker b)|]. cbn [NormalForm.edim]. rewrite df.
    repeat split; try lia. rewrite !(Nat.max_r 1) by lia. rewrite !faces_right by (auto; lia).
    cbn [NormalForm.nf]. now rewrite ab.
  - intros _ l. rewrite (face_right l f (Comp a b)) by by_dim. destruct (Nat.lt_trichotomy (edim a) (edim b)) as [lt|[same|lt]].
    + rewrite (face_right l a b), (face_right l (Comp f a) (Comp f b)), (face_right l f b) by by_dim.
      cbn [NormalForm.nf]. apply cmp_distribute_left; rewrite ?faced, ?nf_dim by (auto; lia); lia.
    + rewrite (face_same l a b), (face_same l (Comp f a) (Comp f b)) by by_dim.
      destruct l; rewrite face_right by by_dim; reflexivity.
    + rewrite (face_left l a b), (face_left l (Comp f a) (Comp f b)), (face_right l f a) by by_dim.
      cbn [NormalForm.nf]. apply cmp_distribute_left; rewrite ?faced, ?nf_dim by (auto; lia); lia.
Qed.
Lemma good_distribute_right f a b : edim a <= d -> edim b <= d -> typed (Comp (Comp a b) f) ->
  edim f = 1 -> 2 <= edim a -> 2 <= edim b -> good (Comp (Comp a b) f) (Comp (Comp a f) (Comp b f)).
Proof.
  intros la lb t df pa pb. pose proof t as (tab & tf & _ & _ & meet). pose proof tab as (ta & tb & _ & _ & ab).
  destruct (low_faces true a b la lb tab pa pb) as [low_a low_b].
  assert (faced : forall l e, edim e <= d -> typed e -> 1 <= edim e -> vdim (nf (face l e)) = pred (edim e)).
  { intros l e le' t' pos. rewrite nf_dim by (apply faces_and_globes; auto; lia). now apply face_dim. }
  assert (whisker : forall e, typed e -> 2 <= edim e ->
    nf (faces true (edim e) e) = nf (faces true (edim (Comp a b)) (Comp a b)) -> typed (Comp e f)).
  { intros e te pe low. cbn [typed]. rewrite df. repeat split; auto; try lia.
    replace (1 - edim e) with 0 by lia. replace (S (edim e - 1)) with (edim e) by lia. rewrite low.
    rewrite df in meet. replace (1 - edim (Comp a b)) with 0 in meet by by_dim.
    replace (S (edim (Comp a b) - 1)) with (edim (Comp a b)) in meet by by_dim. exact meet. }
  apply good_law; [exact t| |now constructor|].
  - cbn [typed]. split; [now apply (whisker a)|]. split; [now apply (whisker b)|]. cbn [NormalForm.edim]. rewrite df.
    repeat split; try lia. rewrite (Nat.max_l (edim a) 1), (Nat.max_l (edim b) 1) by lia. rewrite !faces_left by (auto; lia).
    cbn [NormalForm.nf]. now rewrite ab.
  - intros _ l. rewrite (face_left l (Comp a b) f) by by_dim. destruct (Nat.lt_trichotomy (edim a) (edim b)) as [lt|[same|lt]].
    + rewrite (face_right l a b), (face_right l (Comp a f) (Comp b f)), (face_left l b f) by by_dim.
      cbn [NormalForm.nf]. apply cmp_distribute_right; rewrite ?faced, ?nf_dim by (auto; lia); lia.
    + rewrite (face_same l a b), (face_same l (Comp a f) (Comp b f)) by by_dim.
      destruct l; rewrite face_left by by_dim; reflexivity.
    + rewrite (face_left l a b), (face_left l (Comp a f) (Comp b f)), (face_left l a f) by by_dim.
      cbn [NormalForm.nf]. apply cmp_distribute_right; rewrite ?faced, ?nf_dim by (auto; lia); lia.
Qed.

Lemma good_rewrites a b : rewrites a b -> edim a <= d -> typed a -> good a b.
Proof.
  induction 1 as [a|a b c _ IH1 _ IH2|a b _ IH|a b a' b' _ IH1 _ IH2|a b c dims|a b c dims|e c small|e c small
    |c e small|c e small|f a b df pa pb|f a b df pa pb]; intros le t.
  - repeat split; auto. now apply equal_refl.
  - destruct (IH1 le t) as (tb & nb & fb & eb). pose proof (same_dim a b t tb nb) as dims.
    destruct (IH2 ltac:(lia) tb) as (tc & nc & fc & ec). split; [exact tc|]. split; [congruence|]. split.
    + intros pos l. rewrite fb by exact pos. apply fc. lia.
    + eapply equal_trans; eassumption.
  - cbn [NormalForm.edim] in le. destruct (IH ltac:(lia) t) as (tb & nb & _ & eb).
    split; [exact tb|]. split; [cbn; congruence|]. split; [intros _ l; exact nb|now apply equal_one].
  - pose proof t as (ta & tb & _). pose proof le as le'. cbn [NormalForm.edim] in le'.
    apply good_comp; auto; [apply IH1|apply IH2]; auto; lia.
  - pose proof t as ((ta & tb & _) & tc & _). cbn [NormalForm.edim] in le.
    apply good_law; [exact t|now apply typed_assoc; auto; lia|now constructor|].
    intros _ l. apply assoc_faces; auto; lia.
  - pose proof t as (ta & (tb & tc & _) & _). cbn [NormalForm.edim] in le.
    assert (t' : typed (Comp (Comp a b) c)) by (apply typed_assoc; auto; lia).
    assert (faced : forall l, nf (face l (Comp (Comp a b) c)) = nf (face l (Comp a (Comp b c))))
      by (intros l; apply assoc_faces; auto; lia).
    destruct (good_law (Comp (Comp a b) c) (Comp a (Comp b c)) t' t ltac:(now constructor) ltac:(auto)) as (_ & na & _ & ea).
    split; [exact t'|]. split; [now symmetry|]. split; [now symmetry|now apply equal_sym].
  - cbn [NormalForm.edim] in le. apply good_unit_left; auto; lia.
  - cbn [NormalForm.edim] in le. apply good_unit_right; auto; lia.
  - now apply good_whisker_right.
  - now apply good_whisker_left.
  - cbn [NormalForm.edim] in le. apply good_distribute_left; auto; lia.
  - cbn [NormalForm.edim] in le. apply good_distribute_right; auto; lia.
Qed.
End Step.

Lemma every_dimension d :
  (forall x y, edim x < d -> typed x -> typed y -> nf x = nf y ->
    equal x y /\ (1 <= edim x -> forall l, nf (face l x) = nf (face l y))) /\
  (forall e, edim e < d -> typed e -> (1 <= edim e -> forall l, typed (face l e)) /\
    (2 <= edim e -> forall l, nf (face l (face true e)) = nf (face l (face false e)))).
Proof.
  induction d as [|d [below lower]]; [split; intros; lia|]. split.
  - intros x y le tx ty same. pose proof (same_dim x y tx ty same) as dims.
    destruct (same_nf_meet adim x y (typed_composites x tx) (typed_composites y ty) same) as (c & xc & yc).
    destruct (good_rewrites d below lower x c xc ltac:(lia) tx) as (_ & _ & fx & ex).
    destruct (good_rewrites d below lower y c yc ltac:(lia) ty) as (_ & _ & fy & ey).
    split; [eapply equal_trans; [exact ex|now apply equal_sym]|].
    intros pos l. rewrite fx by exact pos. symmetry. apply fy. lia.
  - intros e le. apply (faces_and_globes d below lower). lia.
Qed.

(* ** Typed words with one normal form are equal *)
Theorem equal_of_nf a b : typed a -> typed b -> nf a = nf b -> equal a b.
Proof.
  intros ta tb same. destruct (every_dimension (S (edim a))) as [here _].
  exact (proj1 (here a b (Nat.lt_succ_diag_r _) ta tb same)).
Qed.

Lemma equal_typed a b : equal a b -> typed a /\ typed b.
Proof. induction 1; cbn [typed] in *; tauto. Qed.
Lemma equal_untyped a b : equal a b -> NormalForm.equal adim aface a b.
Proof.
  induction 1 as [| | |a b ta tb step| |a b a' b' ta tb].
  - now apply NormalForm.equal_refl, typed_fits.
  - now apply NormalForm.equal_sym.
  - eapply NormalForm.equal_trans; eassumption.
  - apply NormalForm.equal_law; [now apply typed_fits|now apply typed_fits|exact step].
  - now apply NormalForm.equal_one.
  - apply NormalForm.equal_comp; [now apply typed_fits|now apply typed_fits|assumption|assumption].
Qed.

(* The normal form decides equality of typed words. A chain through words that only
   fit gives nothing more. *)
Theorem equal_iff_nf a b : typed a -> typed b -> (equal a b <-> nf a = nf b).
Proof.
  intros ta tb. split; [|now apply equal_of_nf]. intros eq. apply (nf_equal adim aface). exact aface_dim.
  now apply equal_untyped.
Qed.
Theorem equal_iff_untyped a b : typed a -> typed b -> (equal a b <-> NormalForm.equal adim aface a b).
Proof.
  intros ta tb. split; [apply equal_untyped|]. intros eq. apply equal_of_nf; auto.
  now apply (nf_equal adim aface aface_dim).
Qed.

Theorem faces_of_typed l e : typed e -> 1 <= edim e -> typed (face l e).
Proof.
  intros t pos. destruct (every_dimension (S (edim e))) as [_ here].
  exact (proj1 (here e (Nat.lt_succ_diag_r _) t) pos l).
Qed.

Theorem globular l e : typed e -> 2 <= edim e -> equal (face l (face true e)) (face l (face false e)).
Proof.
  intros t big. assert (faced : forall m, typed (face m e)) by (intros m; apply faces_of_typed; auto; lia).
  assert (dims : forall m, edim (face m e) = pred (edim e)) by (intros m; now apply face_dim).
  apply equal_of_nf; try (apply faces_of_typed; [apply faced|rewrite dims; lia]).
  destruct (every_dimension (S (edim e))) as [_ here].
  exact (proj2 (here e (Nat.lt_succ_diag_r _) t) big l).
Qed.

(* Equal words have equal faces *)
Theorem equal_face l a b : typed a -> typed b -> 1 <= edim a -> equal a b -> equal (face l a) (face l b).
Proof.
  intros ta tb pos eq. apply equal_iff_nf in eq; auto.
  pose proof (same_dim a b ta tb eq) as dims.
  apply equal_of_nf; [now apply faces_of_typed|apply faces_of_typed; auto; lia|].
  destruct (every_dimension (S (edim a))) as [here _].
  exact (proj2 (here a b (Nat.lt_succ_diag_r _) ta tb eq) pos l).
Qed.
End Typed.
