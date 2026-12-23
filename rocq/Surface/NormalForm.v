From Stdlib Require Import Arith.PeanoNat Lia.

(* The normal form (NF′) of words (notes/conservativity-reduction.md §11), and
   the proof that it does not depend on the way a word is written: words that are
   equal by (A), (U) and (D₀) have literally equal normal forms.

   The normal form is computed by a structural recursion, so it needs no
   termination measure, and the proof replaces an analysis of critical pairs.

   Words are expressions over atoms here. An atom is a variable, or a term that
   the laws do not look into, such as a coherence.

   Not proved here: that a word is equal to its normal form, so that two words
   with one normal form are equal. Clause (ii) of the note, which removes
   coherences between equal words, is not treated either. *)
Section NormalForm.
Context {Atom : Type}.
Context (adim : Atom -> nat).

(* The composite of a p-cell and a q-cell is taken along dimension
   min(p, q) − 1. So it is a composite of cells of one dimension, or a whiskering. *)
Inductive expr := Leaf (x : Atom) | One (e : expr) | Comp (a b : expr).

Fixpoint edim e := match e with
  | Leaf x => adim x | One e => S (edim e) | Comp a b => Nat.max (edim a) (edim b) end.

(* ** Normal forms

   A cell of dimension n is a sequence of blocks composed along dimension n − 1.
   A block is an atom, with a 1-cell on each side, or a cell N whiskered by cells
   of one dimension j ≥ 2 on its two sides. A side may be empty. The note has a
   whisker on one side only. That is not a normal form: by (A), a left whisker
   and a right whisker of the same dimension can be put on in either order. *)
Inductive seq := nil | cons (b : block) (s : seq)
with block :=
| At (u : seq) (x : Atom) (v : seq)
| Whisker (j : nat) (l N r : seq).

Scheme seq_mut := Induction for seq Sort Prop
with block_mut := Induction for block Sort Prop.
Combined Scheme seq_block_ind from seq_mut, block_mut.

(* An iterated identity on a point or on a cell that is not an identity *)
Inductive value := Pt (x : Atom) | Word (n : nat) (s : seq) | Unit (v : value).
Fixpoint vdim v := match v with Pt _ => 0 | Word n _ => n | Unit v => S (vdim v) end.

Fixpoint app s t := match s with nil => t | cons b s => cons b (app s t) end.

(* A 1-cell goes to the atoms *)
Fixpoint before u s := match s with nil => nil | cons b s => cons (before_block u b) (before u s) end
with before_block u b := match b with
  | At u' x v => At (app u u') x v
  | Whisker j l N r => Whisker j (before u l) (before u N) (before u r) end.
Fixpoint after u s := match s with nil => nil | cons b s => cons (after_block u b) (after u s) end
with after_block u b := match b with
  | At u' x v => At u' x (app v u)
  | Whisker j l N r => Whisker j (after u l) (after u N) (after u r) end.

(* A whisker of dimension j ≥ 2 joins one of the same dimension that is there *)
Definition left_whisker j a s := match s with
  | cons (Whisker i l N r) nil =>
      if Nat.eqb j i then cons (Whisker j (app a l) N r) nil else cons (Whisker j a s nil) nil
  | _ => cons (Whisker j a s nil) nil end.
Definition right_whisker j a s := match s with
  | cons (Whisker i l N r) nil =>
      if Nat.eqb j i then cons (Whisker j l N (app r a)) nil else cons (Whisker j nil s a) nil
  | _ => cons (Whisker j nil s a) nil end.

Definition join_left p s t := if Nat.eqb p 1 then before s t else left_whisker p s t.
Definition join_right p s t := if Nat.eqb p 1 then after s t else right_whisker p s t.

Definition join p s q t :=
  if Nat.eqb p q then Word p (app s t)
  else if Nat.ltb p q then Word q (join_left p s t) else Word p (join_right q t s).

(* The composite of values. Below, a is not an identity. *)
Fixpoint cmp_word a b := match b with
  | Unit e => if Nat.leb (vdim b) (vdim a) then a else Unit (cmp_word a e)
  | Word q t => match a with Word p s => join p s q t | _ => a end
  | Pt _ => a end.
Fixpoint cmp a b := match a with
  | Unit e => if Nat.leb (vdim a) (vdim b) then b else Unit (cmp e b)
  | _ => cmp_word a b end.

Definition leaf x := match adim x with 0 => Pt x | S n => Word (S n) (cons (At nil x nil) nil) end.
Fixpoint nf e := match e with
  | Leaf x => leaf x | One e => Unit (nf e) | Comp a b => cmp (nf a) (nf b) end.

(* ** Sequences *)
Lemma app_nil s : app s nil = s.
Proof. induction s; cbn; congruence. Qed.
Lemma app_assoc s t u : app (app s t) u = app s (app t u).
Proof. induction s; cbn; congruence. Qed.

Lemma before_app u s t : before u (app s t) = app (before u s) (before u t).
Proof. induction s; cbn; congruence. Qed.
Lemma after_app u s t : after u (app s t) = app (after u s) (after u t).
Proof. induction s; cbn; congruence. Qed.

Lemma before_before u v :
  (forall s, before u (before v s) = before (app u v) s) /\
  (forall b, before_block u (before_block v b) = before_block (app u v) b).
Proof. apply seq_block_ind; cbn; intros; rewrite ?app_assoc; congruence. Qed.
Lemma after_after u v :
  (forall s, after u (after v s) = after (app v u) s) /\
  (forall b, after_block u (after_block v b) = after_block (app v u) b).
Proof. apply seq_block_ind; cbn; intros; rewrite ?app_assoc; congruence. Qed.
Lemma before_after u v :
  (forall s, before u (after v s) = after v (before u s)) /\
  (forall b, before_block u (after_block v b) = after_block v (before_block u b)).
Proof. apply seq_block_ind; cbn; intros; congruence. Qed.

Ltac blocks s := destruct s as [|[? ? ?|? ? ? ?] [|? ?]]; cbn;
  repeat match goal with |- context [Nat.eqb ?i ?j] => destruct (Nat.eqb_spec i j); subst; cbn end;
  rewrite ?Nat.eqb_refl, ?app_nil, ?app_assoc; try congruence.

Lemma join_left_twice p a b t : join_left p a (join_left p b t) = join_left p (app a b) t.
Proof.
  unfold join_left. destruct (Nat.eqb p 1); [apply before_before|]. unfold left_whisker. blocks t.
Qed.
Lemma join_right_twice p a b t : join_right p a (join_right p b t) = join_right p (app b a) t.
Proof.
  unfold join_right. destruct (Nat.eqb p 1); [apply after_after|]. unfold right_whisker. blocks t.
Qed.
Lemma join_left_right p a b t : join_left p a (join_right p b t) = join_right p b (join_left p a t).
Proof.
  unfold join_left, join_right. destruct (Nat.eqb p 1); [apply before_after|].
  unfold left_whisker, right_whisker. blocks t.
Qed.

Lemma before_whisker u p a t : before u (left_whisker p a t) = left_whisker p (before u a) (before u t).
Proof. unfold left_whisker. blocks t; now rewrite ?before_app. Qed.
Lemma before_right_whisker u p a t : before u (right_whisker p a t) = right_whisker p (before u a) (before u t).
Proof. unfold right_whisker. blocks t; now rewrite ?before_app. Qed.
Lemma after_whisker u p a t : after u (left_whisker p a t) = left_whisker p (after u a) (after u t).
Proof. unfold left_whisker. blocks t; now rewrite ?after_app. Qed.
Lemma after_right_whisker u p a t : after u (right_whisker p a t) = right_whisker p (after u a) (after u t).
Proof. unfold right_whisker. blocks t; now rewrite ?after_app. Qed.

(* ** The laws for values *)
Lemma cmp_left_small e b : vdim (Unit e) <= vdim b -> cmp (Unit e) b = b.
Proof. intros le. cbn [cmp]. now rewrite (proj2 (Nat.leb_le _ _) le). Qed.
Lemma cmp_left_big e b : vdim b <= vdim e -> cmp (Unit e) b = Unit (cmp e b).
Proof. intros le. cbn [cmp vdim]. destruct (Nat.leb_spec (S (vdim e)) (vdim b)); [lia|reflexivity]. Qed.
Lemma cmp_word_small p s e : vdim (Unit e) <= p -> cmp (Word p s) (Unit e) = Word p s.
Proof. intros le. cbn [cmp cmp_word vdim] in *. now rewrite (proj2 (Nat.leb_le _ _) le). Qed.
Lemma cmp_right_big a e : 1 <= vdim a -> vdim a <= vdim e -> cmp a (Unit e) = Unit (cmp a e).
Proof.
  intros pos le. destruct a as [x|p s|a].
  - cbn in pos. lia.
  - cbn [cmp cmp_word vdim]. destruct (Nat.leb_spec (S (vdim e)) p); [cbn in le; lia|reflexivity].
  - rewrite !cmp_left_small by (cbn [vdim] in *; lia). reflexivity.
Qed.

Lemma vdim_join p s q t : vdim (join p s q t) = Nat.max p q.
Proof. unfold join. destruct (Nat.eqb_spec p q); [cbn; lia|]. destruct (Nat.ltb_spec p q); cbn; lia. Qed.

Lemma vdim_cmp a b : 1 <= vdim a -> 1 <= vdim b -> vdim (cmp a b) = Nat.max (vdim a) (vdim b).
Proof.
  revert b. induction a as [x|p s|a IHa]; intros b pa pb; [cbn in pa; lia| |].
  - induction b as [y|q t|b IHb]; [cbn in pb; lia|apply vdim_join|].
    destruct (Nat.le_gt_cases (vdim (Unit b)) p).
    + rewrite cmp_word_small by assumption. cbn [vdim] in *. lia.
    + rewrite cmp_right_big by (cbn [vdim] in *; lia). cbn [vdim] in *. rewrite IHb by lia. lia.
  - destruct (Nat.le_gt_cases (vdim (Unit a)) (vdim b)).
    + rewrite cmp_left_small by assumption. lia.
    + cbn [vdim] in *. rewrite cmp_left_big by lia. cbn [vdim]. rewrite IHa by lia. lia.
Qed.

(* Three cells that are composed along one dimension m − 1 *)
Definition along m a b c := 1 <= m /\ m <= a /\ m <= b /\ m <= c /\
  (a = m /\ b = m \/ a = m /\ c = m \/ b = m /\ c = m).

Ltac decide_dims := repeat match goal with
  | |- context [Nat.eqb ?i ?j] => destruct (Nat.eqb_spec i j); try lia
  | |- context [Nat.ltb ?i ?j] => destruct (Nat.ltb_spec i j); try lia
  end.

Lemma join_assoc m p s q t r u : along m p q r ->
  cmp (join p s q t) (Word r u) = cmp (Word p s) (join q t r u).
Proof.
  unfold along. intros dims. unfold join at 1 2. decide_dims; cbn [cmp cmp_word]; unfold join; decide_dims;
    subst; f_equal; try lia;
    first [apply app_assoc | symmetry; apply join_left_twice | apply join_right_twice
          | replace p with m by lia; replace r with m by lia; symmetry; apply join_left_right].
Qed.

Lemma cmp_words_small p s q t e : vdim (Unit e) <= Nat.max p q ->
  cmp (cmp (Word p s) (Word q t)) (Unit e) = cmp (Word p s) (Word q t).
Proof.
  intros le. rewrite <- (vdim_join p s q t) in le. cbn [cmp cmp_word]. revert le. unfold join.
  destruct (Nat.eqb p q); [apply cmp_word_small|]. destruct (Nat.ltb p q); apply cmp_word_small.
Qed.

(* Remove the units from composites, with all dimensions known *)
Ltac dims := cbn [vdim] in *; rewrite ?vdim_cmp by (cbn [vdim]; lia); cbn [vdim]; lia.
Ltac units := repeat first
  [ rewrite cmp_left_small by dims | rewrite cmp_left_big by dims
  | rewrite cmp_word_small by dims | rewrite cmp_words_small by dims
  | rewrite cmp_right_big by dims ].

Lemma cmp_assoc m a b c : along m (vdim a) (vdim b) (vdim c) -> cmp (cmp a b) c = cmp a (cmp b c).
Proof.
  remember (vdim a + vdim b + vdim c) as n eqn:size. revert a b c size.
  induction n as [n IH] using (well_founded_induction Nat.lt_wf_0). intros a b c size dims.
  pose proof dims as (one & da & db & dc & two).
  assert (step : forall a' b' c', vdim a' + vdim b' + vdim c' < n ->
    along m (vdim a') (vdim b') (vdim c') -> cmp (cmp a' b') c' = cmp a' (cmp b' c')).
  { intros a' b' c' less ok. exact (IH _ less a' b' c' eq_refl ok). }
  clear IH. unfold along in step.
  destruct (Nat.eq_dec (vdim a) m) as [ea|na].
  destruct (Nat.eq_dec (vdim b) m) as [eb|nb].
  destruct (Nat.eq_dec (vdim c) m) as [ec|nc].
  - destruct a as [x|p s|a], b as [y|q t|b], c as [z|r u|c]; try (cbn [vdim] in *; lia);
      units; try reflexivity. now apply (join_assoc m).
  - destruct c as [z|r u|c]; [cbn [vdim] in *; lia| |].
    + destruct a as [x|p s|a], b as [y|q t|b]; try (cbn [vdim] in *; lia);
        units; try reflexivity. now apply (join_assoc m).
    + cbn [vdim] in *. rewrite (cmp_right_big (cmp a b)), (cmp_right_big b), (cmp_right_big a)
        by dims. f_equal. apply step; lia.
  - destruct b as [y|q t|b]; [cbn [vdim] in *; lia| |].
    + destruct a as [x|p s|a], c as [z|r u|c]; try (cbn [vdim] in *; lia);
        units; try reflexivity. now apply (join_assoc m).
    + cbn [vdim] in *. rewrite (cmp_right_big a), (cmp_left_big (cmp a b)), (cmp_left_big b), (cmp_right_big a)
        by dims. f_equal. apply step; lia.
  - destruct a as [x|p s|a]; [cbn [vdim] in *; lia| |].
    + destruct b as [y|q t|b], c as [z|r u|c]; try (cbn [vdim] in *; lia);
        units; try reflexivity. now apply (join_assoc m).
    + cbn [vdim] in *. rewrite (cmp_left_big a b), (cmp_left_big (cmp a b)), (cmp_left_big a)
        by dims. f_equal. apply step; lia.
Qed.

Lemma cmp_distribute_left f a b : vdim f = 1 -> 2 <= vdim a -> 2 <= vdim b ->
  cmp f (cmp a b) = cmp (cmp f a) (cmp f b).
Proof.
  intros df. revert b. induction a as [x|p s|a IHa]; intros b da db; [cbn in da; lia| |].
  - induction b as [y|q t|b IHb]; [cbn in db; lia| |].
    + destruct f as [z|k u|f]; [discriminate| |cbn [vdim] in *; units; reflexivity].
      cbn in df, da, db. subst k. cbn [cmp cmp_word]. unfold join, join_left, join_right.
      decide_dims; cbn [cmp cmp_word]; unfold join, join_left, join_right; decide_dims; f_equal;
        first [apply before_app|apply before_whisker|apply before_right_whisker].
    + destruct (Nat.le_gt_cases (vdim (Unit b)) p) as [small|big].
      * destruct f as [z|k u|f]; [discriminate| |cbn [vdim] in *; units; reflexivity].
        cbn in df. subst k. rewrite cmp_word_small by assumption.
        rewrite (cmp_right_big _ b) by (cbn [vdim] in *; lia). cbn [vdim] in *.
        now rewrite cmp_words_small by dims.
      * cbn [vdim] in *. rewrite (cmp_right_big (Word p s) b), (cmp_right_big f b) by (cbn [vdim]; lia).
        rewrite !cmp_right_big by dims.
        f_equal. apply IHb. lia.
  - cbn [vdim] in *. rewrite (cmp_right_big f a) by lia.
    destruct (Nat.le_gt_cases (S (vdim a)) (vdim b)).
    + rewrite !cmp_left_small by dims. reflexivity.
    + rewrite !cmp_left_big by dims.
      rewrite cmp_right_big by dims. f_equal.
      destruct (Nat.eq_dec (vdim a) 1) as [low|]; [lia|]. apply IHa; lia.
Qed.

Lemma cmp_distribute_right f a b : vdim f = 1 -> 2 <= vdim a -> 2 <= vdim b ->
  cmp (cmp a b) f = cmp (cmp a f) (cmp b f).
Proof.
  intros df. revert b. induction a as [x|p s|a IHa]; intros b da db; [cbn in da; lia| |].
  - induction b as [y|q t|b IHb]; [cbn in db; lia| |].
    + destruct f as [z|k u|f]; [discriminate| |cbn [vdim] in *; units; reflexivity].
      cbn in df, da, db. subst k. cbn [cmp cmp_word]. unfold join, join_left, join_right.
      decide_dims; cbn [cmp cmp_word]; unfold join, join_left, join_right; decide_dims; f_equal;
        first [apply after_app|apply after_whisker|apply after_right_whisker].
    + destruct (Nat.le_gt_cases (vdim (Unit b)) p) as [small|big].
      * rewrite cmp_word_small by assumption. cbn [vdim] in *.
        rewrite (cmp_left_big b) by lia.
        destruct f as [z|k u|f]; [discriminate|now rewrite cmp_words_small by dims|].
        rewrite (cmp_word_small p s f) by dims. now rewrite cmp_word_small by dims.
      * cbn [vdim] in *. rewrite (cmp_right_big (Word p s) b), !cmp_left_big by dims.
        rewrite cmp_right_big by dims. f_equal. apply IHb. lia.
  - cbn [vdim] in *. rewrite (cmp_left_big a f) by lia.
    destruct (Nat.le_gt_cases (S (vdim a)) (vdim b)).
    + rewrite !cmp_left_small by dims. reflexivity.
    + rewrite !cmp_left_big by dims. f_equal. apply IHa; lia.
Qed.

(* ** The laws for words

   A face of a word, in a signature that gives the faces of the atoms *)
Context (aface : bool -> Atom -> expr).
Fixpoint face last e := match e with
  | Leaf x => aface last x
  | One e => e
  | Comp a b =>
      if Nat.eqb (edim a) (edim b) then if last then face last b else face last a
      else if Nat.ltb (edim a) (edim b) then Comp a (face last b) else Comp (face last a) b
  end.
Fixpoint faces last n e := match n with 0 => e | S n => faces last n (face last e) end.

(* The part of typing that the proof needs: composites have factors of dimension
   ≥ 1, and two factors of one dimension have faces with the same normal form.
   Typing in T implies this, because there the boundaries of the factors agree
   literally. That implication is argued on paper only: words are not connected
   to the raw terms of Words.v here. *)
Fixpoint fits e := match e with
  | Leaf _ => True
  | One e => fits e
  | Comp a b => fits a /\ fits b /\ 1 <= edim a /\ 1 <= edim b /\
      (edim a = edim b -> nf (face true a) = nf (face false b)) end.

(* a ∗ b and b ∗ c along one dimension *)
Definition three a b c := exists m, along m (edim a) (edim b) (edim c).

Inductive law : expr -> expr -> Prop :=
| assoc a b c : three a b c -> law (Comp (Comp a b) c) (Comp a (Comp b c))
| unit_left n c : S n <= edim c -> (forall i, i <= n -> fits (faces false i c)) ->
    law (Comp (One (faces false (S n) c)) c) c
| unit_right n c : S n <= edim c -> (forall i, i <= n -> fits (faces true i c)) ->
    law (Comp c (One (faces true (S n) c))) c
| whisker_right c d : edim d <= edim c -> law (Comp (One c) d) (One (Comp c d))
| whisker_left c d : edim c <= edim d -> law (Comp c (One d)) (One (Comp c d))
| distribute_left f a b : edim f = 1 -> 2 <= edim a -> 2 <= edim b ->
    law (Comp f (Comp a b)) (Comp (Comp f a) (Comp f b))
| distribute_right f a b : edim f = 1 -> 2 <= edim a -> 2 <= edim b ->
    law (Comp (Comp a b) f) (Comp (Comp a f) (Comp b f)).

(* Equality of words: every word in a chain fits *)
Inductive equal : expr -> expr -> Prop :=
| equal_refl a : fits a -> equal a a
| equal_sym a b : equal a b -> equal b a
| equal_trans a b c : equal a b -> equal b c -> equal a c
| equal_law a b : fits a -> fits b -> law a b -> equal a b
| equal_one a b : equal a b -> equal (One a) (One b)
| equal_comp a b a' b' : fits (Comp a b) -> fits (Comp a' b') ->
    equal a a' -> equal b b' -> equal (Comp a b) (Comp a' b').

Lemma vdim_leaf x : vdim (leaf x) = adim x.
Proof. unfold leaf. now destruct (adim x). Qed.
Lemma vdim_nf e : fits e -> vdim (nf e) = edim e.
Proof.
  induction e as [x|e IH|a IHa b IHb]; cbn; [intros _; apply vdim_leaf|intros ok; now rewrite IH|].
  intros (oka & okb & pa & pb & _). specialize (IHa oka). specialize (IHb okb).
  rewrite vdim_cmp; lia.
Qed.

Lemma cmp_words p s q t : exists n u, cmp (Word p s) (Word q t) = Word n u.
Proof. cbn [cmp cmp_word]. unfold join. destruct (Nat.eqb p q); [eauto|]. destruct (Nat.ltb p q); eauto. Qed.

(* A word whose normal form is an identity has faces with the right normal form.
   This is what makes the two unit laws agree on 1 ∗ 1. *)
Lemma face_unit last e v : fits e -> nf e = Unit v -> nf (face last e) = v.
Proof.
  revert last v. induction e as [x|e IH|a IHa b IHb]; intros last v ok here.
  - cbn in here. unfold leaf in here. now destruct (adim x).
  - now injection here.
  - destruct ok as (oka & okb & pa & pb & meet). cbn [nf] in here.
    pose proof (vdim_nf a oka) as da. pose proof (vdim_nf b okb) as db. cbn [face].
    destruct (nf a) as [x|p s|e] eqn:na; [cbn in da; lia| |].
    + destruct (nf b) as [y|q t|e'] eqn:nb; [cbn in db; lia| |].
      * destruct (cmp_words p s q t) as (n & u & eq). congruence.
      * destruct (Nat.le_gt_cases (vdim (Unit e')) p) as [small|big]; [rewrite cmp_word_small in here by assumption; discriminate|].
        cbn [vdim] in *. rewrite cmp_right_big in here by dims. injection here as <-.
        destruct (Nat.eqb_spec (edim a) (edim b)); [lia|]. destruct (Nat.ltb_spec (edim a) (edim b)); [|lia].
        cbn [nf]. now rewrite na, (IHb last e' okb eq_refl).
    + destruct (Nat.le_gt_cases (vdim (Unit e)) (vdim (nf b))) as [small|big].
      * rewrite cmp_left_small in here by assumption. pose proof (fun last => IHb last v okb here) as end_b. cbn [vdim] in *.
        destruct (Nat.eqb_spec (edim a) (edim b)) as [same|other].
        -- destruct last; [apply end_b|]. rewrite (IHa false e oka eq_refl).
           now rewrite <- (IHa true e oka eq_refl), (meet same), end_b.
        -- destruct (Nat.ltb_spec (edim a) (edim b)); [|lia]. cbn [nf]. rewrite na, end_b.
           apply cmp_left_small. rewrite here in db. cbn [vdim] in *. lia.
      * cbn [vdim] in *. rewrite cmp_left_big in here by lia. injection here as <-.
        destruct (Nat.eqb_spec (edim a) (edim b)); [lia|]. destruct (Nat.ltb_spec (edim a) (edim b)); [lia|].
        cbn [nf]. now rewrite (IHa last e oka eq_refl).
Qed.

Hypothesis aface_dim : forall last x, edim (aface last x) = pred (adim x).

Lemma edim_face last e : fits e -> edim (face last e) = pred (edim e).
Proof.
  revert last. induction e as [x|e IH|a IHa b IHb]; intros last ok; cbn [face edim]; [apply aface_dim|reflexivity|].
  destruct ok as (oka & okb & pa & pb & _). specialize (IHa last oka). specialize (IHb last okb).
  destruct (Nat.eqb_spec (edim a) (edim b)); [destruct last; lia|].
  destruct (Nat.ltb_spec (edim a) (edim b)); cbn [edim]; lia.
Qed.

Lemma edim_faces last n e : (forall i, i < n -> fits (faces last i e)) -> edim (faces last n e) = edim e - n.
Proof.
  revert e. induction n as [|n IH]; intros e all; cbn [faces]; [lia|].
  rewrite IH by (intros i below; exact (all (S i) ltac:(lia))).
  rewrite edim_face by exact (all 0 ltac:(lia)). lia.
Qed.

Lemma cmp_target n c : S n <= edim c -> (forall i, i <= n -> fits (faces true i c)) -> fits (faces true (S n) c) ->
  cmp (nf c) (Unit (nf (faces true (S n) c))) = nf c.
Proof.
  revert c. induction n as [|n IH]; intros c le ok last.
  - specialize (ok 0 (le_n 0)). cbn [faces] in *. pose proof (vdim_nf c ok) as dc.
    pose proof (vdim_nf _ last) as df. rewrite (edim_face true c ok) in df.
    destruct (nf c) as [x|p s|v] eqn:nc; [cbn in dc; lia|apply cmp_word_small; cbn [vdim] in *; lia|].
    rewrite (face_unit true c v ok nc). apply cmp_left_small. reflexivity.
  - pose proof (ok 0 ltac:(lia)) as okc. cbn [faces] in okc.
    assert (rest : forall i, i <= n -> fits (faces true i (face true c)))
      by (intros i below; exact (ok (S i) ltac:(lia))).
    assert (le' : S n <= edim (face true c)) by (rewrite edim_face by exact okc; lia).
    specialize (IH (face true c) le' rest last).
    pose proof (vdim_nf c okc) as dc. pose proof (vdim_nf _ last) as df.
    rewrite edim_faces in df by (intros i below; apply ok; lia).
    change (faces true (S (S n)) c) with (faces true (S n) (face true c)) in *.
    destruct (nf c) as [x|p s|v] eqn:nc; [cbn in dc; lia|apply cmp_word_small; cbn [vdim] in *; lia|].
    rewrite (face_unit true c v okc nc) in IH. cbn [vdim] in dc.
    rewrite cmp_left_big by (cbn [vdim]; lia). now rewrite IH.
Qed.
Lemma equal_fits a b : equal a b -> fits a /\ fits b.
Proof. induction 1; tauto. Qed.

(* ** The normal form does not depend on the way a word is written *)
Theorem nf_law a b : fits a -> fits b -> law a b -> nf a = nf b.
Proof.
  intros oka okb l. destruct l as [a b c (m & dims)|n c le ok|n c le ok|c d le|c d le|f a b df da db|f a b df da db];
    cbn [nf fits] in *.
  - destruct oka as ((? & ? & _) & ? & _). apply (cmp_assoc m). now rewrite !vdim_nf.
  - destruct oka as (okf & _ & _ & _). apply cmp_left_small. cbn [vdim]. rewrite !vdim_nf by assumption.
    rewrite edim_faces by (intros i below; apply ok; lia). lia.
  - now apply cmp_target.
  - destruct oka as (? & ? & _). apply cmp_left_big. now rewrite !vdim_nf.
  - destruct oka as (? & ? & ? & _). apply cmp_right_big; now rewrite !vdim_nf.
  - destruct oka as (? & (? & ? & _) & _). apply cmp_distribute_left; now rewrite vdim_nf.
  - destruct oka as ((? & ? & _) & ? & _). apply cmp_distribute_right; now rewrite vdim_nf.
Qed.

Theorem nf_equal a b : equal a b -> nf a = nf b.
Proof. induction 1; cbn; try congruence. now apply nf_law. Qed.
End NormalForm.
