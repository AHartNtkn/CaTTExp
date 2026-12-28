(* Lexicographic order on generator labels, reversed after an odd prefix. *)
From CaTTExp.Kernel Require Import Coherence.
Import ListNotations.

Fixpoint label_weight (D : look) (word : list nat) : nat :=
  match word with [] => 0 | c :: word => levels (D c) + label_weight D word end.

Fixpoint signed_lex (D : look) (position : nat -> nat) (negative : bool)
    (xs ys : list nat) : Prop :=
  match xs, ys with
  | x :: xs, y :: ys =>
      (if negative then position y < position x else position x < position y) \/
      (x = y /\ signed_lex D position (xorb negative (Nat.odd (levels (D x)))) xs ys)
  | _, _ => False
  end.

Lemma signed_lex_irrefl D position negative word :
  ~ signed_lex D position negative word word.
Proof.
  revert negative. induction word as [|c word IH]; intros negative; cbn [signed_lex].
  - tauto.
  - intros [head|[_ tail]].
    + destruct negative; lia.
    + now apply (IH _) in tail.
Qed.

Lemma signed_lex_trans D position negative a b c :
  signed_lex D position negative a b -> signed_lex D position negative b c ->
  signed_lex D position negative a c.
Proof.
  revert negative b c.
  induction a as [|x a IH]; intros negative [|y b] [|z c]; cbn [signed_lex]; try tauto.
  intros [xy|[-> rest_xy]] [yz|[<- rest_yz]].
  - left. destruct negative; lia.
  - now left.
  - now left.
  - right. split; [reflexivity|exact (IH _ _ _ rest_xy rest_yz)].
Qed.

Lemma signed_lex_dec D position negative a b :
  signed_lex D position negative a b \/ ~ signed_lex D position negative a b.
Proof.
  revert negative b. induction a as [|x a IH]; intros negative [|y b]; cbn [signed_lex]; try tauto.
  assert (head :
    (if negative then position y < position x else position x < position y) \/
    ~ (if negative then position y < position x else position x < position y)).
  { destruct negative; destruct (Nat.lt_ge_cases (position y) (position x)),
      (Nat.lt_ge_cases (position x) (position y)); lia. }
  destruct head as [head|head]; [tauto|].
  destruct (Nat.eq_dec x y) as [same|different]; [subst y|tauto].
  specialize (IH (xorb negative (Nat.odd (levels (D x)))) b). tauto.
Qed.

Lemma signed_lex_reverse D position negative a b :
  signed_lex D position negative a b <-> signed_lex D position (negb negative) b a.
Proof.
  revert negative b. induction a as [|x a IH]; intros negative [|y b]; cbn [signed_lex]; try tauto.
  assert (same_head :
    (if negative then position y < position x else position x < position y) <->
    (if negb negative then position x < position y else position y < position x))
    by (destruct negative; reflexivity).
  rewrite same_head. split; intros [head|[same tail]]; try now left.
  - subst y. right. split; [reflexivity|].
    rewrite <- negb_xorb_l. now apply IH.
  - subst y. right. split; [reflexivity|].
    apply IH. now rewrite negb_xorb_l.
Qed.

Lemma signed_lex_suffix D position negative a b suffix :
  signed_lex D position negative a b ->
  signed_lex D position negative (a ++ suffix) (b ++ suffix).
Proof.
  revert negative b. induction a as [|x a IH]; intros negative [|y b]; cbn [signed_lex app]; try tauto.
  intros [head|[-> tail]]; [now left|]. right. split; [reflexivity|now apply IH].
Qed.

Lemma signed_lex_prefix D position negative prefix a b :
  signed_lex D position (xorb negative (Nat.odd (label_weight D prefix))) a b ->
  signed_lex D position negative (prefix ++ a) (prefix ++ b).
Proof.
  revert negative. induction prefix as [|x prefix IH]; intros negative; cbn [label_weight app signed_lex].
  - now rewrite xorb_false_r.
  - rewrite Nat.odd_add, <- xorb_assoc_reverse. intros compared.
    right. split; [reflexivity|now apply IH].
Qed.

Definition label_append (c : nat) (chunks : list (list nat)) (gap : nat) : list nat :=
  concat (firstn gap chunks) ++ c :: concat (skipn gap chunks).

Definition canonical_gap (D : look) (gap : option (list tm * tm) -> nat) c :=
  gap (base_of (view (D c))).

Fixpoint generator_word (D : look) (gap : option (list tm * tm) -> nat) (G : gcell) : list nat :=
  match G with
  | GE _ => []
  | GN c Gs => label_append c (map (generator_word D gap) Gs) (canonical_gap D gap c)
  end.

Lemma label_weight_app D a b :
  label_weight D (a ++ b) = label_weight D a + label_weight D b.
Proof. induction a; cbn [app label_weight]; lia. Qed.

Lemma label_append_weight D c chunks h :
  label_weight D (label_append c chunks h) = levels (D c) + label_weight D (concat chunks).
Proof.
  unfold label_append. rewrite label_weight_app. cbn [label_weight].
  pose proof (f_equal (@concat nat) (firstn_skipn h chunks)) as combined.
  rewrite concat_app in combined.
  rewrite <- combined, label_weight_app. lia.
Qed.

Lemma generator_word_degree D gap G :
  label_weight D (generator_word D gap G) = degree D G.
Proof.
  revert G. fix weight 1. intros [X|c Gs]; cbn [generator_word degree label_weight]; [reflexivity|].
  rewrite label_append_weight. f_equal.
  induction Gs as [|G Gs IH]; cbn [concat map fold_right label_weight]; [reflexivity|].
  now rewrite label_weight_app, (weight G), IH.
Qed.

Lemma generator_words_degree D gap Gs :
  label_weight D (concat (map (generator_word D gap) Gs)) = sum (degree D) Gs.
Proof.
  induction Gs as [|G Gs IH]; cbn [concat map sum fold_right label_weight]; [reflexivity|].
  now rewrite label_weight_app, generator_word_degree, IH.
Qed.

Lemma label_append_before c pre child post h :
  length pre < h ->
  label_append c (pre ++ child :: post) h =
    concat pre ++ child ++ label_append c post (h - S (length pre)).
Proof.
  intros before. unfold label_append.
  rewrite firstn_app, skipn_app, firstn_all2, skipn_all2 by lia.
  replace (h - length pre) with (S (h - S (length pre))) by lia.
  cbn [firstn skipn]. rewrite concat_app. cbn [concat app]. now rewrite <- !app_assoc.
Qed.

Lemma label_append_after c pre child post h :
  h <= length pre ->
  label_append c (pre ++ child :: post) h =
    label_append c pre h ++ child ++ concat post.
Proof.
  intros after. unfold label_append.
  rewrite firstn_app, skipn_app.
  replace (h - length pre) with 0 by lia.
  cbn [firstn skipn concat]. now rewrite app_nil_r, concat_app, <- !app_assoc.
Qed.
