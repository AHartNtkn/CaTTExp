(* Pointwise relabelling and component projection preserve multiplicities. *)
From Stdlib Require Import Bool.Bool Lists.List Sorting.Permutation.
Import ListNotations.

Lemma related_chain_preimage {A B} (R : A -> B -> Prop) ys :
  Forall (fun y => exists x, R x y) ys -> exists xs, Forall2 R xs ys.
Proof.
  induction 1 as [|y ys [x related] _ [xs tail]].
  - exists []. constructor.
  - exists (x :: xs). now constructor.
Qed.

Lemma related_chain_member_right {A B} (R : A -> B -> Prop) xs ys y :
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  induction 1 as [|x b xs ys head tail IH]; cbn [In]; [contradiction|].
  intros [<-|inside].
  - exists x. now split; [left|].
  - destruct (IH inside) as (a & occurs & related). exists a. now split; [right|].
Qed.

Local Lemma related_chain_right_unique {A B} (R : A -> B -> Prop)
    (functional : forall x y y', R x y -> R x y' -> y = y') xs ys zs :
  Forall2 R xs ys -> Forall2 R xs zs -> ys = zs.
Proof.
  intros matches. revert zs.
  induction matches as [|x y xs ys related tail IH]; intros zs other.
  - now inversion other.
  - inversion other as [|? z ? zs' linked rest]; subst.
    f_equal; [eapply functional; eassumption|now apply IH].
Qed.

Local Lemma related_chain_permutation {A B} (R : A -> B -> Prop)
    (functional : forall x y y', R x y -> R x y' -> y = y') xs xs' ys ys' :
  Forall2 R xs ys -> Forall2 R xs' ys' -> Permutation xs xs' -> Permutation ys ys'.
Proof.
  intros source target same.
  destruct (Permutation_Forall2 same source) as (zs & permuted & related).
  assert (zs = ys') by (eapply related_chain_right_unique; eassumption).
  now subst zs.
Qed.

Lemma related_chain_permutation_iff {A B} (R : A -> B -> Prop)
    (left_unique : forall x x' y, R x y -> R x' y -> x = x')
    (right_unique : forall x y y', R x y -> R x y' -> y = y') xs xs' ys ys' :
  Forall2 R xs ys -> Forall2 R xs' ys' -> (Permutation xs xs' <-> Permutation ys ys').
Proof.
  intros source target. split.
  - now apply (related_chain_permutation R right_unique).
  - apply (related_chain_permutation (fun y x => R x y)).
    + intros y x x'. apply left_unique.
    + now apply Forall2_flip.
    + now apply Forall2_flip.
Qed.

Lemma partition_related_chain {C A B} (R : C -> A -> B -> Prop)
    (decide : forall c d : C, {c = d} + {c <> d}) fixed zs :
  Forall (fun z => exists c a, R c a z) zs ->
  exists xs kept other, Forall2 (R fixed) xs kept /\
    Forall (fun z => exists c a, c <> fixed /\ R c a z) other /\
    Permutation zs (kept ++ other).
Proof.
  induction 1 as [|z zs (c & a & related) _ (xs & kept & other & inside & outside & permuted)].
  - exists [], [], []. repeat constructor.
  - destruct (decide c fixed) as [->|different].
    + exists (a :: xs), (z :: kept), other. split; [now constructor|]. split; [exact outside|now constructor].
    + exists xs, kept, (z :: other). split; [exact inside|]. split.
      * constructor; [now exists c, a|exact outside].
      * apply Permutation_cons_app. exact permuted.
Qed.

Lemma permutation_filter {A} (f : A -> bool) xs ys :
  Permutation xs ys -> Permutation (filter f xs) (filter f ys).
Proof.
  induction 1; cbn [filter].
  - constructor.
  - destruct (f x); auto.
  - destruct (f x), (f y); try reflexivity. apply perm_swap.
  - now transitivity (filter f l').
Qed.

Local Lemma filter_keep_all {A} (f : A -> bool) xs :
  (forall a, In a xs -> f a = true) -> filter f xs = xs.
Proof.
  induction xs as [|a xs IH]; intro keep; [reflexivity|].
  cbn [filter]. rewrite keep by now left.
  rewrite IH; [reflexivity|intros b inside; apply keep; now right].
Qed.

Local Lemma filter_drop_all {A} (f : A -> bool) xs :
  (forall a, In a xs -> f a = false) -> filter f xs = [].
Proof.
  induction xs as [|a xs IH]; intro drop; [reflexivity|].
  cbn [filter]. rewrite drop by now left.
  apply IH. intros b inside. apply drop. now right.
Qed.

(* Project the permutation using the finite support of the two retained
   lists. No global decision procedure for component membership is needed. *)
Lemma permutation_disjoint_parts {A} (eq_dec : forall x y : A, {x = y} + {x <> y})
    (lx rx ly ry : list A) :
  (forall a, In a (lx ++ ly) -> ~ In a (rx ++ ry)) ->
  Permutation (lx ++ rx) (ly ++ ry) ->
  Permutation lx ly /\ Permutation rx ry.
Proof.
  intros separate together.
  set (kept := fun a => if in_dec eq_dec a (lx ++ ly) then true else false).
  assert (chosen : forall a, In a (lx ++ ly) -> kept a = true).
  { intros a present. unfold kept. now destruct (in_dec eq_dec a (lx ++ ly)). }
  assert (discarded : forall a, In a (rx ++ ry) -> kept a = false).
  { intros a present. unfold kept.
    destruct (in_dec eq_dec a (lx ++ ly)) as [inside|absent]; [contradiction (separate a inside present)|reflexivity]. }
  assert (projected : Permutation (filter kept (lx ++ rx)) (filter kept (ly ++ ry)))
    by now apply permutation_filter.
  rewrite !filter_app, (filter_keep_all kept lx), (filter_keep_all kept ly),
    (filter_drop_all kept rx), (filter_drop_all kept ry), !app_nil_r in projected;
    try (intros; apply chosen, in_or_app; auto);
    try (intros; apply discarded, in_or_app; auto).
  split; [exact projected|].
  apply (Permutation_app_inv_l lx).
  etransitivity; [exact together|].
  apply Permutation_app_tail. now symmetry.
Qed.

Lemma related_chain_permute_right {A B} (R : A -> B -> Prop) xs ys ys' :
  Forall2 R xs ys -> Permutation ys ys' ->
  exists xs', Permutation xs xs' /\ Forall2 R xs' ys'.
Proof.
  intros related same. apply Forall2_flip in related.
  destruct (Permutation_Forall2 same related) as (xs' & permuted & aligned).
  exists xs'. split; [exact permuted|now apply Forall2_flip in aligned].
Qed.
