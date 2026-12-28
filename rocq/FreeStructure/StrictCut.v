From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import Syntax GraySupport StrictCell StrictComplex StrictOrder.
Import ListNotations.

Section OrderedCut.
Context (K : complex) (lt : tuple -> tuple -> Prop).
Context (lt_dec : forall x y, {lt x y} + {~ lt x y}).
Hypothesis trans : forall x y z, lt x y -> lt y z -> lt x z.
Hypothesis irrefl : forall x, ~ lt x x.
Hypothesis earlier_negative : forall x a, In a (boundary_piece K false x) -> lt a x.
Hypothesis later_positive : forall x a, In a (boundary_piece K true x) -> lt x a.

Definition before pivot x := if lt_dec x pivot then true else false.
Definition prefix pivot c := filter (before pivot) c.
Definition suffix pivot c := filter (fun x => negb (before pivot x)) c.

Lemma split_at pivot c : bag_eq c (prefix pivot c ++ suffix pivot c).
Proof.
  unfold prefix, suffix. induction c as [|x c IH]; [reflexivity|].
  cbn [filter]. destruct (before pivot x); cbn [negb].
  - now constructor.
  - transitivity (x :: (filter (before pivot) c ++ filter (fun x => negb (before pivot x)) c)).
    + now constructor.
    + exact (Permutation_middle _ _ _).
Qed.

Lemma before_spec pivot x : before pivot x = true <-> lt x pivot.
Proof. unfold before. destruct (lt_dec x pivot); intuition discriminate. Qed.

Lemma suffix_spec pivot c x : In x (suffix pivot c) -> ~ lt x pivot.
Proof.
  unfold suffix. intros found. apply filter_In in found as [_ accepted].
  intros earlier. apply before_spec in earlier. now rewrite earlier in accepted.
Qed.

Lemma cut_no_negative pivot c a :
  ~ lt a pivot -> ~ In a (boundary_bag K false (prefix pivot c)).
Proof.
  intros not_earlier used. apply in_flat_map in used as (x & selected & face).
  apply filter_In in selected as [_ earlier]. apply before_spec in earlier.
  exact (not_earlier (trans a x pivot (earlier_negative x a face) earlier)).
Qed.

Lemma cut_no_positive pivot c a :
  lt a pivot -> ~ In a (boundary_bag K true (suffix pivot c)).
Proof.
  intros earlier used. apply in_flat_map in used as (x & selected & face).
  exact (suffix_spec pivot c x selected (trans x a pivot (later_positive x a face) earlier)).
Qed.

Local Abbreviation count := (count_occ tuple_eq_dec).

Lemma cut_nonnegative pivot c s u :
  chain_equation K c s u ->
  forall a, count (boundary_bag K false (prefix pivot c)) a <=
    count (s ++ boundary_bag K true (prefix pivot c)) a.
Proof.
  intros balanced a.
  destruct (lt_dec a pivot) as [earlier|not_earlier].
  - pose proof (cut_no_positive pivot c a earlier) as absent_positive.
    apply (proj1 (count_occ_not_In tuple_eq_dec _ _)) in absent_positive.
    pose proof (bag_map_congr (boundary_piece K true) _ _ (split_at pivot c)) as positive.
    pose proof (bag_map_congr (boundary_piece K false) _ _ (split_at pivot c)) as negative.
    apply (proj1 (bag_counts _ _)) with (a:=a) in positive, negative, balanced.
    unfold chain_equation, boundary_bag in *.
    rewrite !flat_map_app, !count_occ_app in *. lia.
  - pose proof (cut_no_negative pivot c a not_earlier) as absent_negative.
    apply (proj1 (count_occ_not_In tuple_eq_dec _ _)) in absent_negative. lia.
Qed.

Lemma cut_pivot_count pivot c :
  count (boundary_bag K false (prefix pivot c)) pivot = 0 /\
  count (boundary_bag K true (suffix pivot c)) pivot = 0.
Proof.
  split.
  - apply (proj1 (count_occ_not_In tuple_eq_dec _ _)).
    exact (cut_no_negative pivot c pivot (irrefl pivot)).
  - apply (proj1 (count_occ_not_In tuple_eq_dec _ _)).
    intros found. apply in_flat_map in found as (x & selected & face).
    exact (suffix_spec pivot c x selected (later_positive x pivot face)).
Qed.

End OrderedCut.

Fixpoint remove_first w (X : bag) : bag :=
  match X with
  | [] => []
  | x :: xs => if tuple_eq_dec x w then xs else x :: remove_first w xs
  end.

Fixpoint bag_minus (X Y : bag) : bag :=
  match Y with
  | [] => X
  | w :: ys => bag_minus (remove_first w X) ys
  end.

Lemma remove_first_count X w a :
  count_occ tuple_eq_dec (remove_first w X) a =
  count_occ tuple_eq_dec X a - count_occ tuple_eq_dec [w] a.
Proof.
  induction X as [|x X IH]; [reflexivity|].
  cbn [remove_first]. destruct (tuple_eq_dec x w) as [->|different].
  - cbn [count_occ]. destruct (tuple_eq_dec w a); lia.
  - cbn [count_occ]. rewrite IH. cbn [count_occ].
    destruct (tuple_eq_dec x a), (tuple_eq_dec w a); try lia; congruence.
Qed.

Lemma bag_minus_count X Y a :
  count_occ tuple_eq_dec (bag_minus X Y) a = count_occ tuple_eq_dec X a - count_occ tuple_eq_dec Y a.
Proof.
  revert X. induction Y as [|y Y IH]; intros X.
  - cbn. lia.
  - change (count_occ tuple_eq_dec (bag_minus (remove_first y X) Y) a =
      count_occ tuple_eq_dec X a - count_occ tuple_eq_dec ([y] ++ Y) a).
    rewrite IH, remove_first_count, count_occ_app. lia.
Qed.

Section CutChain.
Context (K : complex) (lt : tuple -> tuple -> Prop).
Context (lt_dec : forall a b, {lt a b} + {~ lt a b}).
Hypothesis trans : forall x y z, lt x y -> lt y z -> lt x z.
Hypothesis irrefl : forall a, ~ lt a a.
Hypothesis earlier_negative : forall x a, In a (boundary_piece K false x) -> lt a x.
Hypothesis later_positive : forall x a, In a (boundary_piece K true x) -> lt x a.
Local Abbreviation count := (count_occ tuple_eq_dec).

Definition cut_chain a c s :=
  let selected := prefix lt lt_dec a c in
  bag_minus (s ++ boundary_bag K true selected) (boundary_bag K false selected).

Theorem cut_chain_splits a c s u :
  chain_equation K c s u ->
  chain_equation K (prefix lt lt_dec a c) s (cut_chain a c s) /\
  chain_equation K (suffix lt lt_dec a c) (cut_chain a c s) u.
Proof.
  intros boundary. split; apply bag_counts; intros w.
  - pose proof (cut_nonnegative K lt lt_dec trans earlier_negative later_positive a c s u boundary w)
      as nonnegative.
    unfold chain_equation, cut_chain. rewrite !count_occ_app, bag_minus_count, count_occ_app; rewrite count_occ_app in nonnegative. lia.
  - pose proof (cut_nonnegative K lt lt_dec trans earlier_negative later_positive a c s u boundary w)
      as nonnegative.
    pose proof (bag_map_congr (boundary_piece K true) _ _ (split_at lt lt_dec a c)) as positive.
    pose proof (bag_map_congr (boundary_piece K false) _ _ (split_at lt lt_dec a c)) as negative.
    apply (proj1 (bag_counts _ _)) with (a:=w) in positive, negative, boundary.
    unfold chain_equation, boundary_bag, cut_chain in *.
    rewrite !flat_map_app, !count_occ_app in *; rewrite bag_minus_count, count_occ_app. unfold boundary_bag. lia.
Qed.

Theorem cut_chain_pivot a c s :
  count (cut_chain a c s) a = count s a + count (boundary_bag K true c) a.
Proof.
  pose proof (cut_pivot_count K lt lt_dec trans irrefl earlier_negative later_positive a c)
    as [zero_negative zero_positive].
  pose proof (bag_map_congr (boundary_piece K true) _ _ (split_at lt lt_dec a c)) as positive.
  apply (proj1 (bag_counts _ _)) with (a:=a) in positive.
  unfold cut_chain, boundary_bag in positive, zero_negative, zero_positive |- *.
  rewrite flat_map_app, count_occ_app in positive.
  rewrite bag_minus_count, count_occ_app. unfold boundary_bag. lia.
Qed.

Theorem cut_chain_keeps_face a c s u w sign :
  chain_equation K c s u ->
  In w c -> In a (boundary_piece K sign w) -> In a (cut_chain a c s).
Proof.
  intros boundary present face.
  pose proof (cut_pivot_count K lt lt_dec trans irrefl earlier_negative later_positive a c)
    as [zero_negative zero_positive].
  pose proof (bag_map_congr (boundary_piece K true) _ _ (split_at lt lt_dec a c)) as positive.
  apply (proj1 (bag_counts _ _)) with (a:=a) in positive, boundary.
  assert (appears : 0 < count (boundary_bag K sign c) a).
  { apply (proj1 (count_occ_In tuple_eq_dec _ _)). apply in_flat_map. exists w. now split. }
  apply (proj2 (count_occ_In tuple_eq_dec _ _)).
  unfold chain_equation, cut_chain, boundary_bag in *.
  rewrite !flat_map_app, !count_occ_app in *; rewrite bag_minus_count, count_occ_app. unfold boundary_bag.
  destruct sign; lia.
Qed.

End CutChain.

Section TensorCut.
Context {T : Type} (G : Ctx T) (x y : nat) (order : nat -> nat).
Hypothesis oriented : orients G order.

Definition tensor_cut a c s :=
  cut_chain (tensor_complex G x y) (tensor_lt G order true) (tensor_lt_dec G order true) a c s.

Theorem tensor_cut_keeps_face a c s u w sign :
  chain_equation (tensor_complex G x y) c s u ->
  In w c -> In a (tensor_boundary G sign w) -> In a (tensor_cut a c s).
Proof.
  unfold tensor_cut. eapply cut_chain_keeps_face.
  - exact (tensor_lt_trans G order true).
  - exact (tensor_lt_irrefl G order true).
  - exact (tensor_face_order G order oriented false).
  - intros b f face. apply (proj2 (tensor_reverse G order true b f)).
    exact (tensor_face_order G order oriented true b f face).
Qed.

Theorem tensor_cut_pivot a c s :
  count_occ tuple_eq_dec (tensor_cut a c s) a =
  count_occ tuple_eq_dec s a + count_occ tuple_eq_dec
    (boundary_bag (tensor_complex G x y) true c) a.
Proof.
  unfold tensor_cut. apply cut_chain_pivot.
  - exact (tensor_lt_trans G order true).
  - exact (tensor_lt_irrefl G order true).
  - exact (tensor_face_order G order oriented false).
  - intros b f face. apply (proj2 (tensor_reverse G order true b f)).
    exact (tensor_face_order G order oriented true b f face).
Qed.

End TensorCut.
