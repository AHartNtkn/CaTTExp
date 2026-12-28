From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import Syntax GraySupport StrictCell StrictComplex StrictFaces.
Import ListNotations.

Section Reconstruction.
Context {T : Type} (G : Ctx T) (x y : nat).
Local Abbreviation K := (tensor_complex G x y).
Local Abbreviation count := (count_occ tuple_eq_dec).

Hypothesis radical : forall n X, is_cell K n X -> forall a, count (top X) a <= 1.

Definition row_or_face (D : tuple -> Prop) n s u :=
  forall a, D a -> degree G a = n ->
    In a (top s) \/ In a (top u) \/
    exists w sign, D w /\ In a (tensor_boundary G sign w).

Definition shared_row_is_exposed (D : tuple -> Prop) s u :=
  forall a w sign,
    In a (top s) -> In a (top u) -> D w ->
    ~ In a (tensor_boundary G sign w).

Fixpoint good_rows (D : tuple -> Prop) n X :=
  match n, X with
  | 0, base _ => True
  | S k, cell_step s u c =>
      row_or_face D k s u /\ shared_row_is_exposed D s u /\
      (forall a, In a (top s) -> D a) /\ (forall a, In a c -> D a) /\
      good_rows D k s /\ good_rows D k u
  | _, _ => False
  end.

Lemma good_rows_equivalent D E :
  (forall a, D a <-> E a) -> forall n X, good_rows D n X -> good_rows E n X.
Proof.
  intros same n. induction n as [|n IH]; destruct X as [c|s u c]; simpl; try tauto.
  intros (located & exposed & src & head & lower_s & lower_u).
  split.
  - intros a in_E grade. apply same in in_E.
    destruct (located a in_E grade) as [in_src|[in_dst|(b & sign & in_D & face)]].
    + now left.
    + now right; left.
    + right; right. exists b, sign. split; [now apply same|exact face].
  - split.
    + intros a b sign in_src in_dst in_E. apply (exposed a b sign in_src in_dst).
      now apply same.
    + repeat split; eauto; intros a found; apply same; auto.
Qed.

Lemma equal_boundary_counts c c' s u s' u' a :
  bag_eq c c' -> chain_equation K c s u -> chain_equation K c' s' u' ->
  count s a + count u' a = count s' a + count u a.
Proof.
  intros top_equal left right.
  pose proof (bag_map_congr (tensor_boundary G true) _ _ top_equal) as positive.
  pose proof (bag_map_congr (tensor_boundary G false) _ _ top_equal) as negative.
  apply (proj1 (bag_counts _ _)) with (a:=a) in positive, negative, left, right.
  unfold boundary_bag, tensor_complex in *. cbn [boundary_piece] in *.
  rewrite !count_occ_app in *. lia.
Qed.

Lemma shared_rows_agree D n s u c s' u' c' :
  is_cell K (S n) (cell_step s u c) ->
  is_cell K (S n) (cell_step s' u' c') ->
  good_rows D (S n) (cell_step s u c) -> good_rows D (S n) (cell_step s' u' c') ->
  bag_eq c c' ->
  forall a, In a (top s) -> In a (top u) -> In a (top s') /\ In a (top u').
Proof.
  intros (src & _ & _ & balance & _) (_ & _ & _ & balance' & _)
    (_ & visible & src_in_D & c_in_D & _) (covers & _) tops a in_s in_u.
  assert (level_a : degree G a = n).
  { pose proof (is_cell_top _ _ _ src) as graded.
    apply Forall_forall with (x:=a) in graded; [exact (proj2 graded)|exact in_s]. }
  assert (not_faced : forall sign, ~ In a (boundary_bag K sign c')).
  { intros sign found. apply in_flat_map in found as (w & in_c & face).
    apply (Permutation_in w (Permutation_sym tops)) in in_c.
    exact (visible a w sign in_s in_u (c_in_D w in_c) face). }
  assert (rows_count : count (top s') a = count (top u') a).
  { pose proof (proj1 (bag_counts _ _) balance' a) as equation.
    rewrite !count_occ_app in equation.
    rewrite (proj1 (count_occ_not_In tuple_eq_dec _ _) (not_faced true)),
      (proj1 (count_occ_not_In tuple_eq_dec _ _) (not_faced false)) in equation.
    exact equation. }
  destruct (covers a (src_in_D a in_s) level_a) as [in_s'|[in_u'|(w & sign & in_D & face)]].
  - split; [exact in_s'|]. apply (proj2 (count_occ_In tuple_eq_dec _ _)). rewrite <- rows_count.
    now apply (proj1 (count_occ_In tuple_eq_dec _ _)).
  - split; [|exact in_u']. apply (proj2 (count_occ_In tuple_eq_dec _ _)). rewrite rows_count.
    now apply (proj1 (count_occ_In tuple_eq_dec _ _)).
  - exact (False_rect _ (visible a w sign in_s in_u in_D face)).
Qed.

Theorem reconstruct_good D n X Y :
  is_cell K n X -> is_cell K n Y ->
  good_rows D n X -> good_rows D n Y ->
  bag_eq (top X) (top Y) -> tower_eq X Y.
Proof.
  revert X Y. induction n as [|n IH]; intros [c|s u c] [c'|s' u' c'] cell cell' good good' tops;
    try contradiction; [exact tops|].
  pose proof cell as (src & dst & _ & balance & _).
  pose proof cell' as (src' & dst' & _ & balance' & _).
  pose proof good as (_ & _ & _ & _ & good_s & good_u).
  pose proof good' as (_ & _ & _ & _ & good_s' & good_u').
  assert (rows : forall a, count (top s) a = count (top s') a /\ count (top u) a = count (top u') a).
  { intros a.
    pose proof (radical n s src a) as s_bound.
    pose proof (radical n u dst a) as u_bound.
    pose proof (radical n s' src' a) as s'_bound.
    pose proof (radical n u' dst' a) as u'_bound.
    pose proof (equal_boundary_counts c c' (top s) (top u) (top s') (top u') a tops balance balance') as cross.
    pose proof (shared_rows_agree D n s u c s' u' c' cell cell' good good' tops a) as forward.
    pose proof (shared_rows_agree D n s' u' c' s u c cell' cell good' good (Permutation_sym tops) a) as backward.
    rewrite !(count_occ_In tuple_eq_dec) in forward, backward. intuition lia. }
  cbn [tower_eq]. split; [|split; [|exact tops]].
  - apply IH; [exact src|exact src'|exact good_s|exact good_s'|].
    apply bag_counts. intros a. exact (proj1 (rows a)).
  - apply IH; [exact dst|exact dst'|exact good_u|exact good_u'|].
    apply bag_counts. intros a. exact (proj2 (rows a)).
Qed.

End Reconstruction.
