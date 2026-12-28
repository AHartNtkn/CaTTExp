From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import GraySupport StrictCell StrictCut.
Import ListNotations.

Section CutCell.
Context (K : complex).
Context (lt : tuple -> tuple -> Prop) (lt_dec : forall a b, {lt a b} + {~ lt a b}).
Hypothesis trans : forall a b c, lt a b -> lt b c -> lt a c.
Hypothesis earlier_negative : forall w a, In a (boundary_piece K false w) -> lt a w.
Hypothesis later_positive : forall w a, In a (boundary_piece K true w) -> lt w a.
Hypothesis boundary_basis : forall n sign w a, basis K (S n) w ->
  In a (boundary_piece K sign w) -> basis K n a.
Hypothesis boundary_augmentation : forall w, basis K 1 w ->
  length (boundary_piece K true w) = length (boundary_piece K false w).
Hypothesis square_zero : forall n w, basis K (S n) w ->
  bag_eq (boundary_bag K true (boundary_piece K true w) ++
          boundary_bag K false (boundary_piece K false w))
         (boundary_bag K false (boundary_piece K true w) ++
          boundary_bag K true (boundary_piece K false w)).
Local Abbreviation count := (count_occ tuple_eq_dec).

Lemma square_zero_bag n c a : Forall (basis K (S n)) c ->
  count (boundary_bag K true (boundary_bag K true c)) a +
  count (boundary_bag K false (boundary_bag K false c)) a =
  count (boundary_bag K false (boundary_bag K true c)) a +
  count (boundary_bag K true (boundary_bag K false c)) a.
Proof.
  intros graded. induction graded as [|w c grade graded IH]; [reflexivity|].
  pose proof (proj1 (bag_counts _ _) (square_zero n w grade) a) as generator.
  unfold boundary_bag in *. cbn [flat_map] in *.
  rewrite !flat_map_app, !count_occ_app in *. lia.
Qed.

Lemma boundary_of_endpoints n c s u a :
  Forall (basis K (S n)) c -> chain_equation K c s u ->
  count (boundary_bag K true s) a + count (boundary_bag K false u) a =
  count (boundary_bag K false s) a + count (boundary_bag K true u) a.
Proof.
  intros all equation.
  pose proof (square_zero_bag n c a all) as squared.
  pose proof (bag_map_congr (boundary_piece K true) _ _ equation) as positive.
  pose proof (bag_map_congr (boundary_piece K false) _ _ equation) as negative.
  apply (proj1 (bag_counts _ _)) with (a:=a) in positive, negative.
  unfold chain_equation, boundary_bag in *.
  rewrite !flat_map_app, !count_occ_app in *. lia.
Qed.

Lemma boundary_augmentation_bag c :
  Forall (basis K 1) c -> length (boundary_bag K true c) = length (boundary_bag K false c).
Proof.
  intros all. induction all as [|w c grade rest IH]; [reflexivity|].
  unfold boundary_bag in *. cbn [flat_map]. rewrite !length_app.
  now rewrite boundary_augmentation, IH.
Qed.

Lemma remove_first_member X w a : In a (remove_first w X) -> In a X.
Proof.
  induction X as [|b X IH]; [contradiction|].
  cbn [remove_first]. destruct (tuple_eq_dec b w); [now right|].
  intros [->|present]; [now left|right; now apply IH].
Qed.

Lemma bag_minus_member X Y a : In a (bag_minus X Y) -> In a X.
Proof.
  revert X. induction Y as [|w Y IH]; intros X found; [exact found|].
  now apply (remove_first_member X w a), (IH (remove_first w X)).
Qed.

Definition set_top X c := match X with base _ => base c | cell_step s u _ => cell_step s u c end.

Theorem cut_cell n X Y c a :
  is_cell K (S n) (cell_step X Y c) ->
  is_cell K n (set_top X (cut_chain K lt lt_dec a c (top X))).
Proof.
  intros [cell_X [cell_Y [_ [boundary graded]]]].
  pose (row := cut_chain K lt lt_dec a c (top X)).
  assert (selected : Forall (basis K (S n)) (prefix lt lt_dec a c)).
  { apply Forall_forall. intros w found. apply filter_In in found as [found _].
    exact (proj1 (Forall_forall _ _) graded w found). }
  assert (row_basis : Forall (basis K n) row).
  { apply Forall_forall. intros w found.
    unfold row, cut_chain in found. apply bag_minus_member in found.
    apply in_app_iff in found as [old|new].
    - exact (proj1 (Forall_forall _ _) (is_cell_top K n X cell_X) w old).
    - apply in_flat_map in new as (v & in_c & in_face).
      eapply boundary_basis; [exact (proj1 (Forall_forall _ _) selected v in_c)|exact in_face]. }
  pose proof (proj1 (cut_chain_splits K lt lt_dec trans earlier_negative later_positive
    a c (top X) (top Y) boundary)) as split_boundary.
  destruct n as [|n], X as [old|s u old]; try contradiction.
  - destruct cell_X as (w & old_unit & _).
    pose proof (Permutation_length old_unit) as len_old.
    pose proof (Permutation_length split_boundary) as len_row.
    pose proof (boundary_augmentation_bag _ selected) as aug.
    rewrite !length_app in len_row. fold row in len_row. cbn [top length] in *.
    assert (len_one : length row = 1) by lia.
    change (is_cell K 0 (base row)).
    destruct row as [|v [|v' vs]]; cbn [length] in len_one; try lia.
    exists v. split; [reflexivity|]. now inversion row_basis.
  - destruct cell_X as [src [dst [par [chain _]]]].
    cbn [set_top is_cell]. split; [exact src|]. split; [exact dst|].
    split; [exact par|]. split; [|exact row_basis].
    apply bag_counts. intros w. rewrite !count_occ_app.
    pose proof (boundary_of_endpoints _ _ _ _ w selected split_boundary) as differential.
    pose proof (proj1 (bag_counts _ _) chain w) as equation.
    rewrite !count_occ_app in equation. cbn [top] in differential.
    unfold row. cbn [top]. lia.
Qed.

End CutCell.
