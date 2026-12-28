From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp.FreeStructure Require Import Syntax GraySupport StrictCell StrictComplex StrictInterpret
  StrictSubstitution StrictTensor.
Import ListNotations.

Section Differential.
Context {K : Type} (G : Ctx K) (inv : pasting_invariant G).
Local Abbreviation bd := (linear_boundary G).
Local Abbreviation count := (count_occ tuple_eq_dec).

Lemma linear_boundary_cons sign i ws :
  bag_eq (bd sign (map (cons i) ws))
    (flat_map (coordinate_face G sign i) ws ++
     map (cons i) (bd (flip (hom_degree G i) sign) ws)).
Proof.
  unfold linear_boundary. rewrite flat_map_map_comp.
  change (bag_eq (flat_map (fun w => coordinate_face G sign i w ++
    map (cons i) (tensor_boundary G (flip (hom_degree G i) sign) w)) ws)
    (flat_map (coordinate_face G sign i) ws ++
     map (cons i) (flat_map (tensor_boundary G (flip (hom_degree G i) sign)) ws))).
  rewrite map_flat_map_comp. apply flat_map_sum.
Qed.

Lemma singleton_boundary sign w : bd sign [w] = tensor_boundary G sign w.
Proof. unfold linear_boundary. cbn [flat_map]. apply app_nil_r. Qed.

Lemma coordinate_shape i :
  (forall sign w, coordinate_face G sign i w = []) \/
  (exists B t u l r, lookup G i = Some (arr (arr B t u) (var l) (var r)) /\
    lookup G l = Some (arr B t u) /\ lookup G r = Some (arr B t u)).
Proof.
  unfold coordinate_face. destruct (lookup G i) as [[|A t u]|] eqn:found; try (now left).
  destruct A as [|A a b]; [now left|].
  destruct (inv i _ found) as (l & r & -> & -> & src & dst). right; exists A, a, b, l, r; now repeat split.
Qed.

Lemma square_tuple w :
  bag_eq (bd true (tensor_boundary G true w) ++ bd false (tensor_boundary G false w))
         (bd false (tensor_boundary G true w) ++ bd true (tensor_boundary G false w)).
Proof.
  induction w as [|i w IH]; [reflexivity|].
  pose proof (proj1 (bag_counts _ _) IH) as square_tail. clear IH.
  assert (parity : flip (hom_degree G i) false = negb (flip (hom_degree G i) true))
    by exact (flip_not (hom_degree G i) true).
  apply bag_counts. intros a.
  cbn [tensor_boundary].
  unfold linear_boundary at 1 2 3 4. rewrite !flat_map_app.
  rewrite !count_occ_app.
  assert (linear : forall sign xs,
    count (flat_map (tensor_boundary G sign) (map (cons i) xs)) a =
    count (flat_map (coordinate_face G sign i) xs) a +
    count (map (cons i) (bd (flip (hom_degree G i) sign) xs)) a).
  { intros sign xs. rewrite <- count_occ_app.
    exact (proj1 (bag_counts _ _) (linear_boundary_cons sign i xs) a). }
  rewrite !linear.
  assert (tail : count (map (cons i)
        (bd (flip (hom_degree G i) true) (tensor_boundary G (flip (hom_degree G i) true) w))) a +
      count (map (cons i)
        (bd (flip (hom_degree G i) false) (tensor_boundary G (flip (hom_degree G i) false) w))) a =
      count (map (cons i)
        (bd (flip (hom_degree G i) false) (tensor_boundary G (flip (hom_degree G i) true) w))) a +
      count (map (cons i)
        (bd (flip (hom_degree G i) true) (tensor_boundary G (flip (hom_degree G i) false) w))) a).
  { assert (tail_permutation : bag_eq
      (bd true (tensor_boundary G true w) ++ bd false (tensor_boundary G false w))
      (bd false (tensor_boundary G true w) ++ bd true (tensor_boundary G false w)))
      by (apply bag_counts; exact square_tail).
    pose proof (Permutation_map (cons i) tail_permutation) as mapped_tail.
    apply (proj1 (bag_counts _ _)) with (a := a) in mapped_tail.
    rewrite !map_app, !count_occ_app in mapped_tail.
    rewrite parity. destruct (flip (hom_degree G i) true).
    - exact mapped_tail.
    - rewrite (Nat.add_comm (count (map (cons i) (bd false (tensor_boundary G false w))) a)).
      rewrite (Nat.add_comm (count (map (cons i) (bd true (tensor_boundary G false w))) a)).
      exact mapped_tail. }
  destruct (coordinate_shape i) as [no_faces|(B & t & u & l & r & lookup_i & lookup_l & lookup_r)].
  - rewrite !no_faces.
    assert (none : forall sign X, flat_map (coordinate_face G sign i) X = []).
    { intros sign X. induction X; [reflexivity|]. cbn [flat_map]. now rewrite no_faces. }
    rewrite !none. cbn [flat_map count_occ]. now rewrite !Nat.add_0_l.
  - assert (outer : forall sign xs,
      coordinate_face G sign i xs = [(if sign then r else l) :: xs]).
    { intros sign xs. unfold coordinate_face. now rewrite lookup_i. }
    assert (same_face : forall sign xs, coordinate_face G sign l xs = coordinate_face G sign r xs).
    { intros sign xs. unfold coordinate_face. now rewrite lookup_l, lookup_r. }
    assert (next_degree : hom_degree G l = hom_degree G r) by
      (unfold hom_degree; now rewrite lookup_l, lookup_r).
    assert (lower_parity : forall sign,
      flip (hom_degree G l) sign = negb (flip (hom_degree G i) sign)).
    { intros sign. unfold hom_degree. rewrite lookup_i, lookup_l. cbn [dim].
      replace (S (S (dim K B)) - 1) with (S (S (dim K B) - 1)) by lia.
      cbn [flip]. now rewrite negb_involutive. }
    assert (outer_sum : forall sign xs, flat_map (coordinate_face G sign i) xs =
      map (cons (if sign then r else l)) xs).
    { intros sign xs. induction xs; [reflexivity|]. cbn [map flat_map]. now rewrite outer, IHxs. }
    rewrite !outer_sum, !outer. cbn [flat_map]. rewrite !app_nil_r. cbn [tensor_boundary].
    rewrite !(same_face _ _), next_degree, <- next_degree.
    rewrite !lower_parity.
    rewrite !count_occ_app, parity in *. destruct (flip (hom_degree G i) true); simpl in *; lia.
Qed.

Lemma tensor_degree_one_boundary sign w :
  degree G w = 1 -> length (tensor_boundary G sign w) = 1.
Proof.
  revert sign. induction w as [|i w IH]; intros sign grade; [discriminate|].
  cbn [degree] in grade. cbn [tensor_boundary].
  destruct (coordinate_shape i) as [no_faces|(B & t & u & l & r & lookup_i & lookup_l & lookup_r)].
  - assert (head_grade : hom_degree G i = 0).
    { unfold hom_degree. destruct (lookup G i) as [[|A v z]|] eqn:lookup_i; try reflexivity.
      destruct A as [|A a b]; [reflexivity|].
      destruct (inv i _ lookup_i) as (a' & b' & -> & -> & _ & _).
      specialize (no_faces true []). unfold coordinate_face in no_faces.
      now rewrite lookup_i in no_faces. }
    rewrite no_faces, head_grade. cbn [app flip]. rewrite length_map.
    apply IH. lia.
  - assert (tail_grade : degree G w = 0).
    { unfold hom_degree in grade. rewrite lookup_i in grade. cbn [dim] in grade. lia. }
    unfold coordinate_face. rewrite lookup_i, (zero_tensor_boundary G _ w tail_grade).
    reflexivity.
Qed.

End Differential.
