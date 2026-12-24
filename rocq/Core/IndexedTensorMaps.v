(* Apply pointwise maps over a common map of groupoids to the finite
   indexed tensor. In the multi-factor case use the induced map of
   diagonal pullbacks. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations Core.BinaryProductGroupoid
  Core.IndexedTensorFormation.
From CaTTExp Require Core.OrderedProductDiagonals.
From CaTTExp Require Import Core.OrderedPowerMaps Core.IndependentTensorMaps Core.PullbackSquareMaps.
Import ListNotations.
Module Product := OrderedProductDiagonals.

Local Abbreviation K := (head Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).

Section Maps.
Context (G : Ctx K) (wf : ok_ctx K bare_kernel G) (base target : groupoid_at G) (u : Tm K).
Local Abbreviation X := (groupoid_object base).
Local Abbreviation Y := (groupoid_object target).
Context (du : ok_tm K bare_kernel G u (hom X Y)).

Local Definition on_diagonal n
    (a : family_over G (Product.ordered_power base n))
    (b : family_over G (Product.ordered_power target n))
    (f : family_map_over (ordered_power_map G base target u n) a b) :
  family_map_over u
    (pullback_family G _ _ _
      (groupoid_object_ok _ (finite_groupoid_product G (repeat base n)))
      (groupoid_object_ok _ base) (Product.ordered_diagonal_ok G base n) a)
    (pullback_family G _ _ _
      (groupoid_object_ok _ (finite_groupoid_product G (repeat target n)))
      (groupoid_object_ok _ target) (Product.ordered_diagonal_ok G target n) b).
Proof.
  destruct f as [f e df de].
  destruct (ordered_diagonal_map G base target u du wf n) as [d dd].
  pose (A := family_total a). pose (B := family_total b).
  pose (P := Product.ordered_power base n). pose (Q := Product.ordered_power target n).
  pose (p := family_projection a). pose (q := family_projection b).
  pose (left := Product.ordered_diagonal base n). pose (right := Product.ordered_diagonal target n).
  pose (k := ordered_power_map G base target u n).
  pose (args := subs [A; P; X; B; Q; Y; p; left; q; right; f; k; u; e; d]).
  assert (typed : ok_sub K bare_kernel G args pullback_square_map_context).
  { apply ok_snoc; [|exact dd]. apply ok_snoc; [|exact de].
    apply ok_snoc; [|exact du].
    apply ok_snoc; [|exact (ordered_power_map_ok G base target u du n)].
    apply ok_snoc; [|exact df].
    apply ok_snoc; [|exact (Product.ordered_diagonal_ok G target n)].
    apply ok_snoc; [|exact (family_projection_ok b)].
    apply ok_snoc; [|exact (Product.ordered_diagonal_ok G base n)].
    apply ok_snoc; [|exact (family_projection_ok a)].
    apply ok_snoc; [|exact (groupoid_object_ok _ target)].
    apply ok_snoc; [|exact (groupoid_object_ok _ (finite_groupoid_product G (repeat target n)))].
    apply ok_snoc; [|exact (family_total_ok b)].
    apply ok_snoc; [|exact (groupoid_object_ok _ base)].
    apply ok_snoc; [|exact (groupoid_object_ok _ (finite_groupoid_product G (repeat base n)))].
    apply ok_snoc; [constructor|exact (family_total_ok a)]. }
  pose (F := pull st A P p X left).
  pose (H := pull st B Q q Y right).
  pose (h := subst_tm pullback_square_map args).
  pose (left_leg := p_down st A P p X left).
  pose (right_leg := p_down st B Q q Y right).
  pose (triangle := eqn F Y (comp F X left_leg Y u) (comp F H h Y right_leg)
    (subst_tm pullback_square_right args)).
  refine {| family_map := h; family_map_triangle := pf (turn cell triangle) |}.
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ (fst (fst pullback_square_map_ok))).
  - exact (good_turn G wf triangle (tm_subst K bare_kernel _ _ _ typed eq_refl _ _
      (snd pullback_square_map_ok))).
Defined.

Local Definition on_diagonals n m (len : n = m)
    (a : family_over G (Product.ordered_power base n))
    (b : family_over G (Product.ordered_power target m))
    (f : family_map_over (ordered_power_map G base target u n) a b) :
  family_map_over u
    (pullback_family G _ _ _
      (groupoid_object_ok _ (finite_groupoid_product G (repeat base n)))
      (groupoid_object_ok _ base) (Product.ordered_diagonal_ok G base n) a)
    (pullback_family G _ _ _
      (groupoid_object_ok _ (finite_groupoid_product G (repeat target m)))
      (groupoid_object_ok _ target) (Product.ordered_diagonal_ok G target m) b).
Proof. destruct len. exact (on_diagonal n a b f). Defined.

Theorem indexed_tensor_map (xs : list (family_over G X)) (ys : list (family_over G Y)) :
  length xs = length ys ->
  (forall i a b, nth_error xs i = Some a -> nth_error ys i = Some b -> family_map_over u a b) ->
  family_map_over u (tensor_over_groupoid G base xs) (tensor_over_groupoid G target ys).
Proof.
  intros len maps.
  destruct xs as [|a [|a' xs]], ys as [|b [|b' ys]]; try discriminate.
  - pose (f := mp X Y u).
    destruct (good_one_l G f ((groupoid_object_ok _ base, groupoid_object_ok _ target), du))
      as [[left right] _].
    refine {| family_map := u;
              family_map_triangle := pf (thn cell (one_r cell f) (turn cell (one_l cell f))) |}.
    + exact du.
    + exact (good_thn G wf _ _ right (good_turn G wf _ left) eq_refl eq_refl eq_refl).
  - exact (maps 0 a b eq_refl eq_refl).
  - change (family_map_over u
      (pullback_family G _ _ _
        (groupoid_object_ok _ (finite_groupoid_product G (repeat base (length (a :: a' :: xs)))))
        (groupoid_object_ok _ base) (Product.ordered_diagonal_ok G base (length (a :: a' :: xs)))
        (independently_labelled_tensor G base (a :: a' :: xs)))
      (pullback_family G _ _ _
        (groupoid_object_ok _ (finite_groupoid_product G (repeat target (length (b :: b' :: ys)))))
        (groupoid_object_ok _ target) (Product.ordered_diagonal_ok G target (length (b :: b' :: ys)))
        (independently_labelled_tensor G target (b :: b' :: ys)))).
    exact (on_diagonals _ _ len _ _
      (independently_labelled_tensor_map G base target u du wf _ _ len maps)).
Defined.
End Maps.
Print Assumptions indexed_tensor_map.
