(* Pointwise maps of finite lists of families induce a map of the
   independently labelled tensors over the corresponding power map. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.BinaryProductGroupoid
  Core.IndexedTensorFormation.
From CaTTExp Require Core.OrderedProductDiagonals Core.TensorMaps Core.TopGroupoid.
From CaTTExp Require Import Core.LabelledTensorMaps Core.OrderedPowerMaps.
Import ListNotations.
Module Product := OrderedProductDiagonals.
Local Abbreviation K := (head Empty_set).
Local Abbreviation cell := (@rule Empty_set).

Record family_map_over {G X Y} u (a : family_over G X) (b : family_over G Y) := {
  family_map : Tm K;
  family_map_triangle : Tm K;
  family_map_ok : ok_tm K bare_kernel G family_map (hom (family_total a) (family_total b));
  family_map_triangle_ok :
    ok_tm K bare_kernel G family_map_triangle
      (eqv (hom (family_total a) Y)
        (comp (family_total a) (family_total b) family_map Y (family_projection b))
        (comp (family_total a) X (family_projection a) Y u))
}.
Arguments family_map {G X Y u a b}.
Arguments family_map_triangle {G X Y u a b}.

Section Maps.
Context (G : Ctx K) (base target : groupoid_at G) (u : Tm K).
Local Abbreviation X := (groupoid_object base).
Local Abbreviation Y := (groupoid_object target).
Local Abbreviation power_map := (ordered_power_map G base target u).
Local Abbreviation ind := (independently_labelled_tensor G base).
Local Abbreviation ind' := (independently_labelled_tensor G target).
Context (du : ok_tm K bare_kernel G u (hom X Y)).

Local Lemma power_object_ok (a : groupoid_at G) n :
  ok_tm K bare_kernel G (Product.ordered_power a n) star.
Proof. exact (groupoid_object_ok _ (finite_groupoid_product G (repeat a n))). Qed.

Local Abbreviation pair := (IndexedTensorFormation.independent_label_pair G base).
Local Abbreviation pair' := (IndexedTensorFormation.independent_label_pair G target).

Local Definition independent_label_pair_map n m a a' b b' :
  n = m -> family_map_over u a a' ->
  family_map_over (power_map (S n)) b b' ->
  family_map_over (power_map (S (S n))) (pair n a b) (pair' m a' b').
Proof.
  intros <- [f p df dp] [g q dg dq].
  pose (R := Product.ordered_power base (S n)).
  pose (R' := Product.ordered_power target (S n)).
  pose (z := power_map (S n)).
  pose (A := family_total a). pose (B := family_total b).
  pose (A' := family_total a'). pose (B' := family_total b').
  pose (args := subs [A; B; A'; B'; f; g]).
  pose (parameters := subs [X; R; Y; R'; u; z; A; B; A'; B';
    family_projection a; family_projection b; family_projection a'; family_projection b'; f; g; p; q]).
  assert (map_args : ok_sub K bare_kernel G args TensorMaps.tensor_map_context).
  { apply ok_snoc; [|exact dg]. apply ok_snoc; [|exact df].
    apply ok_snoc; [|exact (family_total_ok b')].
    apply ok_snoc; [|exact (family_total_ok a')].
    apply ok_snoc; [|exact (family_total_ok b)].
    apply ok_snoc; [constructor|exact (family_total_ok a)]. }
  assert (label_args : ok_sub K bare_kernel G parameters labelled_tensor_map_context).
  { apply ok_snoc; [|exact dq]. apply ok_snoc; [|exact dp].
    apply ok_snoc; [|exact dg]. apply ok_snoc; [|exact df].
    apply ok_snoc; [|exact (family_projection_ok b')].
    apply ok_snoc; [|exact (family_projection_ok a')].
    apply ok_snoc; [|exact (family_projection_ok b)].
    apply ok_snoc; [|exact (family_projection_ok a)].
    apply ok_snoc; [|exact (family_total_ok b')].
    apply ok_snoc; [|exact (family_total_ok a')].
    apply ok_snoc; [|exact (family_total_ok b)].
    apply ok_snoc; [|exact (family_total_ok a)].
    apply ok_snoc; [|exact (ordered_power_map_ok G base target u du (S n))].
    apply ok_snoc; [|exact du].
    apply ok_snoc; [|exact (power_object_ok target (S n))].
    apply ok_snoc; [|exact (groupoid_object_ok _ target)].
    apply ok_snoc; [|exact (power_object_ok base (S n))].
    apply ok_snoc; [constructor|exact (groupoid_object_ok _ base)]. }
  refine {| family_map := subst_tm TensorMaps.tensor_map args;
            family_map_triangle := subst_tm labelled_tensor_map_triangle parameters |}.
  - exact (tm_subst K bare_kernel _ _ _ map_args eq_refl _ _ (fst TensorMaps.tensor_map_ok)).
  - cbn [ordered_power_map IndexedTensorFormation.independent_label_pair family_total family_projection].
    rewrite (Product.ordered_power_succ G base n), (Product.ordered_power_succ G target n).
    exact (tm_subst K bare_kernel _ _ _ label_args eq_refl _ _ labelled_tensor_map_triangle_ok).
Defined.

Context (wf : ok_ctx K bare_kernel G).

Theorem independently_labelled_tensor_map
    (xs : list (family_over G X)) (ys : list (family_over G Y)) :
  length xs = length ys ->
  (forall i a b, nth_error xs i = Some a -> nth_error ys i = Some b -> family_map_over u a b) ->
  family_map_over (power_map (length xs)) (ind xs) (ind' ys).
Proof.
  revert ys. induction xs as [|a xs IH]; intros [|b ys] len maps; try discriminate.
  - pose (top := groupoid_object_ok _ (terminal_groupoid_at G)).
    pose (id := id_ (groupoid_object (terminal_groupoid_at G))).
    destruct (good_one_l G id ((top, top), snd (good_id G _ top))) as [[left right] _].
    refine {| family_map := tm id;
              family_map_triangle := pf (thn cell (one_l cell id) (turn cell (one_r cell id))) |}.
    + exact (snd (good_id G _ top)).
    + exact (good_thn G wf _ _ left (good_turn G wf _ right) eq_refl eq_refl eq_refl).
  - destruct xs as [|a0 xs], ys as [|b0 ys]; try discriminate.
    + exact (maps 0 a b eq_refl eq_refl).
    + apply (independent_label_pair_map (length xs) (length ys)).
      * now injection len.
      * exact (maps 0 a b eq_refl eq_refl).
      * apply (IH (b0 :: ys)).
        -- exact (f_equal Nat.pred len).
        -- intros i c d. exact (maps (S i) c d).
Defined.
End Maps.
Print Assumptions independently_labelled_tensor_map.
