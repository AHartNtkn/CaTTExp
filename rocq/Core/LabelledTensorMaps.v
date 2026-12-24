(* Tensor maps carry the two label triangles to a triangle over the
   product of the label bases. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.OrderedProductDiagonals Core.BinaryProductMaps
  Core.TensorLabelProjection Core.TensorMaps.
From CaTTExp Require Core.TensorProjectionNaturality.
Import ListNotations.
Module Product := OrderedProductDiagonals.
Module Tensor := TensorLabelProjection.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation prod := Product.product.
Local Abbreviation leg := Product.leg.
Local Abbreviation pair := Product.pair.
Local Abbreviation pair_leg := Product.pair_leg.

Definition label_product_map S R S' R' u z :=
  let P := prod S R in
  pair S' R' P
    (comp P S (leg 3 S R) S' u) (comp P R (leg 4 S R) R' z).

Local Definition s := v 0.
Local Definition r := v 1.
Local Definition s' := v 2.
Local Definition r' := v 3.
Local Definition u := mp s s' (v 4).
Local Definition z := mp r r' (v 5).
Local Definition P := prod s r.
Local Definition P' := prod s' r'.
Local Definition k := mp P P' (label_product_map s r s' r' (tm u) (tm z)).
Local Definition A := v 6.
Local Definition B := v 7.
Local Definition A' := v 8.
Local Definition B' := v 9.
Local Definition a := mp A s (v 10).
Local Definition b := mp B r (v 11).
Local Definition a' := mp A' s' (v 12).
Local Definition b' := mp B' r' (v 13).
Local Definition f := mp A A' (v 14).
Local Definition g := mp B B' (v 15).
Local Definition df := eqn A s' (tm (cmp f a')) (tm (cmp a u)) (v 16).
Local Definition dg := eqn B r' (tm (cmp g b')) (tm (cmp b z)) (v 17).

Definition labelled_tensor_map_context : Ctx K :=
  ctx_of [star; star; star; star; ob 0 2; ob 1 3;
    star; star; star; star; ob 6 0; ob 7 1; ob 8 2; ob 9 3; ob 6 8; ob 7 9;
    eq_ty df; eq_ty dg].

Local Definition T := Tensor.binary_tensor A B.
Local Definition T' := Tensor.binary_tensor A' B'.
Local Definition h := mp T T' (subst_tm TensorMaps.tensor_map (subs [A; B; A'; B'; tm f; tm g])).
Local Definition p (keep_left : bool) :=
  mp T (if keep_left then A else B) (Tensor.binary_tensor_projection keep_left A B).
Local Definition p' (keep_left : bool) :=
  mp T' (if keep_left then A' else B') (Tensor.binary_tensor_projection keep_left A' B').
Local Definition source_label :=
  mp T P (pair s r T (tm (cmp (p true) a)) (tm (cmp (p false) b))).
Local Definition target_label :=
  mp T' P' (pair s' r' T' (tm (cmp (p' true) a')) (tm (cmp (p' false) b'))).
Local Definition left_map := cmp h target_label.
Local Definition right_map := cmp source_label k.

Local Definition projection_comparison_type (keep_left : bool) :=
  let m := if keep_left then f else g in
  eqv (hom T (cod_ m)) (tm (cmp h (p' keep_left))) (tm (cmp (p keep_left) m)).
Local Definition with_projections :=
  extend (extend labelled_tensor_map_context (projection_comparison_type true))
    (projection_comparison_type false).

Section Coordinate.
Variable keep_left : bool.
Local Definition i := if keep_left then 3 else 4.
Local Definition X := if keep_left then s else r.
Local Definition X' := if keep_left then s' else r'.
Local Definition l := mp P X (leg i s r).
Local Definition l' := mp P' X' (leg i s' r').
Local Definition c := if keep_left then a else b.
Local Definition c' := if keep_left then a' else b'.
Local Definition m := if keep_left then f else g.
Local Definition w := if keep_left then u else z.
Local Definition d := if keep_left then df else dg.
Local Definition p_nat :=
  eqn T (cod_ m) (tm (cmp h (p' keep_left))) (tm (cmp (p keep_left) m))
    (v (if keep_left then 18 else 19)).
Local Definition at_target := eqn T' X' (tm (cmp (p' keep_left) c')) (tm (cmp target_label l'))
  (pair_leg i s' r' T' (tm (cmp (p' true) a')) (tm (cmp (p' false) b'))).
Local Definition at_source := eqn T X (tm (cmp (p keep_left) c)) (tm (cmp source_label l))
  (pair_leg i s r T (tm (cmp (p true) a)) (tm (cmp (p false) b))).
Local Definition at_base := eqn P X' (tm (cmp l w)) (tm (cmp k l'))
  (pair_leg i s' r' P (tm (cmp (mp P s (leg 3 s r)) u)) (tm (cmp (mp P r (leg 4 s r)) z))).
Local Definition coordinate_comparison :=
  path cell (assoc cell h target_label l')
    [pre_ cell h (turn cell at_target);
      turn cell (assoc cell h (p' keep_left) c'); post_ cell p_nat c';
      assoc cell (p keep_left) m c'; pre_ cell (p keep_left) d;
      turn cell (assoc cell (p keep_left) c w); post_ cell at_source w;
      assoc cell source_label l w; pre_ cell source_label at_base;
      turn cell (assoc cell source_label k l')].
End Coordinate.

Local Definition comparison_arguments :=
  subs [s'; r'; T; lhs (coordinate_comparison true); lhs (coordinate_comparison false);
    tm left_map; tm right_map; pf (coordinate_comparison true); pf (coordinate_comparison false)].
Local Definition triangle_from_projections :=
  subst_tm BinaryProductMaps.binary_product_map_comparison comparison_arguments.
Definition labelled_tensor_map_triangle_type :=
  eqv (hom T P') (tm left_map) (tm right_map).
Local Lemma triangle_from_projections_ok :
  ok_tm K bare_kernel with_projections triangle_from_projections labelled_tensor_map_triangle_type.
Proof. refine (snd (checks_sound K bare_kernel 85 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Definition projection_args := subs [A; B; A'; B'; tm f; tm g].
Local Definition projections :=
  sub_extend (sub_extend (ids 18)
    (subst_tm (TensorProjectionNaturality.tensor_projection_naturality true) projection_args))
    (subst_tm (TensorProjectionNaturality.tensor_projection_naturality false) projection_args).
Definition labelled_tensor_map_triangle := subst_tm triangle_from_projections projections.
Theorem labelled_tensor_map_triangle_ok :
  ok_tm K bare_kernel labelled_tensor_map_context labelled_tensor_map_triangle labelled_tensor_map_triangle_type.
Proof.
  assert (args : ok_sub K bare_kernel labelled_tensor_map_context projection_args
    TensorProjectionNaturality.tensor_projection_naturality_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (typed : ok_sub K bare_kernel labelled_tensor_map_context projections with_projections).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _
      (TensorProjectionNaturality.tensor_projection_naturality_ok false))].
    apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _
      (TensorProjectionNaturality.tensor_projection_naturality_ok true))].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  pose proof (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ triangle_from_projections_ok) as law.
  exact law.
Qed.
Print Assumptions labelled_tensor_map_triangle_ok.
