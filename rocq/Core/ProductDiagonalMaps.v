(* Naturality of a binary pair consisting of an identity and a tail.
   The tail comparison is an explicit premise. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.OrderedProductDiagonals Core.BinaryProductMaps.
From CaTTExp Require Import Core.LabelledTensorMaps.
Import ListNotations.
Module Product := OrderedProductDiagonals.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation prod := Product.product.
Local Abbreviation leg := Product.leg.
Local Abbreviation pair := Product.pair.
Local Abbreviation pair_leg := Product.pair_leg.

Local Definition S0 := v 0.
Local Definition R := v 1.
Local Definition S0' := v 2.
Local Definition R' := v 3.
Local Definition w := mp S0 S0' (v 4).
Local Definition z := mp R R' (v 5).
Local Definition d := mp S0 R (v 6).
Local Definition d' := mp S0' R' (v 7).
Local Definition tail_over := eqn S0 R' (tm (cmp d z)) (tm (cmp w d')) (v 8).
Definition product_diagonal_map_context :=
  ctx_of [star; star; star; star; ob 0 2; ob 1 3; ob 0 1; ob 2 3; eq_ty tail_over].
Local Definition P := prod S0 R.
Local Definition P' := prod S0' R'.
Local Definition delta := mp S0 P (pair S0 R S0 (unit_ star S0) (tm d)).
Local Definition delta' := mp S0' P' (pair S0' R' S0' (unit_ star S0') (tm d')).
Local Definition k := mp P P' (label_product_map S0 R S0' R' (tm w) (tm z)).
Local Definition left := cmp delta k.
Local Definition right := cmp w delta'.

Section Coordinate.
Variable keep_left : bool.
Local Definition i := if keep_left then 3 else 4.
Local Definition X := if keep_left then S0 else R.
Local Definition X' := if keep_left then S0' else R'.
Local Definition l := mp P X (leg i S0 R).
Local Definition l' := mp P' X' (leg i S0' R').
Local Definition q := if keep_left then id_ S0 else d.
Local Definition q' := if keep_left then id_ S0' else d'.
Local Definition m := if keep_left then w else z.
Local Definition law :=
  if keep_left then thn cell (one_l cell w) (turn cell (one_r cell w)) else tail_over.
Local Definition source := eqn S0 X (tm q) (tm (cmp delta l))
  (pair_leg i S0 R S0 (unit_ star S0) (tm d)).
Local Definition target := eqn S0' X' (tm q') (tm (cmp delta' l'))
  (pair_leg i S0' R' S0' (unit_ star S0') (tm d')).
Local Definition over := eqn P X' (tm (cmp l m)) (tm (cmp k l'))
  (pair_leg i S0' R' P (comp P S0 (leg 3 S0 R) S0' (tm w))
    (comp P R (leg 4 S0 R) R' (tm z))).
Local Definition coordinate :=
  path cell (assoc cell delta k l')
    [pre_ cell delta (turn cell over); turn cell (assoc cell delta l m);
      post_ cell (turn cell source) m; law; pre_ cell w target;
      turn cell (assoc cell w delta' l')].
End Coordinate.

Definition product_diagonal_map :=
  subst_tm BinaryProductMaps.binary_product_map_comparison
    (subs [S0'; R'; S0; lhs (coordinate true); lhs (coordinate false);
      tm left; tm right; pf (coordinate true); pf (coordinate false)]).
Definition product_diagonal_map_type := eqv (hom S0 P') (tm left) (tm right).
Theorem product_diagonal_map_ok :
  ok_tm K bare_kernel product_diagonal_map_context product_diagonal_map product_diagonal_map_type.
Proof. refine (snd (checks_sound K bare_kernel 70 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition label_product_map_context : Ctx K :=
  ctx_of [star; star; star; star; ob 0 2; ob 1 3].
Theorem label_product_map_ok :
  ok_tm K bare_kernel label_product_map_context (tm k) (hom P P').
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions product_diagonal_map_ok.
Print Assumptions label_product_map_ok.
