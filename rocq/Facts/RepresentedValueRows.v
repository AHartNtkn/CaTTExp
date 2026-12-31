(* Def 7 (§2). Read each row from the geometric witness that represents the term. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces PlanarRowReadout.
From CaTTExp.Facts Require Import RepresentedValues PlanarDiagramDefinitions.
Import ListNotations.

Section Read.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).

Inductive represented_value_rows : forall t A z, represented_term_value Γ T ambient t A z ->
    (nat -> bool -> list gcell) -> Prop :=
| represented_object_rows X declared object rows :
    (forall i side, Permutation (point_rows [GE X] i side) (rows i side)) ->
    represented_value_rows _ _ _
      (represented_object Γ T ambient X declared object) rows
| represented_map_rows t ins out (f : planar_map D T ins out) value rows :
    (forall i side, Permutation (point_rows (planar_map_chain D T ins out f) i side) (rows i side)) ->
    represented_value_rows _ _ _ (represented_map Γ T ambient t ins out f value) rows
| represented_directed_rows t g B l r S cut bound x profile certificate rows :
    (forall i side, Permutation (semantic_piece_row D T S ambient cut g bound _ x i side) (rows i side)) ->
    represented_value_rows _ _ _
      (represented_directed Γ T ambient t g B l r S cut bound x profile certificate) rows
| represented_equality_rows t g B l r S cut bound n x y identity rows :
    (forall i side, Permutation (semantic_piece_row D T S ambient cut g bound n x i side) (rows i side)) ->
    represented_value_rows _ _ _
      (represented_equality Γ T ambient t g B l r S cut bound n x y identity) rows
| represented_equality_right_rows t g B l r S cut bound n x y identity rows :
    (forall i side, Permutation (semantic_piece_row D T S ambient cut g bound n y i side) (rows i side)) ->
    represented_value_rows _ _ _
      (represented_equality Γ T ambient t g B l r S cut bound n x y identity) rows.
End Read.
