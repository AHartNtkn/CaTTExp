(* Read every row from the same geometric witness that represents the term. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import ContractedSemanticValues PieceFillers PlanarImageRows PlanarMapValues
  PlanarSemanticDiagram TypedEqualityTowers TypedPieceCertificate.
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

Theorem represented_value_rows_exists t A z (represented : represented_term_value Γ T ambient t A z) :
  exists rows, represented_value_rows t A z represented rows.
Proof.
  destruct represented as [X declared object|u ins out f value|u g B l r S cut bound x profile certificate
    |u h B l r S cut bound n x y identity].
  - exists (point_rows [GE X]). apply represented_object_rows. reflexivity.
  - exists (point_rows (planar_map_chain D T ins out f)). apply represented_map_rows. reflexivity.
  - exists (semantic_piece_row D T S ambient cut g bound _ x). apply represented_directed_rows. reflexivity.
  - exists (semantic_piece_row D T S ambient cut h bound n x). apply represented_equality_rows. reflexivity.
Qed.

Lemma represented_value_rows_trans t A z (represented : represented_term_value Γ T ambient t A z) rows other :
  represented_value_rows t A z represented rows ->
  (forall i side, Permutation (rows i side) (other i side)) ->
  represented_value_rows t A z represented other.
Proof.
  intros first second. destruct first as [X declared object rows read|u ins out f value rows read|
    u g B l r S cut bound x profile certificate rows read|u h B l r S cut bound n x y identity rows read|
    u h B l r S cut bound n x y identity rows read].
  - apply represented_object_rows. intros i side. etransitivity; [apply read|apply second].
  - apply represented_map_rows. intros i side. etransitivity; [apply read|apply second].
  - apply represented_directed_rows. intros i side. etransitivity; [apply read|apply second].
  - apply represented_equality_rows. intros i side. etransitivity; [apply read|apply second].
  - apply represented_equality_right_rows. intros i side. etransitivity; [apply read|apply second].
Qed.
End Read.
