(* The vertical pullback is covariant at its recorded source. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteParallelPlacement PlacesAmbientSyntax LastCommaCovariance
  RelativePlacementTransport VerticalCellPullback.
Import ListNotations.

Theorem vertical_cell_pullback_covariant es g k X B p :
  cov es [] None X -> cov es [] None B ->
  cov es [] None (vertical_cell_pullback g k X B p).
Proof.
  intros Xcov Bcov.
  pose proof (positive_cell_object_covariant es g k X Xcov) as source.
  pose proof (positive_cell_object_covariant es g k B Bcov) as target.
  assert (below : cov es [] None (cell_object g k B)).
  { destruct k as [|k]; [exact Bcov|]. now apply positive_cell_object_covariant. }
  unfold vertical_cell_pullback.
  apply covariance_of_pull.
  - exact (covariance_after_prefix [carrier] es _ source).
  - exact (covariance_after_prefix [canonical_first (cell_object g (S k) X); carrier] es _ below).
  - exact (covariance_after_prefix
      [canonical_second (cell_object g k B); canonical_first (cell_object g (S k) X); carrier] es _ target).
Qed.
