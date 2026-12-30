(* Transport the dimension index of a component cell in a planar piece. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces TensorComposition.

Section Piece.
Context (D : look) (T S : tree) (ambient : planar D T) (cut : connected_subtree S T).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).

Definition reindex_piece n m (same : n = m) (x : cells n) : cells m :=
  (fst x, reindex_nu K n m same (snd x)).
End Piece.
