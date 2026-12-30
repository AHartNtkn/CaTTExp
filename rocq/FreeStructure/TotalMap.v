(* A tree without shapes has a canonical total map. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces.

Definition shapeless T :=
  forall V, In V (tree_vertices T) -> has_shape V = false.

Fixpoint total_map (T : tree) : gcell :=
  match T with
  | Edge X => GE X
  | Vertex (Glob c _) _ _ Ts => GN c (map total_map Ts)
  end.
