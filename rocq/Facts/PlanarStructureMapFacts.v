(* The row of a planar map is unchanged by transport across its profile. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces PlanarRowReadout.
From CaTTExp.Facts Require Import PlanarStructureMaps.

Lemma map_to_piece_profile_chain E U V ins out inputs output f :
  planar_map_chain E U (tree_inputs V) (root V) (map_to_piece_profile E U V ins out inputs output f) =
  planar_map_chain E U ins out f.
Proof. now destruct inputs, output. Qed.
