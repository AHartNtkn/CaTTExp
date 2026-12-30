(* Ordered map and piece actions on a named planar presentation. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import Nu PlanarMaps PlanarPieces PlanarRowReadout.
Import ListNotations.

Definition planar_edge_map D T X (cut : connected_subtree (Edge X) T) :
    planar_map D T [X] X.
Proof.
  refine {| planar_map_tree := Edge X; planar_map_connected := cut;
    planar_map_inputs := eq_refl; planar_map_output := eq_refl;
    planar_map_labels := fun a => a |}.
  intros V occurrence. inversion occurrence.
Defined.

Definition planar_map_action D E T U rho v ins out
    (f : planar_map D T ins out) (h : planar_map E U (map rho ins) (rho out)) : Prop :=
  planar_map_chain E U (map rho ins) (rho out) h =
    flat_map (image v) (planar_map_chain D T ins out f).

Definition planar_cut_image (U S V : tree) (rho : nat -> nat) : Prop :=
  connected_subtree V U /\ tree_inputs V = map rho (tree_inputs S) /\ root V = rho (root S).

Section PieceOperations.
Context (D : look) (T S : tree) (ambient : planar D T) (cut : connected_subtree S T).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation points := (cells 0).

Definition planar_piece_face n k side (x : cells n) : cells k :=
  (fst x, nu_face K n k side (snd x)).

Definition planar_piece_identity n (x : cells n) : cells (Datatypes.S n) :=
  (fst x, nu_identity K n (snd x)).

Definition planar_piece_matches n k (x y : cells n) : Prop :=
  fst x = fst y /\ matches K k (proj1_sig (snd x)) (proj1_sig (snd y)).

Definition planar_piece_compose n k below (x y : cells n)
    (matching : planar_piece_matches n k x y) : cells n :=
  (fst x, nu_compose K n k below (snd x) (snd y) (proj2 matching)).

Definition piece_point_chain (x : points) : list gcell :=
  piece_basis_chain D S typed g (fst x) (proj1_sig (snd x) 0 false).

Definition map_represents_piece_point (f : planar_map D T (tree_inputs S) (root S))
    (p : points) : Prop :=
  planar_map_chain D T (tree_inputs S) (root S) f =
    piece_point_chain p.
End PieceOperations.

Section Action.
Context (D E : look) (T U S V : tree)
  (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)).
Context (v : nat -> list gcell).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation cells' := (connected_piece_cells E U target V cut' g bound').
Local Abbreviation read := (semantic_piece_row D T S ambient cut g bound).
Local Abbreviation read' := (semantic_piece_row E U V target cut' g bound').

Definition planar_piece_action n (x : cells n) (y : cells' n) : Prop :=
  forall i side, Permutation (read' n y i side) (flat_map (image v) (read n x i side)).
End Action.
