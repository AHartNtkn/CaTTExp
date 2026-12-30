From Stdlib Require Import Arith.PeanoNat ZArith.BinInt.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex GlobeComplex GlobeInterchanger Nu
  PlanarComplexOrder PlanarPieces TensorComposition TensorInterchanger.
From CaTTExp.Facts Require Import PieceFillers.
Import ListNotations.
Open Scope nat_scope.

Local Definition A := maps [var 0] (var 4).
Local Definition D (x : nat) : ty :=
  match x with
  | 1 | 3 => A
  | 2 => cell To 0 A (var 1) (var 3)
  | _ => star
  end.
Local Definition G := single_arrow_globe 1 2 3.
Local Definition T := Vertex G 0 4 [Edge 0].
Local Definition names := [4; 1; 2; 3; 0].
Local Definition typed_globe : globular D 0 A G.
Proof. constructor; [reflexivity|]. constructor; [constructor; reflexivity || constructor|reflexivity|constructor]. Defined.
Local Definition ambient : planar D T.
Proof.
  constructor; [reflexivity|apply Nat.le_0_l|exact typed_globe|].
  constructor; [constructor; reflexivity|constructor].
Defined.
Local Definition connected : connected_subtree T T.
Proof.
  constructor. constructor. constructor; [apply (cut_edge (Edge 0))|constructor].
Defined.
Local Definition gap_bound : 0 <= length (tree_inputs T) := Nat.le_0_l _.
Local Definition typed := proj1 (connected_subtree_properties D T T connected) ambient.
Local Definition K := piece_complex D T typed 0.
Local Definition point_left : dc_basis K := (exist _ 1 eq_refl, tt).
Local Definition point_right : dc_basis K := (exist _ 3 eq_refl, tt).
Local Definition src_0 : nu K 0 := basis_point K point_left eq_refl eq_refl.
Local Definition dst_0 : nu K 0 := basis_point K point_right eq_refl eq_refl.
Local Definition src := (tt, src_0) : connected_piece_cells D T ambient T connected 0 gap_bound 0.
Local Definition dst := (tt, dst_0) : connected_piece_cells D T ambient T connected 0 gap_bound 0.
Local Definition src_id := (tt, nu_identity K 0 src_0) :
  connected_piece_cells D T ambient T connected 0 gap_bound 1.
Local Definition dst_id := (tt, nu_identity K 0 dst_0) :
  connected_piece_cells D T ambient T connected 0 gap_bound 1.

Example does_compare_equal_labels :
  (if piece_basis_eq_dec D T typed 0 point_left point_left then true else false) = true.
Proof. vm_compute. reflexivity. Qed.

Example does_compare_different_labels :
  (if piece_basis_eq_dec D T typed 0 point_left point_right then true else false) = false.
Proof. vm_compute. reflexivity. Qed.

Example accepts_arrow :
  connected_piece_has_filler_b D T T ambient connected names 0 gap_bound 0 src dst = true.
Proof. vm_compute. reflexivity. Qed.

Example refuses_reverse_arrow :
  connected_piece_has_filler_b D T T ambient connected names 0 gap_bound 0 dst src = false.
Proof. vm_compute. reflexivity. Qed.

Example accepts_unique_identity :
  connected_piece_has_unique_filler_b D T T ambient connected names 0 gap_bound 1 src_id src_id = true.
Proof. vm_compute. reflexivity. Qed.

Example refuses_nonparallel_identities :
  connected_piece_has_unique_filler_b D T T ambient connected names 0 gap_bound 1 src_id dst_id = false.
Proof. vm_compute. reflexivity. Qed.
