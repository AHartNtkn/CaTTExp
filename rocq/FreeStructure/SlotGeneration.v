From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms Nu PlanarPieces SlotGeometry
  SlotPlugging SlotAtomOperations.
Import ListNotations.

Section Graft.
Context (D : look) (insert old new : tree)
  (it : planar D insert) (ot : planar D old) (nt : planar D new)
  (slot : slot_context insert old new)
  (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new)).

Local Definition h := length (slot_inputs (slot_context_left slot)).
Local Definition arity := length (tree_inputs insert).

(* This relation records the actual geometric operation, including its word
   order and the fixed zero coordinates. Its indices carry the gap and
   dimension used by each input and output. *)
Inductive geometric_atom_graft :
    forall og ob n, piece_cells D old ot og ob n ->
    forall ig ib m, piece_cells D insert it ig ib m ->
    forall ng nb k, piece_cells D new nt ng nb k -> Prop :=
| atom_graft_outer og ob n x ig ib y nb :
    geometric_atom_graft og ob n x ig ib 0 y (outer_image slot og) nb n
      (slot_plug_outer D insert old new it ot nt slot ig og ib ob nb n x y
        outer_distinct inner_distinct distinct)
| atom_graft_inner og ob x ig ib m y nb :
    geometric_atom_graft og ob 0 x ig ib m y (inner_image slot ig) nb m
      (slot_plug_inner D insert old new it ot nt slot ig og ib ob nb m x y
        outer_distinct inner_distinct distinct)
| atom_graft_left ob n x ib m y nb :
    geometric_atom_graft h ob n x 0 ib m y h nb (n+m)
      (slot_plug_left_neighbour D insert old new it ot nt slot ib ob nb n m x y
        outer_distinct inner_distinct distinct)
| atom_graft_right ob n x ib m y nb :
    geometric_atom_graft (S h) ob n x arity ib m y (h+arity) nb (m+n)
      (slot_plug_right_neighbour D insert old new it ot nt slot ib ob nb n m x y
        outer_distinct inner_distinct distinct).

Theorem neighbouring_named_atom_graft labels og ob ig ib a b x y ofix ifix
    (xa : basis_atom (piece_complex D old ot og) a x)
    (yb : basis_atom (piece_complex D insert it ig) b y) :
  named_slot_atom D old ot og a ofix labels ->
  named_slot_atom D insert it ig b ifix labels ->
  slot_neighbouring_gaps h arity og ig ->
  let outer : piece_cells D old ot og ob (dc_degree a) := (ofix, exist _ x (atom_cell _ _ _ xa)) in
  let inner : piece_cells D insert it ig ib (dc_degree b) := (ifix, exist _ y (atom_cell _ _ _ yb)) in
  exists ng (nb : ng <= length (tree_inputs new)) k (result : piece_cells D new nt ng nb k) c,
    geometric_atom_graft og ob (dc_degree a) outer ig ib (dc_degree b) inner ng nb k result /\
    basis_atom (piece_complex D new nt ng) c (proj1_sig (snd result)) /\
    named_slot_atom D new nt ng c (fst result) labels /\ dc_degree c = k.
Proof.
  intros outer_named inner_named [[-> ->]|[-> ->]] outer inner.
  - assert (bounds := slot_context_input_lengths insert old new slot).
    cbv zeta in bounds. fold h arity in bounds.
    assert (nb : h <= length (tree_inputs new)) by lia.
    destruct (slot_left_named_atom D insert old new it ot nt slot outer_distinct inner_distinct distinct labels
      ob ib nb a b x y ofix ifix xa yb outer_named inner_named) as (c & atom & named & degree).
    exists h, nb, (dc_degree a + dc_degree b),
      (slot_plug_left_neighbour D insert old new it ot nt slot ib ob nb (dc_degree a) (dc_degree b)
        outer inner outer_distinct inner_distinct distinct), c.
    split; [apply atom_graft_left|split; [exact atom|split; assumption]].
  - assert (bounds := slot_context_input_lengths insert old new slot).
    cbv zeta in bounds. fold h arity in bounds.
    assert (nb : h + arity <= length (tree_inputs new)) by lia.
    destruct (slot_right_named_atom D insert old new it ot nt slot outer_distinct inner_distinct distinct labels
      ob ib nb a b x y ofix ifix xa yb outer_named inner_named) as (c & atom & named & degree).
    exists (h + arity), nb, (dc_degree b + dc_degree a),
      (slot_plug_right_neighbour D insert old new it ot nt slot ib ob nb (dc_degree a) (dc_degree b)
        outer inner outer_distinct inner_distinct distinct), c.
    split; [apply atom_graft_right|split; [exact atom|split; assumption]].
Qed.

Theorem outer_named_atom_graft labels og ob ig ib a x fixed
    (xa : basis_atom (piece_complex D old ot og) a x)
    (inner : piece_cells D insert it ig ib 0) :
  named_slot_atom D old ot og a fixed labels ->
  named_slot_point D insert it ig ib inner labels ->
  let outer : piece_cells D old ot og ob (dc_degree a) := (fixed, exist _ x (atom_cell _ _ _ xa)) in
  exists ng (nb : ng <= length (tree_inputs new)) k (result : piece_cells D new nt ng nb k) c,
    geometric_atom_graft og ob (dc_degree a) outer ig ib 0 inner ng nb k result /\
    basis_atom (piece_complex D new nt ng) c (proj1_sig (snd result)) /\
    named_slot_atom D new nt ng c (fst result) labels /\ dc_degree c = k.
Proof.
  intros named_atom named_point outer.
  pose (nb := outer_image_bound insert old new slot og ob).
  destruct (slot_outer_named_atom D insert old new it ot nt slot outer_distinct inner_distinct distinct labels
    ig og ib ob nb a x fixed xa inner named_atom named_point) as (c & atom & named & degree).
  exists (outer_image slot og), nb, (dc_degree a),
    (slot_plug_outer D insert old new it ot nt slot ig og ib ob nb (dc_degree a)
      outer inner outer_distinct inner_distinct distinct), c.
  split; [apply atom_graft_outer|split; [exact atom|split; assumption]].
Qed.

Theorem inner_named_atom_graft labels og ob ig ib a x fixed
    (xa : basis_atom (piece_complex D insert it ig) a x)
    (outer : piece_cells D old ot og ob 0) :
  named_slot_atom D insert it ig a fixed labels ->
  named_slot_point D old ot og ob outer labels ->
  let inner : piece_cells D insert it ig ib (dc_degree a) := (fixed, exist _ x (atom_cell _ _ _ xa)) in
  exists ng (nb : ng <= length (tree_inputs new)) k (result : piece_cells D new nt ng nb k) c,
    geometric_atom_graft og ob 0 outer ig ib (dc_degree a) inner ng nb k result /\
    basis_atom (piece_complex D new nt ng) c (proj1_sig (snd result)) /\
    named_slot_atom D new nt ng c (fst result) labels /\ dc_degree c = k.
Proof.
  intros named_atom named_point inner.
  pose (nb := inner_image_bound insert old new slot ig ib).
  destruct (slot_inner_named_atom D insert old new it ot nt slot outer_distinct inner_distinct distinct labels
    ig og ib ob nb a x fixed xa outer named_atom named_point) as (c & atom & named & degree).
  exists (inner_image slot ig), nb, (dc_degree a),
    (slot_plug_inner D insert old new it ot nt slot ig og ib ob nb (dc_degree a)
      outer inner outer_distinct inner_distinct distinct), c.
  split; [apply atom_graft_inner|split; [exact atom|split; assumption]].
Qed.
End Graft.
