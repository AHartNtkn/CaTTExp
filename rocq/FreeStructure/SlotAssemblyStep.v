From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisAtoms Nu PlanarPieces SlotGeometry
  SlotPlugging SlotAssemblyOrder SlotAtomLabels SlotAtomOperations SlotScheduledAtoms
  SlotAssemblyChoices SlotGeneration.
Import ListNotations.

Definition slot_atom_zero_cell D T typed gap bound a (table : table (piece_complex D T typed gap))
    fixed (atom : basis_atom (piece_complex D T typed gap) a table) (zero : dc_degree a = 0) :
    piece_cells D T typed gap bound 0 :=
  (fixed, exist _ table (eq_rect (dc_degree a) (fun n => nu_cell (piece_complex D T typed gap) n table)
    (atom_cell _ _ _ atom) 0 zero)).

Lemma named_slot_atom_zero_point D T typed gap bound a table fixed atom zero labels :
  NoDup (tree_vars T) -> named_slot_atom D T typed gap a fixed labels ->
  named_slot_point D T typed gap bound (slot_atom_zero_cell D T typed gap bound a table fixed atom zero) labels.
Proof.
  intros distinct named. eapply named_slot_atom_as_point; [exact distinct|exact atom|exact zero|exact named].
Qed.

Section Step.
Context (D : look) (insert old new : tree)
  (it : planar D insert) (ot : planar D old) (nt : planar D new)
  (slot : slot_context insert old new)
  (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new)).

Definition named_graft_exists labels og ob n (outer : piece_cells D old ot og ob n)
  ig ib m (inner : piece_cells D insert it ig ib m) :=
  exists ng (nb : ng <= length (tree_inputs new)) k (result : piece_cells D new nt ng nb k) c,
    geometric_atom_graft D insert old new it ot nt slot outer_distinct inner_distinct distinct
      og ob n outer ig ib m inner ng nb k result /\
    basis_atom (piece_complex D new nt ng) c (proj1_sig (snd result)) /\
    named_slot_atom D new nt ng c (fst result) labels /\ dc_degree c = k.

Theorem named_graft_choose labels og ob ig ib a b x y ofix ifix
    (xa : basis_atom (piece_complex D old ot og) a x)
    (yb : basis_atom (piece_complex D insert it ig) b y) :
  named_slot_atom D old ot og a ofix labels ->
  named_slot_atom D insert it ig b ifix labels ->
  (dc_degree a <> 0 -> dc_degree b <> 0 ->
    slot_neighbouring_gaps (length (slot_inputs (slot_context_left slot))) (length (tree_inputs insert)) og ig) ->
  let outer : piece_cells D old ot og ob (dc_degree a) := (ofix, exist _ x (atom_cell _ _ _ xa)) in
  let inner : piece_cells D insert it ig ib (dc_degree b) := (ifix, exist _ y (atom_cell _ _ _ yb)) in
  (exists zero, named_graft_exists labels og ob (dc_degree a) outer ig ib 0
    (slot_atom_zero_cell D insert it ig ib b y ifix yb zero)) \/
  (exists zero, named_graft_exists labels og ob 0 (slot_atom_zero_cell D old ot og ob a x ofix xa zero)
    ig ib (dc_degree b) inner) \/
  (dc_degree a <> 0 /\ dc_degree b <> 0 /\
    named_graft_exists labels og ob (dc_degree a) outer ig ib (dc_degree b) inner).
Proof.
  intros outer_named inner_named neighbour outer inner.
  destruct (Nat.eq_dec (dc_degree b) 0) as [inner_zero|inner_positive].
  - left. exists inner_zero. unfold named_graft_exists.
    eapply outer_named_atom_graft; [exact outer_named|].
    now apply named_slot_atom_zero_point.
  - destruct (Nat.eq_dec (dc_degree a) 0) as [outer_zero|outer_positive].
    + right. left. exists outer_zero. unfold named_graft_exists.
      eapply inner_named_atom_graft; [exact inner_named|].
      now apply named_slot_atom_zero_point.
    + right. right. repeat split; [exact outer_positive|exact inner_positive|].
      unfold named_graft_exists.
      eapply neighbouring_named_atom_graft; [exact outer_named|exact inner_named|].
      now apply neighbour.
Qed.
End Step.
