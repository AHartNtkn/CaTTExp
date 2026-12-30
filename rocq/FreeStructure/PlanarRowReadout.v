(* Read names and kernel rows from a planar map or component table. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex PlanarMaps PlanarPieces.
Import ListNotations.

Fixpoint relabel (label : nat -> nat) (T : tree) : gcell :=
  match T with
  | Edge X => GE X
  | Vertex _ _ Y Ts => GN (label Y) (map (relabel label) Ts)
  end.

Fixpoint fixed_basis_names D vs : forall typed,
    fixed_basis (vertex_complexes D vs typed) -> list nat :=
  match vs as vs return forall typed, fixed_basis (vertex_complexes D vs typed) -> list nat with
  | [] => fun _ _ => []
  | V :: vs => fun typed a =>
      vertex_basis_name D V (Forall_inv typed) (proj1_sig (fst a)) ::
      fixed_basis_names D vs (Forall_inv_tail typed) (snd a)
  end.

Fixpoint merged_names g (entries : list (nat * tree)) (fixed active : list nat) : list nat :=
  match entries with
  | [] => []
  | (i, V) :: entries =>
      if has_shape V then
        if i =? g then hd 0 active :: merged_names g entries fixed (tl active)
        else hd 0 fixed :: merged_names g entries (tl fixed) active
      else hd 0 (vertex_variables V) :: merged_names g entries fixed active
  end.

Fixpoint indexed_assignment {A} (key : A -> nat) entries labels x :=
  match entries, labels with
  | p :: entries, c :: labels => if x =? key p then c else indexed_assignment key entries labels x
  | _, _ => 0
  end.

Definition piece_label_assignment D T (typed : planar D T) g fixed active : nat -> nat :=
  indexed_assignment (fun p => root (snd p)) (gap_vertices T)
    (merged_names g (gap_vertices T)
      (fixed_basis_names D (gap_fixed T g) (gap_fixed_typed D T g typed) fixed)
      (piece_basis_names D T typed g active)).

Definition piece_basis_generator D T (typed : planar D T) g fixed active : gcell :=
  relabel (piece_label_assignment D T typed g fixed active) T.

Definition piece_basis_chain D T (typed : planar D T) g fixed
    (chain : list (dc_basis (piece_complex D T typed g))) : list gcell :=
  map (piece_basis_generator D T typed g fixed) chain.

Definition planar_map_chain D T ins out (f : planar_map D T ins out) : list gcell :=
  [relabel (planar_map_labels f) (planar_map_tree f)].

Section Rows.
Context (D : look) (T S : tree) (ambient : planar D T) (cut : connected_subtree S T).
Context (g : nat) (bound : g <= length (tree_inputs S)).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).

Definition semantic_piece_row n (x : cells n) i side : list gcell :=
  piece_basis_chain D S typed g (fst x) (proj1_sig (snd x) i side).

Context (k : nat).
Definition kernel_top (x : cells k) : list gcell :=
  piece_basis_chain D S typed g (fst x) (proj1_sig (snd x) k false).
End Rows.
