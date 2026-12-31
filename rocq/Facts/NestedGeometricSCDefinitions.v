(* Def 8 (§2). SC on the geometric rows of recursively evaluated terms. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces PlanarRowReadout.
From CaTTExp.Facts Require Import NestedSemanticValueDefinitions SemanticCoherence
  PlanarDiagramDefinitions.
Import ListNotations.

Section GeometricSC.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation table := (nat -> bool -> list gcell).
Local Definition rows_equal (a b : table) : Prop := (forall i side, Permutation (a i side) (b i side)).

(* Permutations preserve the multiplicities and the dimension of each row. *)
Definition nested_endpoint t (rows : table) : Prop :=
  exists z C result, nested_semantic_value_at_rows Γ T ambient t z C result /\ rows_equal result rows.

Definition nested_piece_boundary g B l r
    (P : forall C (typed : planar D C) (bound : g <= length (tree_inputs C)),
      piece_cells D C typed g bound (levels B) ->
      piece_cells D C typed g bound (levels B) -> Prop) : Prop :=
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells D T ambient C cut g bound (levels B)),
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
    nested_endpoint l (semantic_piece_row D T C ambient cut g bound _ x) /\
    nested_endpoint r (semantic_piece_row D T C ambient cut g bound _ y) /\
    P C typed bound x y.

Definition nested_geometric_SC (A : ty) : Prop :=
  match A with
  | star => False
  | maps inputs output =>
      exists ins out, inputs = map var ins /\ output = var out /\ unique_planar_map D T ins out
  | cell To g B l r =>
      nested_piece_boundary g B l r
        (fun C typed bound x y => unique_piece_filler Γ C typed g bound (levels B) x y)
  | cell Eq g B l r =>
      match B with
      | star => exists X, nested_endpoint l (point_rows [GE X]) /\
                          nested_endpoint r (point_rows [GE X])
      | maps _ _ =>
          nested_piece_boundary g B l r (fun C typed bound x y => piece_cell_equal D C typed g bound (levels B) x y)
      | cell To h _ _ _ =>
          nested_piece_boundary h B l r (fun C typed bound x y => piece_cell_equal D C typed h bound (levels B) x y)
      | cell Eq _ _ _ _ =>
          exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
            n (x y : connected_piece_cells D T ambient C cut g bound n),
            nested_endpoint l (semantic_piece_row D T C ambient cut g bound n x) /\
            nested_endpoint r (semantic_piece_row D T C ambient cut g bound n y) /\
            piece_cell_equal D C (Logic.proj1 (connected_subtree_properties D T C cut) ambient)
              g bound n x y
      end
  end.

End GeometricSC.
