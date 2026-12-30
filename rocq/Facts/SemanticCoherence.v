(* The geometric side condition on planar maps and connected pieces. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import PieceFillers TypedEqualityTowers TypedPieceFrames.

Section SemanticCoherence.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).

Definition semantic_piece_boundary g B l r
    (P : forall C (typed : planar D C) (bound : g <= length (tree_inputs C)),
      piece_cells D C typed g bound (levels B) ->
      piece_cells D C typed g bound (levels B) -> Prop) : Prop :=
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells D T ambient C cut g bound (levels B)),
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
    value_of D xs l (PieceFillers.kernel_top D T C ambient cut g bound _ x) /\
    value_of D xs r (PieceFillers.kernel_top D T C ambient cut g bound _ y) /\
    piece_lower_boundary Γ T C ambient cut g bound B x /\
    piece_lower_boundary Γ T C ambient cut g bound B y /\
    P C typed bound x y.

Definition unique_piece_filler C (typed : planar D C) g bound k
    (x y : piece_cells D C typed g bound k) : Prop :=
  exists w : piece_cells D C typed g bound (S k),
    piece_cell_filler D C typed g bound k x y w /\
    forall w', piece_cell_filler D C typed g bound k x y w' ->
      piece_cell_equal D C typed g bound (S k) w w'.

(* Compare the interpreted identity cells, with their lower boundary
   and component supplied by the equality tower. *)
Definition semantic_equality_tower g B l r : Prop :=
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    n (x y : connected_piece_cells D T ambient C cut g bound n),
    equality_piece_values Γ T C ambient cut g bound B l r n x y /\
    piece_cell_equal D C (Logic.proj1 (connected_subtree_properties D T C cut) ambient)
      g bound n x y.

Definition semantic_SC (A : ty) : Prop :=
  match A with
  | star => False
  | maps inputs target =>
      exists ins out, inputs = map var ins /\ target = var out /\ PlanarMaps.unique_planar_map D T ins out
  | cell To g B l r =>
      semantic_piece_boundary g B l r
        (fun C typed bound x y => unique_piece_filler C typed g bound (levels B) x y)
  | cell Eq g B l r =>
      match B with
      | star => exists x, l = var x /\ r = var x /\ In x xs /\ D x = star
      | cell Eq _ _ _ _ => semantic_equality_tower g B l r
      | maps _ _ =>
          semantic_piece_boundary g B l r
            (fun C typed bound x y => piece_cell_equal D C typed g bound (levels B) x y)
      | cell To h _ _ _ =>
          semantic_piece_boundary h B l r
            (fun C typed bound x y => piece_cell_equal D C typed h bound (levels B) x y)
      end
  end.
End SemanticCoherence.
