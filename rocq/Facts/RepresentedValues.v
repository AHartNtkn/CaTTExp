(* Geometric representatives, including the carriers of equality identities. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarMaps PlanarPieces PlanarRowReadout.
Import ListNotations.

Section Piece.
Context (Γ : list ty) (T C : tree).
Local Abbreviation D := (tyat Γ).
Local Abbreviation names := (seq 0 (length Γ)).
Local Abbreviation xs := names.
Context (ambient : planar D T) (cut : connected_subtree C T).
Context (g : nat) (bound : g <= length (tree_inputs C)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T C cut) ambient).
Local Abbreviation K := (piece_complex D C typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient C cut g bound).
Local Abbreviation top := (kernel_top D T C ambient cut g bound).
Local Abbreviation equal := (piece_cell_equal D C typed g bound).

Fixpoint piece_lower_boundary B : cells (levels B) -> Prop :=
  match B as A return cells (levels A) -> Prop with
  | maps _ _ => fun _ => True
  | cell To h A a b => fun w =>
      h = g /\ exists x y : cells (levels A),
        value_of D names a (top _ x) /\ value_of D names b (top _ y) /\
        piece_lower_boundary A x /\ piece_lower_boundary A y /\
        piece_cell_filler D C typed g bound (levels A) x y w
  | _ => fun _ => False
  end.

Definition certified_piece_value B t (x : cells (levels B)) : Prop :=
  value_of D xs t (top _ x) /\ piece_lower_boundary B x.

Definition piece_identity n (x : cells n) : cells (S n) :=
  (fst x, nu_identity K n (snd x)).

(* An equality step retains the component and all rows of its endpoint
   values. The object step starts at the edge map, whose top chain is
   the edge itself; the raw equality witness for an object is empty. *)
Inductive equality_piece_values : ty -> tm -> tm -> forall n, cells n -> cells n -> Prop :=
| equality_map_values l r (x y : cells 0) :
    value_of D xs l (top 0 x) -> value_of D xs r (top 0 y) ->
    equality_piece_values (maps (map var (tree_inputs C)) (var (root C))) l r 0 x y
| equality_directed_values B a b l r (x y : cells (S (levels B))) :
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) ->
    piece_lower_boundary (cell To g B a b) x ->
    piece_lower_boundary (cell To g B a b) y ->
    value_of D xs l (top (S (levels B)) x) -> value_of D xs r (top (S (levels B)) y) ->
    equality_piece_values (cell To g B a b) l r (S (levels B)) x y
| equality_object_identities X l r (edge : cells 0) :
    C = Edge X -> g = 0 ->
    value_of D xs (var X) [GE X] -> top 0 edge = [GE X] ->
    value_of D xs l [] -> value_of D xs r [] ->
    equality_piece_values (cell Eq g star (var X) (var X)) l r 0 edge edge
| equality_cell_identities B a b l r n (x y : cells n) :
    equality_piece_values B a b n x y -> equal n x y ->
    value_of D xs l [] -> value_of D xs r [] ->
    equality_piece_values (cell Eq g B a b) l r (S n) (piece_identity n x) (piece_identity n y).
End Piece.

Section Representatives.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).

Inductive represented_term_value : tm -> ty -> list gcell -> Prop :=
| represented_object X :
    In X xs -> D X = star ->
    represented_term_value (var X) star [GE X]
| represented_map t ins out (f : planar_map D T ins out) :
    value_of D xs t (planar_map_chain D T ins out f) ->
    represented_term_value t (maps (map var ins) (var out)) (planar_map_chain D T ins out f)
| represented_directed t g B l r S (cut : connected_subtree S T)
    (bound : g <= length (tree_inputs S))
    (x : connected_piece_cells D T ambient S cut g bound (levels (cell To g B l r))) :
    base_of (view B) = Some (map var (tree_inputs S), var (root S)) ->
    certified_piece_value Γ T S ambient cut g bound (cell To g B l r) t x ->
    represented_term_value t (cell To g B l r) (kernel_top D T S ambient cut g bound _ x)
| represented_equality t h B l r S (cut : connected_subtree S T)
    (bound : h <= length (tree_inputs S)) n
    (x y : connected_piece_cells D T ambient S cut h bound n) :
    equality_piece_values Γ T S ambient cut h bound (cell Eq h B l r) t t n x y ->
    represented_term_value t (cell Eq h B l r) [].
End Representatives.
