(* Typed diagrams and the iterated rows of a declaration. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces PlanarRowReadout PlanarActions.
Import ListNotations.

Definition point_rows (value : list gcell) (i : nat) (_ : bool) :=
  match i with 0 => value | S _ => [] end.

Definition diagram_top (D : look) (rows : nat -> nat -> bool -> list gcell) (c : nat) :=
  rows c (levels (D c)) false.

Section Diagram.
Context (D E : look) (xs ys : list nat) (U : tree) (target : planar E U).
Context (rho : nat -> nat) (rows : nat -> nat -> bool -> list gcell).

Record planar_semantic_diagram : Prop := {
  diagram_object : forall X, In X xs -> D X = star ->
    In (rho X) ys /\ E (rho X) = star /\
    forall i side, rows X i side = point_rows [GE (rho X)] i side;
  diagram_map : forall c ins out, In c xs -> D c = maps (map var ins) (var out) ->
    exists f : planar_map E U (map rho ins) (rho out),
      forall i side, rows c i side =
        point_rows (planar_map_chain E U (map rho ins) (rho out) f) i side;
  diagram_cell : forall c g A a b ins out, In c xs ->
    D c = cell To g A (var a) (var b) -> base_of (view A) = Some (map var ins, var out) ->
    exists V (cut : connected_subtree V U) (bound : g <= length (tree_inputs V)),
      tree_inputs V = map rho ins /\ root V = rho out /\
      exists x : connected_piece_cells E U target V cut g bound (S (levels A)),
        (forall i side, rows c i side = semantic_piece_row E U V target cut g bound _ x i side) /\
        (forall i side,
          Permutation (rows a i side)
            (semantic_piece_row E U V target cut g bound _
              (planar_piece_face E U V target cut g bound _ (levels A) false x) i side)) /\
        (forall i side,
          Permutation (rows b i side)
            (semantic_piece_row E U V target cut g bound _
              (planar_piece_face E U V target cut g bound _ (levels A) true x) i side))
}.
End Diagram.

Fixpoint declaration_rows (A : ty) (c : nat) (ins : list nat) (i : nat) (side : bool) :
    list gcell :=
  match A with
  | star => point_rows [GE c] i side
  | maps _ _ => point_rows [GN c (map GE ins)] i side
  | cell _ _ B (var a) (var b) =>
      match Nat.compare i (S (levels B)) with
      | Lt => declaration_rows B (if side then b else a) ins i side
      | Datatypes.Eq => [GN c (map GE ins)]
      | Gt => []
      end
  | cell _ _ _ _ _ => []
  end.
