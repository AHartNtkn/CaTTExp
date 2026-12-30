(* Declaration extension and pointwise equality of intrinsic planar maps. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import NuStrictMaps PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import PlanarDeclarationRows PlanarImageRows PlanarMapValues PlanarStructureMaps.
Import ListNotations.

Section Extension.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U).
Context (distinct' : NoDup (tree_vars U)).
Context (rho : nat -> nat) (rows : nat -> nat -> bool -> list gcell).
Local Abbreviation structure_map := (planar_structure_map D E T U ambient target distinct' rho).
Local Abbreviation map_action := (structure_map_maps D E T U ambient target distinct' rho).
Local Abbreviation piece_action := (structure_map_pieces D E T U ambient target distinct' rho).

Record extends_planar_diagram (F : structure_map) : Prop := {
  extends_map_declarations : forall c ins out f f',
    In c (tree_vars T) -> D c = maps (map var ins) (var out) ->
    planar_map_chain D T ins out f = [GN c (map GE ins)] ->
    map_action F ins out f f' ->
    planar_map_chain E U (map rho ins) (rho out) f' = rows c 0 false;
  extends_cell_declarations : forall S V cut cut' g bound bound' n
    (x : connected_piece_cells D T ambient S cut g bound n)
    (y : connected_piece_cells E U target V cut' g bound' n) c,
    tree_inputs V = map rho (tree_inputs S) -> root V = rho (root S) ->
    In c (tree_vars T) ->
    base_of (view (D c)) = Some (map var (tree_inputs S), var (root S)) ->
    all_to (D c) -> 0 < n -> n = levels (D c) ->
    (forall i side, Permutation (semantic_piece_row D T S ambient cut g bound n x i side)
      (declaration_rows (D c) c (tree_inputs S) i side)) ->
    piece_action F S V cut cut' g bound bound' n x y ->
    forall i side, Permutation (semantic_piece_row E U V target cut' g bound' n y i side) (rows c i side)
}.
End Extension.

Section Equality.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U)
  (ys : list nat) (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys)
  (rho : nat -> nat).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').

(* Pointwise equality of the ordered maps and the aligned piece actions. *)
Definition diagram_structure_maps_equal
    (F G : planar_structure_map D E T U ambient target en rho) : Prop :=
  (forall ins out f h k,
    structure_map_maps D E T U ambient target en rho F ins out f h ->
    structure_map_maps D E T U ambient target en rho G ins out f k ->
    planar_map_equal E U (map rho ins) (rho out) h k) /\
  (forall S V cut cut' g bound bound' n x y z,
    tree_inputs V = map rho (tree_inputs S) -> root V = rho (root S) ->
    structure_map_pieces D E T U ambient target en rho F S V cut cut' g bound bound' n x y ->
    structure_map_pieces D E T U ambient target en rho G S V cut cut' g bound bound' n x z ->
    component_equal y z).
End Equality.
