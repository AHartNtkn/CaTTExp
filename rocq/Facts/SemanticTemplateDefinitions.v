(* Selection, transport and endpoint rows of a coherence template. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import PieceFillers PlanarImageFunctor PlanarImageRows PlanarMapValues
  PlanarSemanticAction PlanarSemanticDiagram PlanarStructureMaps PlanarUniformAction TypedEqualityTowers TypedPieceFrames.
Import ListNotations.

Section Template.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Local Abbreviation cells cut := (connected_piece_cells D T ambient _ cut).
Local Abbreviation typed cut := (Logic.proj1 (connected_subtree_properties D T _ cut) ambient).
Local Abbreviation top cut := (PieceFillers.kernel_top D T _ ambient cut).
Local Abbreviation identity cut := (TypedEqualityTowers.piece_identity Γ T _ ambient cut).

Definition selected_template_filler g B l r C (cut : connected_subtree C T) bound
    (x y : cells cut g bound (levels B)) (w : cells cut g bound (S (levels B))) : Prop :=
  base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
  value_of D xs l (top cut g bound _ x) /\ value_of D xs r (top cut g bound _ y) /\
  piece_lower_boundary Γ T C ambient cut g bound B x /\
  piece_lower_boundary Γ T C ambient cut g bound B y /\
  piece_cell_filler D C (typed cut) g bound (levels B) x y w /\
  forall w', piece_cell_filler D C (typed cut) g bound (levels B) x y w' ->
    piece_cell_equal D C (typed cut) g bound _ w w'.

Inductive semantic_template_value : ty -> list gcell -> Prop :=
| template_map ins out (f : planar_map D T ins out) :
    (forall h, planar_map_equal D T ins out f h) ->
    semantic_template_value (maps (map var ins) (var out)) (planar_map_chain D T ins out f)
| template_filler g B l r C (cut : connected_subtree C T) bound
    (x y : cells cut g bound (levels B)) (w : cells cut g bound (S (levels B))) :
    selected_template_filler g B l r C cut bound x y w ->
    semantic_template_value (cell To g B l r) (top cut g bound _ w)
| template_object_identity g X :
    In X xs -> D X = star ->
    semantic_template_value (cell Eq g star (var X) (var X)) []
| template_piece_identity h B l r C (cut : connected_subtree C T) g bound n (x y : cells cut g bound n) :
    equality_piece_values Γ T C ambient cut g bound B l r n x y ->
    piece_cell_equal D C (typed cut) g bound n x y ->
    semantic_template_value (cell Eq h B l r) (top cut g bound _ (identity cut g bound n x)).
End Template.

Section Transport.
Context (Γ : list ty) (E : look) (T U : tree) (ambient : planar (tyat Γ) T) (target : planar E U).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (ys : list nat)
  (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys).
Context (rho : nat -> nat).
Local Abbreviation target_distinct := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation maps_of := (planar_structure_map D E T U ambient target target_distinct rho).
Local Abbreviation mapped := (structure_map_maps D E T U ambient target target_distinct rho).
Local Abbreviation acted := (structure_map_pieces D E T U ambient target target_distinct rho).
Local Abbreviation source_cut := (connected_piece_cells D T ambient).
Local Abbreviation target_cut := (connected_piece_cells E U target).

Inductive semantic_template_transport (F : maps_of) : ty -> list gcell -> list gcell -> Prop :=
| transport_template_map ins out (f : planar_map D T ins out) (h : planar_map E U (map rho ins) (rho out)) :
    (forall other, planar_map_equal D T ins out f other) -> mapped F ins out f h ->
    semantic_template_transport F (maps (map var ins) (var out))
      (planar_map_chain D T ins out f) (planar_map_chain E U (map rho ins) (rho out) h)
| transport_template_filler B l r g S V cut cut' bound bound'
    (left right : source_cut S cut g bound (levels B))
    (x : source_cut S cut g bound (Datatypes.S (levels B)))
    (y : target_cut V cut' g bound' (Datatypes.S (levels B))) :
    selected_template_filler Γ T ambient g B l r S cut bound left right x ->
    planar_cut_image U S V rho ->
    acted F S V cut cut' g bound bound' (Datatypes.S (levels B)) x y ->
    semantic_template_transport F (cell To g B l r)
      (PieceFillers.kernel_top D T S ambient cut g bound _ x)
      (PieceFillers.kernel_top E U V target cut' g bound' _ y)
| transport_template_object_identity g X
    (cut : connected_subtree (Edge X) T) (cut' : connected_subtree (Edge (rho X)) U) :
    In X xs -> D X = star ->
    mapped F [X] X (planar_edge_map D T X cut) (planar_edge_map E U (rho X) cut') ->
    semantic_template_transport F (cell Eq g star (var X) (var X)) [] []
| transport_template_piece_identity h B l r g S V cut cut' bound bound' n
    (x source_right : source_cut S cut g bound n) (y : target_cut V cut' g bound' n) :
    equality_piece_values Γ T S ambient cut g bound B l r n x source_right ->
    piece_cell_equal D S (Logic.proj1 (connected_subtree_properties D T S cut) ambient) g bound n x source_right ->
    planar_cut_image U S V rho ->
    acted F S V cut cut' g bound bound' (Datatypes.S n)
      (planar_piece_identity D T S ambient cut g bound n x)
      (planar_piece_identity E U V target cut' g bound' n y) ->
    semantic_template_transport F (cell Eq h B l r) [] [].
End Transport.

Section Selected.
Context (Γ : list ty) (E : look) (T U : tree) (ambient : planar (tyat Γ) T) (target : planar E U).
Context (ys : list nat) (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys) (rho : nat -> nat).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Local Abbreviation target_distinct := (Permutation_NoDup (Permutation_sym names') distinct').
Context (F : planar_structure_map D E T U ambient target target_distinct rho).
Local Abbreviation transport := (semantic_template_transport Γ E T U ambient target ys names' distinct' rho F).
Local Abbreviation read := (semantic_piece_row D T).
Local Abbreviation rows := (nat -> bool -> list gcell).

Inductive selected_transport_endpoints :
    forall A z w, transport A z w -> tm -> tm -> ty -> rows -> rows -> Prop :=
| selected_object_endpoints g X cut cut' declared object acted :
    selected_transport_endpoints _ _ _
      (transport_template_object_identity Γ E T U ambient target ys names' distinct' rho F g X cut cut'
        declared object acted) (var X) (var X) star (point_rows [GE X]) (point_rows [GE X])
| selected_filler_endpoints B l r g S V cut cut' bound bound' left right x y chosen profile acted :
    selected_transport_endpoints _ _ _
      (transport_template_filler Γ E T U ambient target ys names' distinct' rho F B l r g S V cut cut' bound bound'
        left right x y chosen profile acted) l r B
      (read S ambient cut g bound _ left) (read S ambient cut g bound _ right)
| selected_identity_endpoints h B l r g S V cut cut' bound bound' n x right y values equal profile acted :
    selected_transport_endpoints _ _ _
      (transport_template_piece_identity Γ E T U ambient target ys names' distinct' rho F h B l r g S V cut cut'
        bound bound' n x right y values equal profile acted) l r B
      (read S ambient cut g bound n x) (read S ambient cut g bound n right).
End Selected.
