(* What it means to transport a full represented value along a substitution. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PieceReindex PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import CoherenceEvalRank ContractedSemanticValues PlanarMapSubstitution
  PlanarMapValues PlanarStructureMaps PlanarUniformAction TypedEqualityTowers TypedPieceCertificate.
Import ListNotations.

Section Typed.
Context (Σ : list opaque) (Θ Γ : list ty) (s : list tm)
  (T U : tree) (ambient : planar (tyat Θ) T) (target : planar (tyat Γ) U).
Local Abbreviation D := (tyat Θ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Θ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation f := (at_ s).
Local Abbreviation rho := (coherence_object_images s).
Context (names' : Permutation (tree_vars U) ys).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') (seq_NoDup (length Γ) 0)).
Local Abbreviation structure_map := (planar_structure_map D E T U ambient target en rho).
Local Abbreviation maps_of := (structure_map_maps D E T U ambient target en rho).
Local Abbreviation pieces := (structure_map_pieces D E T U ambient target en rho).

Definition represents_substitution_totally_on_objects : Prop :=
  forall X, In X xs -> D X = star ->
    represented_term_value Γ U target (sub f (var X)) star [GE (rho X)].

Definition represents_substitution_totally_on_maps (F : structure_map) : Prop :=
  forall ins out (x : planar_map D T ins out) t,
    derivable Σ (j_tm Θ t (maps (map var ins) (var out))) -> operation_free t ->
    value_of D xs t (planar_map_chain D T ins out x) ->
    exists y, maps_of F ins out x y /\
      represented_term_value Γ U target (sub f t) (sub_ty f (maps (map var ins) (var out)))
        (planar_map_chain E U (map rho ins) (rho out) y).

Definition represents_substitution_totally_on_directed (F : structure_map) : Prop :=
  forall S cut g bound B l r t
    (x : connected_piece_cells D T ambient S cut g bound (levels (cell To g B l r))),
    derivable Σ (j_tm Θ t (cell To g B l r)) -> operation_free t ->
    base_of (view B) = Some (map var (tree_inputs S), var (root S)) ->
    certified_piece_value Θ T S ambient cut g bound (cell To g B l r) t x ->
    exists V (cut' : connected_subtree V U) bound'
      (y : connected_piece_cells E U target V cut' g bound' (levels (sub_ty f (cell To g B l r)))),
      planar_cut_image U S V rho /\
      certified_piece_value Γ U V target cut' g bound' (sub_ty f (cell To g B l r)) (sub f t) y /\
      pieces F S V cut cut' g bound bound' _ x
        (reindex_piece E U V target cut' g bound' _ _ (CoherenceEvalRank.sub_levels f (cell To g B l r)) y).

Definition transports_equality_piece_values (F : structure_map) S cut g bound A l r n
    (x y : connected_piece_cells D T ambient S cut g bound n) : Prop :=
  exists V (cut' : connected_subtree V U) bound' n'
    (x' y' : connected_piece_cells E U target V cut' g bound' n')
    (dimension : n' = n),
    planar_cut_image U S V rho /\
    equality_piece_values Γ U V target cut' g bound' (sub_ty f A) (sub f l) (sub f r) n' x' y' /\
    pieces F S V cut cut' g bound bound' n x
      (reindex_piece E U V target cut' g bound' n' n dimension x') /\
    pieces F S V cut cut' g bound bound' n y
      (reindex_piece E U V target cut' g bound' n' n dimension y').

Definition represents_substitution_totally_on_equality_pieces (F : structure_map) : Prop :=
  forall S cut g bound A l r n
    (x y : connected_piece_cells D T ambient S cut g bound n),
    derivable Σ (j_tm Θ l A) -> derivable Σ (j_tm Θ r A) ->
    operation_free l -> operation_free r ->
    equality_piece_values Θ T S ambient cut g bound A l r n x y ->
    transports_equality_piece_values F S cut g bound A l r n x y.

Definition represents_substitution_totally_on_equality_terms (F : structure_map) : Prop :=
  forall S cut h bound B l r t n
    (x y : connected_piece_cells D T ambient S cut h bound n),
    derivable Σ (j_tm Θ t (cell Eq h B l r)) -> operation_free t ->
    equality_piece_values Θ T S ambient cut h bound (cell Eq h B l r) t t n x y ->
    transports_equality_piece_values F S cut h bound (cell Eq h B l r) t t n x y /\
    represented_term_value Γ U target (sub f t) (sub_ty f (cell Eq h B l r)) [].
End Typed.
