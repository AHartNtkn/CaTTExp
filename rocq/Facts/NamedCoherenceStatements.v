(* The named identity and total-cell cases of coherence in planar pieces. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarMaps PlanarPieces TotalMap.
From CaTTExp.Facts Require Import NestedGeometricSCDefinitions PieceFillers PlanarImageFunctor
  PlanarImageRows PlanarMapValues PlanarSemanticAction SemanticCoherence TotalPieceTables TypedEqualityTowers.
Import ListNotations.

Definition object_identity_case : Prop :=
  forall Γ T (ambient : planar (tyat Γ) T),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    Permutation (tree_vars T) xs ->
    forall X, In X xs -> D X = star ->
    exists cut : connected_subtree (Edge X) T,
      let identity := planar_edge_map D T X cut in
      planar_map_chain D T [X] X identity = [GE X] /\
      (forall f, planar_map_equal D T [X] X identity f) /\
      semantic_SC Γ T ambient (maps [var X] (var X)) /\
      the_cell D xs (maps [var X] (var X)) [GE X] /\
      semantic_SC Γ T ambient (cell Eq 0 star (var X) (var X)) /\
      nested_geometric_SC Γ T ambient (maps [var X] (var X)) /\
      nested_geometric_SC Γ T ambient (cell Eq 0 star (var X) (var X)).

(* The comparison is at the full component cell, including any identity
   carrier at an equality type. *)
Definition piece_identity_case : Prop :=
  forall Γ T (ambient : planar (tyat Γ) T),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    Permutation (tree_vars T) xs ->
    forall C (cut : connected_subtree C T) g (bound : g <= length (tree_inputs C)) A t u n
      (x y : connected_piece_cells D T ambient C cut g bound n),
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    equality_piece_values Γ T C ambient cut g bound A t u n x y ->
    piece_cell_equal D C typed g bound n x y ->
    let identity := planar_piece_identity D T C ambient cut g bound n x in
    piece_cell_filler D C typed g bound n x y identity /\
    (forall w, piece_cell_filler D C typed g bound n x y w ->
      piece_cell_equal D C typed g bound (S n) w identity) /\
    PieceFillers.kernel_top D T C ambient cut g bound (S n) identity = [] /\
    semantic_SC Γ T ambient (cell Eq g A t u) /\
    match A with
    | maps _ _ | cell To _ _ _ _ =>
        semantic_SC Γ T ambient (cell To g A t u) /\
        the_cell D xs (cell To g A t u) []
    | _ => True
    end.

(* For maps and directed cells, the annotation names the same profile
   and degree as the two points. Equality types retain their carrier rows. *)
Definition nested_piece_identity_case : Prop :=
  forall Σ Γ T (ambient : planar (tyat Γ) T),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    definitions_ok Σ -> Permutation (tree_vars T) xs ->
    forall C (cut : connected_subtree C T) g (bound : g <= length (tree_inputs C)) A t u n
      (x y : connected_piece_cells D T ambient C cut g bound n),
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    derivable Σ (j_ty Γ (cell Eq g A t u)) -> operation_free_ty (cell Eq g A t u) ->
    (match A with
     | star => False
     | maps _ _ | cell To _ _ _ _ =>
         levels A = n /\ base_of (view A) = Some (map var (tree_inputs C), var (root C))
     | cell Eq _ _ _ _ => True
     end) ->
    nested_endpoint Γ T ambient t (semantic_piece_row D T C ambient cut g bound n x) ->
    nested_endpoint Γ T ambient u (semantic_piece_row D T C ambient cut g bound n y) ->
    piece_cell_equal D C typed g bound n x y ->
    let identity := planar_piece_identity D T C ambient cut g bound n x in
    piece_cell_filler D C typed g bound n x y identity /\
    (forall w, piece_cell_filler D C typed g bound n x y w ->
      piece_cell_equal D C typed g bound (S n) w identity) /\
    nested_geometric_SC Γ T ambient (cell Eq g A t u) /\
    match A with
    | maps _ _ | cell To _ _ _ _ => nested_geometric_SC Γ T ambient (cell To g A t u)
    | _ => True
    end.

Definition shapeless_total_map_case : Prop :=
  forall Γ T (ambient : planar (tyat Γ) T),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    Permutation (tree_vars T) xs -> shapeless T ->
    let ins := tree_inputs T in
    let out := root T in
    exists tau : planar_map D T ins out,
      planar_map_tree tau = T /\
      planar_map_chain D T ins out tau = [total_map T] /\
      (forall f, planar_map_equal D T ins out tau f) /\
      semantic_SC Γ T ambient (maps (map var ins) (var out)) /\
      the_cell D xs (maps (map var ins) (var out)) [total_map T] /\
      nested_geometric_SC Γ T ambient (maps (map var ins) (var out)).

Definition positive_total_cell_case : Prop :=
  forall Γ T (ambient : planar (tyat Γ) T),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    Permutation (tree_vars T) xs ->
    forall g, ~ shapeless T -> gap_fixed T g = [] ->
    let factors := gap_factors T g in
    let n := Nat.pred (vertices_height factors) in
    exists (cut : connected_subtree T T) (bound : g <= length (tree_inputs T)),
    let typed := Logic.proj1 (connected_subtree_properties D T T cut) ambient in
    let K := piece_complex D T typed g in
    let complexes := vertex_complexes D factors (gap_factors_typed D T g typed) in
    exists data : vertex_tables complexes,
      canonical_vertex_tables D factors (gap_factors_typed D T g typed) data /\
      vertex_tables_degree complexes data = S n /\
      exists tau : connected_piece_cells D T ambient T cut g bound (S n),
      proj1_sig (snd tau) = proj1_sig (tensor_vertex_tables complexes data) /\
      (forall i side, map (piece_basis_names D T typed g) (proj1_sig (snd tau) i side) =
        total_label_rows factors i side) /\
      (forall side i s, map (piece_basis_names D T typed g) (face K n side (proj1_sig (snd tau)) i s) =
        (if i <? n then total_label_rows factors i s
         else if i =? n then total_label_rows factors n side else [])) /\
      let left := planar_piece_face D T T ambient cut g bound (S n) n false tau in
      let right := planar_piece_face D T T ambient cut g bound (S n) n true tau in
      let top := PieceFillers.kernel_top D T T ambient cut g bound in
      piece_cell_filler D T typed g bound n left right tau /\
      (forall w, piece_cell_filler D T typed g bound n left right w ->
        piece_cell_equal D T typed g bound (S n) w tau) /\
      (forall A t u,
        base_of (view A) = Some (map var (tree_inputs T), var (root T)) ->
        levels A = n -> value_of D xs t (top n left) -> value_of D xs u (top n right) ->
        the_cell D xs (cell To g A t u) (top (S n) tau) /\
        forall Σ, definitions_ok Σ -> derivable Σ (j_ty Γ (cell To g A t u)) ->
          operation_free_ty (cell To g A t u) -> semantic_SC Γ T ambient (cell To g A t u)) /\
      (forall Σ A t u,
        definitions_ok Σ -> derivable Σ (j_ty Γ (cell To g A t u)) ->
        operation_free_ty (cell To g A t u) ->
        base_of (view A) = Some (map var (tree_inputs T), var (root T)) ->
        levels A = n ->
        nested_endpoint Γ T ambient t (semantic_piece_row D T T ambient cut g bound n left) ->
        nested_endpoint Γ T ambient u (semantic_piece_row D T T ambient cut g bound n right) ->
        nested_geometric_SC Γ T ambient (cell To g A t u)).

Definition total_cell_gap_classification : Prop :=
  forall T,
    shapeless T \/
    (exists g n, ~ shapeless T /\ gap_fixed T g = [] /\
      vertices_height (gap_factors T g) = S n /\ g <= length (tree_inputs T) /\
      forall h, gap_fixed T h = [] -> h = g) \/
    (~ shapeless T /\ forall g, gap_fixed T g <> []).
