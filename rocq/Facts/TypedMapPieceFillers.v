(* Map boundaries determine points of the common connected piece.
   A directed cell between them exists only within one component. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarPieces.
From CaTTExp.Facts Require Import AssignedCoherenceArguments KernelPieces PieceFillers
  PlanarMapSubstitution PlanarMapValues TypedArgumentCertificates TypedAssignedValues
  TypedPieceFillers TypedPieceFrames TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Theorem typed_parallel_maps_common_piece Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g ins out l r :
  g <= length ins ->
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l (maps (map var ins) (var out))) ->
  derivable Σ (j_tm Γ r (maps (map var ins) (var out))) ->
  operation_free l -> operation_free r ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells (tyat Γ) T ambient C cut g bound 0),
    tree_inputs C = ins /\ root C = out /\
    value_of (tyat Γ) (seq 0 (length Γ)) l (piece_point_chain (tyat Γ) T C ambient cut g bound x) /\
    value_of (tyat Γ) (seq 0 (length Γ)) r (piece_point_chain (tyat Γ) T C ambient cut g bound y).
Proof.
  intros gap checked typed_l typed_r free_l free_r.
  assert (pasted : pasting (tyat Γ) (seq 0 (length Γ))) by now exists T.
  destruct (typed_operation_free_assigned_value Σ Γ l _ checked pasted typed_l free_l)
    as (z & certified & inputs & output & same_inputs & same_output & map_z).
  apply PlanarMapSubstitution.map_var_names_injective in same_inputs. subst inputs.
  injection same_output as <-.
  pose proof map_z as shape.
  destruct shape as (G & _ & formed & _).
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  destruct (Logic.proj1 (kernel_piece_iff_connected_labels (tyat Γ) (seq 0 (length Γ))
    T G ins out ambient names distinct) formed) as (C & cut & inputs & output & _).
  subst ins out.
  destruct (piece_point_chain_complete (tyat Γ) T C ambient cut (seq 0 (length Γ))
    names distinct g gap z map_z) as (x & point_x).
  destruct (TypedPieceFrames.typed_map_point Σ Γ T C ambient cut names g gap checked r
    (conj typed_r free_r)) as (y & point_y).
  exists C, cut, gap, x, y. split; [reflexivity|]. split; [reflexivity|].
  split; [rewrite point_x; now apply assigned_value_is_value|exact point_y].
Qed.

Section MapBoundary.
Context (Σ : list opaque) (Γ : list ty) (T C : tree).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (ambient : planar D T) (cut : connected_subtree C T).
Context (names : Permutation (tree_vars T) xs).
Context (g : nat) (bound : g <= length (tree_inputs C)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T C cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient C cut g bound).
Local Abbreviation read := (piece_point_chain D T C ambient cut g bound).
Local Abbreviation A := (maps (map var (tree_inputs C)) (var (root C))).

Context (checked : definitions_ok Σ) (l r : tm).
Context (typed_l : derivable Σ (j_tm Γ l A)) (typed_r : derivable Σ (j_tm Γ r A)).
Context (free_l : operation_free l) (free_r : operation_free r).
Context (x y : cells 0).
Context (value_l : value_of D xs l (read x)) (value_r : value_of D xs r (read y)).

Theorem typed_map_SC_same_component :
  SC D xs (cell To g A l r) -> fst x = fst y.
Proof.
  intros (z & one).
  inversion one as [|D' xs' h B tl tr ins out a b z' base source target single|]; subst.
  change (Some (map var (tree_inputs C), var (root C)) =
    Some (map var ins, var out)) in base.
  injection base as inputs <-. apply PlanarMapSubstitution.map_var_names_injective in inputs.
  subst ins.
  apply (degree_zero_endpoint_components Γ T C ambient cut names g bound x y z).
  destruct single as [formed _].
  eapply AssignedCoherenceArguments.image_cell_endpoints_permutation; [| |exact formed].
  - exact (typed_operation_free_value_unique Σ Γ l A D xs _ _
      checked typed_l free_l source value_l).
  - exact (typed_operation_free_value_unique Σ Γ r A D xs _ _
      checked typed_r free_r target value_r).
Qed.

Theorem typed_map_SC_iff_unique_piece_filler :
  SC D xs (cell To g A l r) <->
  exists w : cells 1, piece_cell_filler D C typed g bound 0 x y w /\
    forall w', piece_cell_filler D C typed g bound 0 x y w' ->
      piece_cell_equal D C typed g bound 1 w w'.
Proof.
  assert (same_component :
    fst x = fst y -> (SC D xs (cell To g A l r) <->
    exists w : cells 1, piece_cell_filler D C typed g bound 0 x y w /\
      forall w', piece_cell_filler D C typed g bound 0 x y w' ->
        piece_cell_equal D C typed g bound 1 w w')).
  { intro same. apply (typed_SC_iff_unique_piece_filler Σ Γ T C ambient cut names g bound A l r x y
      checked typed_l typed_r free_l free_r eq_refl value_l value_r same).
    intros i side test below. cbn [levels] in below. lia. }
  split.
  - intro kernel_SC. exact (Logic.proj1 (same_component (typed_map_SC_same_component kernel_SC)) kernel_SC).
  - intros (w & filled & unique).
    assert (same : fst x = fst y) by (destruct filled as [left [right _]]; congruence).
    apply (Logic.proj2 (same_component same)). now exists w.
Qed.
End MapBoundary.

Theorem typed_map_SC_iff_connected_unique_filler Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g ins out l r :
  g <= length ins ->
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l (maps (map var ins) (var out))) ->
  derivable Σ (j_tm Γ r (maps (map var ins) (var out))) ->
  operation_free l -> operation_free r ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells (tyat Γ) T ambient C cut g bound 0),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    tree_inputs C = ins /\ root C = out /\
    value_of D xs l (piece_point_chain D T C ambient cut g bound x) /\
    value_of D xs r (piece_point_chain D T C ambient cut g bound y) /\
    (SC D xs (cell To g (maps (map var ins) (var out)) l r) <->
      exists w : connected_piece_cells D T ambient C cut g bound 1,
        piece_cell_filler D C typed g bound 0 x y w /\
        forall w', piece_cell_filler D C typed g bound 0 x y w' ->
          piece_cell_equal D C typed g bound 1 w w').
Proof.
  intros valid_gap checked typed_l typed_r free_l free_r.
  destruct (typed_parallel_maps_common_piece Σ Γ T ambient names g ins out l r
    valid_gap checked typed_l typed_r free_l free_r)
    as (C & cut & bound & x & y & inputs & output & value_l & value_r).
  subst ins out.
  exists C, cut, bound, x, y. split; [reflexivity|]. split; [reflexivity|].
  split; [exact value_l|]. split; [exact value_r|].
  exact (typed_map_SC_iff_unique_piece_filler Σ Γ T C ambient cut names g bound
    checked l r typed_l typed_r free_l free_r x y value_l value_r).
Qed.

Theorem typed_SC_over_maps_iff_connected_unique_filler Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g inputs output l r :
  g <= length inputs ->
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l (maps inputs output)) ->
  derivable Σ (j_tm Γ r (maps inputs output)) ->
  operation_free l -> operation_free r ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells (tyat Γ) T ambient C cut g bound 0),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    inputs = map var (tree_inputs C) /\ output = var (root C) /\
    value_of D xs l (piece_point_chain D T C ambient cut g bound x) /\
    value_of D xs r (piece_point_chain D T C ambient cut g bound y) /\
    (SC D xs (cell To g (maps inputs output) l r) <->
      exists w : connected_piece_cells D T ambient C cut g bound 1,
        piece_cell_filler D C typed g bound 0 x y w /\
        forall w', piece_cell_filler D C typed g bound 0 x y w' ->
          piece_cell_equal D C typed g bound 1 w w').
Proof.
  intros valid_gap checked typed_l typed_r free_l free_r.
  assert (pasted : pasting (tyat Γ) (seq 0 (length Γ))) by now exists T.
  destruct (typed_operation_free_assigned_value Σ Γ l _ checked pasted typed_l free_l)
    as (z & _ & ins & out & -> & -> & _).
  rewrite length_map in valid_gap.
  destruct (typed_map_SC_iff_connected_unique_filler Σ Γ T ambient names g ins out l r
    valid_gap checked typed_l typed_r free_l free_r)
    as (C & cut & bound & x & y & inputs & output & rest).
  subst ins out. exists C, cut, bound, x, y. now split.
Qed.
