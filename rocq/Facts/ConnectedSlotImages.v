From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry SlotPlugging SlotConnected.
From CaTTExp.Facts Require Import KernelPieces.

(* The chosen cut for the composite is identified by its full ordered
   boundary, so the same target cut carries the transported slot. *)
Theorem corresponding_slot_of_image_cuts D U rho insert old new insert' old' new'
    (source : slot_context insert old new) :
  planar D U -> NoDup (tree_vars U) ->
  connected_subtree old' U -> connected_subtree insert' U -> connected_subtree new' U ->
  tree_inputs old' = map rho (tree_inputs old) ->
  tree_inputs insert' = map rho (tree_inputs insert) ->
  tree_inputs new' = map rho (tree_inputs new) ->
  root old' = rho (root old) -> root insert' = rho (root insert) ->
  root new' = rho (root new) ->
  exists target : slot_context insert' old' new',
    slot_input_index target = slot_input_index source.
Proof.
  intros ambient names outer inner composite outer_inputs inner_inputs composite_inputs
    outer_root inner_root composite_root.
  destruct (corresponding_connected_slot_plug D U rho insert old new insert' old' source
    ambient names outer inner outer_inputs inner_inputs inner_root outer_root)
    as (V & target & cut & _ & _ & index & inputs & output).
  assert (V = new').
  { eapply connected_subtree_inputs_unique; [exact names|exact cut|exact composite| |]; congruence. }
  now subst V; exists target.
Qed.
