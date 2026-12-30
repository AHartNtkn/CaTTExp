(* Kernel rows of the full geometric Gray slot functor. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisTransport PlanarPieces
  SlotGeometry SlotLabels SlotPlugging SlotGrayAction NuStrictMaps.
From CaTTExp.Facts Require Import GeneratorGapUniqueness PlanarPlugImage PlanarPlugRows PlanarPlugBasis.
Import ListNotations.

Theorem slot_gray_left_rows D insert old new it ot nt
    (slot : slot_context insert old new) ib ob outer_distinct inner_distinct distinct :
  let h := length (slot_inputs (slot_context_left slot)) in
  forall nb n (outer : piece_components D old ot h) (inner : piece_components D insert it 0)
    (z : nu (tensor_complex (piece_complex D old ot h) (piece_complex D insert it 0)) n)
    left right i side,
    tree_inputs old = left ++ root insert :: right ->
    piece_kernel_row D new nt h nb n
      (strict_action (slot_gray_left_neighbour D insert old new it ot nt slot ib ob
        outer_distinct inner_distinct distinct) n ((outer,inner),z)) i side =
    map (fun ab => graft_one_slot left right
      (piece_basis_generator D old ot h outer (fst ab))
      (piece_basis_generator D insert it 0 inner (snd ab))) (proj1_sig z i side).
Proof.
  intros h nb n outer inner z left right i side at_slot.
  unfold slot_gray_left_neighbour. cbn [SlotGrayAction.basis_component_map strict_action fst snd].
  unfold piece_kernel_row, piece_basis_chain. cbn [fst snd transport_nu proj1_sig map_table].
  unfold map_table. rewrite map_map. apply map_ext. intros [a b].
  unfold left_neighbour_vertex_layout.
  destruct (slot_factors_left_neighbour_suffix insert old new _ _
    (slot_context_old_word slot) (slot_context_new_word slot)) as (suffix & order).
  apply (neighbour_basis_graft D insert old new it ot nt 0 h h ib ob 0 0
    (piece_reference_point D old ot h ob outer)
    (piece_reference_point D insert it 0 ib inner) (slot_context_plug slot)
    outer_distinct inner_distinct distinct [] suffix _ left right a b at_slot).
Qed.

Theorem slot_gray_right_rows D insert old new it ot nt
    (slot : slot_context insert old new) ib ob outer_distinct inner_distinct distinct :
  let h := length (slot_inputs (slot_context_left slot)) in
  let a := length (tree_inputs insert) in
  forall nb n (outer : piece_components D old ot (S h)) (inner : piece_components D insert it a)
    (z : nu (tensor_complex (piece_complex D insert it a) (piece_complex D old ot (S h))) n)
    left right i side,
    tree_inputs old = left ++ root insert :: right ->
    piece_kernel_row D new nt (h+a) nb n
      (strict_action (slot_gray_right_neighbour D insert old new it ot nt slot ib ob
        outer_distinct inner_distinct distinct) n ((inner,outer),z)) i side =
    map (fun ba => graft_one_slot left right
      (piece_basis_generator D old ot (S h) outer (snd ba))
      (piece_basis_generator D insert it a inner (fst ba))) (proj1_sig z i side).
Proof.
  intros h a nb n outer inner z left right i side at_slot.
  unfold slot_gray_right_neighbour. cbn [SlotGrayAction.basis_component_map strict_action fst snd].
  unfold piece_kernel_row, piece_basis_chain. cbn [fst snd transport_nu proj1_sig map_table].
  unfold map_table. rewrite map_map. apply map_ext. intros [b c].
  unfold right_neighbour_vertex_layout.
  destruct (slot_factors_right_neighbour_prefix insert old new _ _
    (slot_context_old_word slot) (slot_context_new_word slot)) as (prefix & order).
  apply (neighbour_basis_graft_insert_first D insert old new it ot nt a (S h) (h+a) ib ob 0 0
    (piece_reference_point D old ot (S h) ob outer)
    (piece_reference_point D insert it a ib inner) (slot_context_plug slot)
    outer_distinct inner_distinct distinct prefix [] _ left right c b at_slot).
Qed.

Definition image_gray_pairs v (pairs : list (gcell * gcell)) :=
  flat_map (fun '(host, argument) => list_prod (image v host) (image v argument)) pairs.

Theorem image_gray_pair_graft rho v left right pairs :
  Forall (fun p => ImageAssociativity.image_arity v (fst p) /\
    leaves (fst p) = length left + S (length right)) pairs ->
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  Permutation (map (fun p => graft_one_slot (map rho left) (map rho right) (fst p) (snd p))
    (image_gray_pairs v pairs))
    (flat_map (image v) (map (fun p => graft_one_slot left right (fst p) (snd p)) pairs)).
Proof.
  intros formed fixed.
  induction formed as [|[H J] pairs [arity width] _ IH]; [reflexivity|].
  unfold image_gray_pairs in *. cbn [map flat_map]. rewrite map_app.
  apply Permutation_app; [|exact IH].
  symmetry. etransitivity; [apply image_graft_one_slot; eassumption|].
  apply Permutation_refl'.
  symmetry.
  pose proof (PlanarPlugRows.map_slot_product (map rho left) (map rho right)
    (fun H => H) (fun J => J)
    (fun p : gcell * gcell => graft_one_slot (map rho left) (map rho right) (fst p) (snd p))
    (fun p => p) (image v H) (image v J) ltac:(reflexivity)) as lists.
  rewrite !map_id in lists.
  exact lists.
Qed.

Theorem image_gray_pair_graft_respects rho v left right pairs pairs' :
  Forall (fun p => ImageAssociativity.image_arity v (fst p) /\
    leaves (fst p) = length left + S (length right)) pairs ->
  (forall X, In X (left ++ right) -> v X = [GE (rho X)]) ->
  Permutation pairs' (image_gray_pairs v pairs) ->
  Permutation (map (fun p => graft_one_slot (map rho left) (map rho right) (fst p) (snd p)) pairs')
    (flat_map (image v) (map (fun p => graft_one_slot left right (fst p) (snd p)) pairs)).
Proof.
  intros arity fixed acts.
  transitivity (map (fun p => graft_one_slot (map rho left) (map rho right) (fst p) (snd p))
    (image_gray_pairs v pairs)); [now apply Permutation_map|].
  now apply image_gray_pair_graft.
Qed.
