(* Image commutation for geometric mixed and neighbouring operations. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry SlotPlugging.
From CaTTExp.Facts Require Import ImageAssociativity PlanarPlugImage PlanarPlugRows PlanarPlugBasis.
Import ListNotations.

Section Operations.
Context (D E : look) (insert old new insert' old' new' : tree)
  (it : planar D insert) (ot : planar D old) (nt : planar D new)
  (it' : planar E insert') (ot' : planar E old') (nt' : planar E new').
Context (slot : slot_context insert old new) (slot' : slot_context insert' old' new').
Context (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
  (distinct : NoDup (tree_vars new)) (outer_distinct' : NoDup (tree_vars old'))
  (inner_distinct' : NoDup (tree_vars insert')) (distinct' : NoDup (tree_vars new')).
Context (rho : nat -> nat) (v : nat -> list gcell) (left right : list nat).
Context (source_slot : tree_inputs old = left ++ root insert :: right)
  (target_slot : tree_inputs old' = map rho left ++ root insert' :: map rho right)
  (fixed : forall X, In X (left ++ right) -> v X = [GE (rho X)]).

Definition plug_host_rows_formed (rows : nat -> bool -> list gcell) :=
  forall i side, Forall (fun H => image_arity v H /\
    leaves H = length left + S (length right)) (rows i side).
Definition plug_rows_are_images (source target : nat -> bool -> list gcell) :=
  forall i side, Permutation (target i side) (flat_map (image v) (source i side)).

Local Abbreviation h := (length (slot_inputs (slot_context_left slot))).
Local Abbreviation h' := (length (slot_inputs (slot_context_left slot'))).
Local Abbreviation a := (length (tree_inputs insert)).
Local Abbreviation a' := (length (tree_inputs insert')).

Section Outer.
Context (ig og ig' og' n : nat)
  (ib : ig <= length (tree_inputs insert)) (ob : og <= length (tree_inputs old))
  (nb : (outer_image slot og) <= length (tree_inputs new)) (ib' : ig' <= length (tree_inputs insert'))
  (ob' : og' <= length (tree_inputs old')) (nb' : (outer_image slot' og') <= length (tree_inputs new')).
Context (x : piece_cells D old ot og ob n) (y : piece_cells D insert it ig ib 0)
  (x' : piece_cells E old' ot' og' ob' n) (y' : piece_cells E insert' it' ig' ib' 0).
Local Abbreviation source := (slot_plug_outer D insert old new it ot nt slot ig og ib ob nb n
    x y outer_distinct inner_distinct distinct).
Local Abbreviation target := (slot_plug_outer E insert' old' new' it' ot' nt' slot' ig' og' ib' ob' nb' n
    x' y' outer_distinct' inner_distinct' distinct').

Theorem image_slot_outer_rows :
  plug_host_rows_formed (piece_kernel_row D old ot og ob n x) ->
  plug_rows_are_images (piece_kernel_row D old ot og ob n x) (piece_kernel_row E old' ot' og' ob' n x') ->
  plug_rows_are_images (piece_kernel_row D insert it ig ib 0 y) (piece_kernel_row E insert' it' ig' ib' 0 y') ->
  plug_rows_are_images (piece_kernel_row D new nt (outer_image slot og) nb n source)
    (piece_kernel_row E new' nt' (outer_image slot' og') nb' n target).
Proof.
  intros arity host_image insert_image i side.
  rewrite (slot_outer_rows_graft D insert old new it ot nt slot ig og ib ob nb n
    x y outer_distinct inner_distinct distinct left right i side source_slot).
  rewrite (slot_outer_rows_graft E insert' old' new' it' ot' nt' slot' ig' og' ib' ob' nb' n
    x' y' outer_distinct' inner_distinct' distinct' (map rho left) (map rho right) i side target_slot).
  now apply image_graft_slot_rows_respects.
Qed.
End Outer.

Section Inner.
Context (ig og ig' og' n : nat)
  (ib : ig <= length (tree_inputs insert)) (ob : og <= length (tree_inputs old))
  (nb : (inner_image slot ig) <= length (tree_inputs new)) (ib' : ig' <= length (tree_inputs insert'))
  (ob' : og' <= length (tree_inputs old')) (nb' : (inner_image slot' ig') <= length (tree_inputs new')).
Context (x : piece_cells D old ot og ob 0) (y : piece_cells D insert it ig ib n)
  (x' : piece_cells E old' ot' og' ob' 0) (y' : piece_cells E insert' it' ig' ib' n).
Local Abbreviation source := (slot_plug_inner D insert old new it ot nt slot ig og ib ob nb n
    x y outer_distinct inner_distinct distinct).
Local Abbreviation target := (slot_plug_inner E insert' old' new' it' ot' nt' slot' ig' og' ib' ob' nb' n
    x' y' outer_distinct' inner_distinct' distinct').

Theorem image_slot_inner_rows :
  plug_host_rows_formed (piece_kernel_row D old ot og ob 0 x) ->
  plug_rows_are_images (piece_kernel_row D old ot og ob 0 x) (piece_kernel_row E old' ot' og' ob' 0 x') ->
  plug_rows_are_images (piece_kernel_row D insert it ig ib n y) (piece_kernel_row E insert' it' ig' ib' n y') ->
  plug_rows_are_images (piece_kernel_row D new nt (inner_image slot ig) nb n source)
    (piece_kernel_row E new' nt' (inner_image slot' ig') nb' n target).
Proof.
  intros arity host_image insert_image i side.
  rewrite (slot_inner_rows_graft D insert old new it ot nt slot ig og ib ob nb n
    x y outer_distinct inner_distinct distinct left right i side source_slot).
  rewrite (slot_inner_rows_graft E insert' old' new' it' ot' nt' slot' ig' og' ib' ob' nb' n
    x' y' outer_distinct' inner_distinct' distinct' (map rho left) (map rho right) i side target_slot).
  now apply image_graft_slot_rows_respects.
Qed.
End Inner.

Section LeftNeighbour.
Context (n m : nat)
  (ib : 0 <= length (tree_inputs insert)) (ob : h <= length (tree_inputs old))
  (nb : h <= length (tree_inputs new)) (ib' : 0 <= length (tree_inputs insert'))
  (ob' : h' <= length (tree_inputs old')) (nb' : h' <= length (tree_inputs new')).
Context (x : piece_cells D old ot h ob n) (y : piece_cells D insert it 0 ib m)
  (x' : piece_cells E old' ot' h' ob' n) (y' : piece_cells E insert' it' 0 ib' m).
Local Abbreviation source := (slot_plug_left_neighbour D insert old new it ot nt slot ib ob nb n m
    x y outer_distinct inner_distinct distinct).
Local Abbreviation target := (slot_plug_left_neighbour E insert' old' new' it' ot' nt' slot' ib' ob' nb' n m
    x' y' outer_distinct' inner_distinct' distinct').

Theorem image_slot_left_neighbour_rows :
  plug_host_rows_formed (piece_kernel_row D old ot h ob n x) ->
  plug_rows_are_images (piece_kernel_row D old ot h ob n x) (piece_kernel_row E old' ot' h' ob' n x') ->
  plug_rows_are_images (piece_kernel_row D insert it 0 ib m y) (piece_kernel_row E insert' it' 0 ib' m y') ->
  plug_rows_are_images (piece_kernel_row D new nt h nb (n+m) source)
    (piece_kernel_row E new' nt' h' nb' (n+m) target).
Proof.
  intros arity host_image insert_image i side.
  rewrite (slot_left_neighbour_rows_graft D insert old new it ot nt slot ib ob nb n m
    x y outer_distinct inner_distinct distinct left right i side source_slot).
  rewrite (slot_left_neighbour_rows_graft E insert' old' new' it' ot' nt' slot' ib' ob' nb' n m
    x' y' outer_distinct' inner_distinct' distinct' (map rho left) (map rho right) i side target_slot).
  now apply image_graft_slot_diagonal.
Qed.
End LeftNeighbour.

Section RightNeighbour.
Context (n m : nat)
  (ib : a <= length (tree_inputs insert)) (ob : (S h) <= length (tree_inputs old))
  (nb : (h+a) <= length (tree_inputs new)) (ib' : a' <= length (tree_inputs insert'))
  (ob' : (S h') <= length (tree_inputs old')) (nb' : (h'+a') <= length (tree_inputs new')).
Context (x : piece_cells D old ot (S h) ob n) (y : piece_cells D insert it a ib m)
  (x' : piece_cells E old' ot' (S h') ob' n) (y' : piece_cells E insert' it' a' ib' m).
Local Abbreviation source := (slot_plug_right_neighbour D insert old new it ot nt slot ib ob nb n m
    x y outer_distinct inner_distinct distinct).
Local Abbreviation target := (slot_plug_right_neighbour E insert' old' new' it' ot' nt' slot' ib' ob' nb' n m
    x' y' outer_distinct' inner_distinct' distinct').

Theorem image_slot_right_neighbour_rows :
  plug_host_rows_formed (piece_kernel_row D old ot (S h) ob n x) ->
  plug_rows_are_images (piece_kernel_row D old ot (S h) ob n x) (piece_kernel_row E old' ot' (S h') ob' n x') ->
  plug_rows_are_images (piece_kernel_row D insert it a ib m y) (piece_kernel_row E insert' it' a' ib' m y') ->
  plug_rows_are_images (piece_kernel_row D new nt (h+a) nb (m+n) source)
    (piece_kernel_row E new' nt' (h'+a') nb' (m+n) target).
Proof.
  intros arity host_image insert_image i side.
  etransitivity.
  - apply (slot_right_neighbour_rows_graft E insert' old' new' it' ot' nt' slot' ib' ob' nb' n m
    x' y' outer_distinct' inner_distinct' distinct' (map rho left) (map rho right) i side target_slot).
  - etransitivity.
    + apply image_graft_slot_diagonal_insert_first; eassumption.
    + apply Permutation_flat_map. symmetry. apply (slot_right_neighbour_rows_graft D insert old new it ot nt slot ib ob nb n m
    x y outer_distinct inner_distinct distinct left right i side source_slot).
Qed.
End RightNeighbour.
End Operations.
