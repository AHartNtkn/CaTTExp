(* Maps of free planar structures, expressed as total functional relations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces PlanarMaps
  NuStrictMaps SlotGeometry SlotPlugging SlotConnected SlotGrayAction.
From CaTTExp.Facts Require Import PlanarMapValues PlanarSemanticAction PlanarUniformAction.
Import ListNotations.
Local Open Scope nat_scope.

Section Maps.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U).
Local Abbreviation typed cut := (proj1 (connected_subtree_properties D T _ cut) ambient).
Local Abbreviation typed' cut := (proj1 (connected_subtree_properties E U _ cut) target).
Local Abbreviation cells cut := (connected_piece_cells D T ambient _ cut).
Local Abbreviation cells' cut := (connected_piece_cells E U target _ cut).

Definition piece_map_family :=
  forall S V (cut : connected_subtree S T) (cut' : connected_subtree V U) g
    (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)),
    component_relation (piece_components D S (typed cut) g) (piece_complex D S (typed cut) g)
      (piece_components E V (typed' cut') g) (piece_complex E V (typed' cut') g).

Definition piece_action_at_gaps (F : piece_map_family) S V cut cut' g g' bound
    (bound' : g' <= length (tree_inputs V)) (same : g = g') :
    component_relation (piece_components D S (typed cut) g) (piece_complex D S (typed cut) g)
      (piece_components E V (typed' cut') g') (piece_complex E V (typed' cut') g') :=
  match same in (_ = k) return forall (_ : k <= length (tree_inputs V)),
    component_relation (piece_components D S (typed cut) g) (piece_complex D S (typed cut) g)
      (piece_components E V (typed' cut') k) (piece_complex E V (typed' cut') k) with
  | eq_refl => F S V cut cut' g bound
  end bound'.

Context (distinct' : NoDup (tree_vars U)).
Context (rho : nat -> nat).

Definition ordered_map_relation :=
  forall ins out, planar_map D T ins out -> planar_map E U (map rho ins) (rho out) -> Prop.

Section Slots.
Context (F : piece_map_family).
Context (insert old new insert' old' new' : tree)
  (ic : connected_subtree insert T) (oc : connected_subtree old T) (nc : connected_subtree new T)
  (ic' : connected_subtree insert' U) (oc' : connected_subtree old' U) (nc' : connected_subtree new' U).
Context (slot : slot_context insert old new) (slot' : slot_context insert' old' new').
Local Abbreviation it := (typed ic).
Local Abbreviation ot := (typed oc).
Local Abbreviation nt := (typed nc).
Local Abbreviation it' := (typed' ic').
Local Abbreviation ot' := (typed' oc').
Local Abbreviation nt' := (typed' nc').
Context (od : NoDup (tree_vars old)) (id : NoDup (tree_vars insert)) (nd : NoDup (tree_vars new)).
Local Abbreviation od' := (connected_subtree_nodup _ _ oc' distinct').
Local Abbreviation id' := (connected_subtree_nodup _ _ ic' distinct').
Local Abbreviation nd' := (connected_subtree_nodup _ _ nc' distinct').
Local Abbreviation h := (slot_input_index slot).
Local Abbreviation h' := (slot_input_index slot').
Local Abbreviation a := (length (tree_inputs insert)).
Local Abbreviation a' := (length (tree_inputs insert')).
Context (index : h = h') (width : a = a').

Local Lemma outer_gap_equal og : outer_image slot og = outer_image slot' og.
Proof. unfold outer_image, slot_input_index in *. now rewrite index, width. Qed.

Local Lemma inner_gap_equal ig : inner_image slot ig = inner_image slot' ig.
Proof. unfold inner_image, slot_input_index in *. now rewrite index. Qed.

Definition preserves_outer_plug :=
  forall og ob ob' ig ib ib' nb nb' n
    (x : cells oc og ob n) (y : cells ic ig ib 0)
    (x' : cells' oc' og ob' n) (y' : cells' ic' ig ib' 0),
    F old old' oc oc' og ob ob' n x x' ->
    F insert insert' ic ic' ig ib ib' 0 y y' ->
    piece_action_at_gaps F new new' nc nc' _ _ nb nb' (outer_gap_equal og) n
      (slot_plug_outer D insert old new it ot nt slot ig og ib ob nb n x y od id nd)
      (slot_plug_outer E insert' old' new' it' ot' nt' slot' ig og ib' ob' nb' n x' y' od' id' nd').

Definition preserves_inner_plug :=
  forall og ob ob' ig ib ib' nb nb' n
    (x : cells oc og ob 0) (y : cells ic ig ib n)
    (x' : cells' oc' og ob' 0) (y' : cells' ic' ig ib' n),
    F old old' oc oc' og ob ob' 0 x x' ->
    F insert insert' ic ic' ig ib ib' n y y' ->
    piece_action_at_gaps F new new' nc nc' _ _ nb nb' (inner_gap_equal ig) n
      (slot_plug_inner D insert old new it ot nt slot ig og ib ob nb n x y od id nd)
      (slot_plug_inner E insert' old' new' it' ot' nt' slot' ig og ib' ob' nb' n x' y' od' id' nd').

Definition preserves_left_gray_plug :=
  forall (ob : h <= length (tree_inputs old)) (ob' : h' <= length (tree_inputs old'))
    (ib : 0 <= length (tree_inputs insert)) (ib' : 0 <= length (tree_inputs insert'))
    (nb : h <= length (tree_inputs new)) (nb' : h' <= length (tree_inputs new')),
  let outer := piece_action_at_gaps F old old' oc oc' h h' ob ob' index in
  let inner := F insert insert' ic ic' 0 ib ib' in
  exists H,
    strict_component_relation H /\ strict_tensor_extension outer inner H /\
    forall n z z', H n z z' ->
      piece_action_at_gaps F new new' nc nc' h h' nb nb' index n
        (strict_action (slot_gray_left_neighbour D insert old new it ot nt slot ib ob od id nd) n z)
        (strict_action (slot_gray_left_neighbour E insert' old' new' it' ot' nt' slot' ib' ob' od' id' nd') n z').

Definition preserves_right_gray_plug :=
  forall (ob : S h <= length (tree_inputs old)) (ob' : S h' <= length (tree_inputs old'))
    (ib : a <= length (tree_inputs insert)) (ib' : a' <= length (tree_inputs insert'))
    (nb : h+a <= length (tree_inputs new)) (nb' : h'+a' <= length (tree_inputs new')),
  let outer := piece_action_at_gaps F old old' oc oc' (S h) (S h') ob ob' (f_equal S index) in
  let inner := piece_action_at_gaps F insert insert' ic ic' a a' ib ib' width in
  exists H,
    strict_component_relation H /\ strict_tensor_extension inner outer H /\
    forall n z z', H n z z' ->
      piece_action_at_gaps F new new' nc nc' (h+a) (h'+a') nb nb' (f_equal2 Nat.add index width) n
        (strict_action (slot_gray_right_neighbour D insert old new it ot nt slot ib ob od id nd) n z)
        (strict_action (slot_gray_right_neighbour E insert' old' new' it' ot' nt' slot' ib' ob' od' id' nd') n z').

Definition preserves_slot :=
  preserves_outer_plug /\ preserves_inner_plug /\
  preserves_left_gray_plug /\ preserves_right_gray_plug.
End Slots.

Definition map_to_piece_profile V ins out
    (inputs : tree_inputs V = ins) (output : root V = out)
    (f : planar_map E U ins out) : planar_map E U (tree_inputs V) (root V).
Proof. now destruct inputs, output. Defined.

Lemma map_to_piece_profile_chain V ins out inputs output f :
  planar_map_chain E U (tree_inputs V) (root V) (map_to_piece_profile V ins out inputs output f) =
  planar_map_chain E U ins out f.
Proof. now destruct inputs, output. Qed.

Record planar_structure_map : Type := {
  structure_map_objects : forall X, In X (tree_vars T) -> D X = star ->
    In (rho X) (tree_vars U) /\ E (rho X) = star;
  structure_map_maps : ordered_map_relation;
  structure_map_maps_total : forall ins out f, exists f', structure_map_maps ins out f f';
  structure_map_maps_single_valued : forall ins out f f' f'',
    structure_map_maps ins out f f' -> structure_map_maps ins out f f'' ->
    planar_map_equal E U (map rho ins) (rho out) f' f'';
  structure_map_maps_respects : forall ins out f h f' h',
    planar_map_equal D T ins out f h -> planar_map_equal E U (map rho ins) (rho out) f' h' ->
    structure_map_maps ins out f f' -> structure_map_maps ins out h h';
  structure_map_edges : forall X (cut : connected_subtree (Edge X) T)
    (cut' : connected_subtree (Edge (rho X)) U),
    structure_map_maps [X] X (planar_edge_map D T X cut) (planar_edge_map E U (rho X) cut');
  structure_map_cut_total : forall S (cut : connected_subtree S T), exists V, planar_cut_image U S V rho;
  structure_map_pieces : piece_map_family;
  structure_map_pieces_strict : forall S V cut cut'
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)) g bound bound',
    strict_component_relation (structure_map_pieces S V cut cut' g bound bound');
  structure_map_points : forall S V cut cut'
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S)) g bound bound'
    (p : cells cut g bound 0) (q : cells' cut' g bound' 0)
    (f : planar_map D T (tree_inputs S) (root S))
    (h : planar_map E U (map rho (tree_inputs S)) (rho (root S))),
    map_represents_piece_point D T S ambient cut g bound f p ->
    structure_map_maps (tree_inputs S) (root S) f h ->
    structure_map_pieces S V cut cut' g bound bound' 0 p q ->
    map_represents_piece_point E U V target cut' g bound'
      (map_to_piece_profile V _ _ inputs output h) q;
  structure_map_plugs : forall insert old new insert' old' new'
    (ic : connected_subtree insert T) (oc : connected_subtree old T) (nc : connected_subtree new T)
    (ic' : connected_subtree insert' U) (oc' : connected_subtree old' U) (nc' : connected_subtree new' U)
    (ii : tree_inputs insert' = map rho (tree_inputs insert))
    (oi : tree_inputs old' = map rho (tree_inputs old))
    (ni : tree_inputs new' = map rho (tree_inputs new))
    (ir : root insert' = rho (root insert))
    (orr : root old' = rho (root old))
    (nr : root new' = rho (root new))
    (slot : slot_context insert old new) (slot' : slot_context insert' old' new')
    (index : slot_input_index slot = slot_input_index slot')
    (od : NoDup (tree_vars old)) (id : NoDup (tree_vars insert)) (nd : NoDup (tree_vars new)),
    preserves_slot structure_map_pieces insert old new insert' old' new' ic oc nc ic' oc' nc' slot slot' od id nd
      index (eq_sym (eq_trans (f_equal (@length nat) ii) (length_map rho (tree_inputs insert))))
}.
End Maps.
