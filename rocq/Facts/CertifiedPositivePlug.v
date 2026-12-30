(* Certified substitution commutes with mixed and pure neighbouring plugging. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry SlotPlugging SlotConnected.
From CaTTExp.Facts Require Import ConnectedSlotImages ImageAssociativity KernelPieces
  CertifiedPointPlug MapPreservingImageAssignment PlanarCellImage PlanarImageFunctor PlanarImageRows
  PlanarPlugRows PlanarPositivePlugImage PlanarSemanticAction PlanarUniformAction.
Import ListNotations.

Section Certified.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).

Local Lemma certified_action_aligned_gap S V (cut : connected_subtree S T)
    (cut' : connected_subtree V U)
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S))
    g g' bound bound' n (x : connected_piece_cells D T ambient S cut g bound n) :
  g = g' ->
  exists y : connected_piece_cells E U target V cut' g' bound' n,
    plug_rows_are_images v
      (semantic_piece_row D T S ambient cut g bound n x)
      (semantic_piece_row E U V target cut' g' bound' n y).
Proof.
  intros <-.
  exact (certified_action_on_piece D E T U S V ambient target cut cut' xs ys names names'
    distinct distinct' rho v certified inputs output g bound bound' n x).
Qed.

Theorem certified_slot_image_cuts insert old new (source : slot_context insert old new) :
  connected_subtree insert T -> connected_subtree old T -> connected_subtree new T ->
  exists insert' old' new' (destination : slot_context insert' old' new'),
    planar_cut_image U insert insert' rho /\
    planar_cut_image U old old' rho /\
    planar_cut_image U new new' rho /\
    slot_input_index destination = slot_input_index source.
Proof.
  intros ic oc nc.
  pose proof (certified_cut_image_total D E T U ambient target xs ys names names'
    distinct distinct' rho v certified) as image_cut.
  destruct (image_cut insert ic) as (insert' & (ic' & insert_inputs & insert_root) & _).
  destruct (image_cut old oc) as (old' & (oc' & old_inputs & old_root) & _).
  destruct (image_cut new nc) as (new' & (nc' & new_inputs & new_root) & _).
  destruct (corresponding_slot_of_image_cuts E U rho insert old new insert' old' new' source
    target (Permutation_NoDup (Permutation_sym names') distinct') oc' ic' nc'
    old_inputs insert_inputs new_inputs old_root insert_root new_root) as (destination & index).
  exists insert', old', new', destination. repeat split; assumption.
Qed.

Context (insert old new insert' old' new' : tree)
  (ic : connected_subtree insert T) (oc : connected_subtree old T) (nc : connected_subtree new T)
  (ic' : connected_subtree insert' U) (oc' : connected_subtree old' U) (nc' : connected_subtree new' U).
Context (old_inputs : tree_inputs old' = map rho (tree_inputs old))
  (insert_inputs : tree_inputs insert' = map rho (tree_inputs insert))
  (new_inputs : tree_inputs new' = map rho (tree_inputs new))
  (old_root : root old' = rho (root old)) (insert_root : root insert' = rho (root insert))
  (new_root : root new' = rho (root new)).
Context (source : slot_context insert old new).

Local Abbreviation it := (proj1 (connected_subtree_properties D T insert ic) ambient).
Local Abbreviation ot := (proj1 (connected_subtree_properties D T old oc) ambient).
Local Abbreviation nt := (proj1 (connected_subtree_properties D T new nc) ambient).
Local Abbreviation it' := (proj1 (connected_subtree_properties E U insert' ic') target).
Local Abbreviation ot' := (proj1 (connected_subtree_properties E U old' oc') target).
Local Abbreviation nt' := (proj1 (connected_subtree_properties E U new' nc') target).
Local Abbreviation dn := (Permutation_NoDup (Permutation_sym names) distinct).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation oud := (connected_subtree_nodup _ _ oc dn).
Local Abbreviation ind := (connected_subtree_nodup _ _ ic dn).
Local Abbreviation nd := (connected_subtree_nodup _ _ nc dn).
Local Abbreviation oud' := (connected_subtree_nodup _ _ oc' en).
Local Abbreviation ind' := (connected_subtree_nodup _ _ ic' en).
Local Abbreviation nd' := (connected_subtree_nodup _ _ nc' en).
Local Abbreviation left := (slot_inputs (slot_context_left source)).
Local Abbreviation right := (slot_inputs (slot_context_right source)).
Local Abbreviation h := (slot_input_index source).
Local Abbreviation a := (length (tree_inputs insert)).
Local Abbreviation a' := (length (tree_inputs insert')).
Local Abbreviation generators := (map_preserving_generators D xs E ys rho v
  (planar_assignment_maps D E xs ys rho v certified)).

Local Lemma source_split : tree_inputs old = left ++ root insert :: right.
Proof. exact (proj1 (slot_context_boundary_inputs insert old new source)). Qed.

Local Lemma target_split : tree_inputs old' = map rho left ++ root insert' :: map rho right.
Proof. rewrite old_inputs, source_split, map_app. cbn [map]. now rewrite insert_root. Qed.

Local Lemma unchanged_inputs X : In X (left ++ right) -> v X = [GE (rho X)].
Proof.
  intro retained.
  assert (input : In X (tree_inputs old)).
  { rewrite source_split. apply in_app_or in retained as [pre|post];
    apply in_or_app; [now left|right; now right]. }
  assert (declared : In X xs).
  { apply (Permutation_in _ names), (proj2 (connected_subtree_properties D T old oc)).
    now apply tree_inputs_declared. }
  exact (proj2 (proj2 (generator_object_image D xs E ys rho v generators X declared
    (planar_leaf_objects D old ot X input)))).
Qed.

Local Lemma formed_host g bound n (x : connected_piece_cells D T ambient old oc g bound n) :
  plug_host_rows_formed v left right (piece_kernel_row D old ot g bound n x).
Proof.
  intros i side.
  pose proof (semantic_piece_row_is_formed D T old ambient oc xs names distinct g bound n x i side) as formed.
  eapply Forall_impl; [|exact formed].
  intros G valid. split.
  - exact (proj1 (piece_has_image_arity D xs E ys rho v generators) _ _ _ valid).
  - pose proof (proj1 (generator_input_length D xs) _ _ _ valid) as width.
    now rewrite source_split, length_app in width.
Qed.

Local Lemma target_slot_exists :
  exists destination : slot_context insert' old' new', slot_input_index destination = h.
Proof.
  exact (corresponding_slot_of_image_cuts E U rho insert old new insert' old' new' source
    target en oc' ic' nc' old_inputs insert_inputs new_inputs old_root insert_root new_root).
Qed.

Local Lemma insert_width : a = a'.
Proof. now rewrite insert_inputs, length_map. Qed.

Theorem certified_slot_outer_at_image_cuts ig og n
    (ob : og <= length (tree_inputs old)) (ib : ig <= length (tree_inputs insert))
    (nb : outer_image source og <= length (tree_inputs new))
    (x : connected_piece_cells D T ambient old oc og ob n)
    (y : connected_piece_cells D T ambient insert ic ig ib 0) :
  exists (destination : slot_context insert' old' new')
    (ob' : og <= length (tree_inputs old')) (ib' : ig <= length (tree_inputs insert'))
    (nb' : outer_image destination og <= length (tree_inputs new'))
    (x' : connected_piece_cells E U target old' oc' og ob' n)
    (y' : connected_piece_cells E U target insert' ic' ig ib' 0),
    slot_input_index destination = h /\
    outer_image destination og = outer_image source og /\
    plug_rows_are_images v (piece_kernel_row D old ot og ob n x)
      (piece_kernel_row E old' ot' og ob' n x') /\
    plug_rows_are_images v (piece_kernel_row D insert it ig ib 0 y)
      (piece_kernel_row E insert' it' ig ib' 0 y') /\
    plug_rows_are_images v
      (piece_kernel_row D new nt (outer_image source og) nb n
        (slot_plug_outer D insert old new it ot nt source ig og ib ob nb n x y oud ind nd))
      (piece_kernel_row E new' nt' (outer_image destination og) nb' n
        (slot_plug_outer E insert' old' new' it' ot' nt' destination ig og ib' ob' nb' n x' y' oud' ind' nd')).
Proof.
  destruct target_slot_exists as (destination & index).
  assert (ob' : og <= length (tree_inputs old')) by now rewrite old_inputs, length_map.
  assert (ib' : ig <= length (tree_inputs insert')) by now rewrite insert_inputs, length_map.
  pose proof (outer_image_bound _ _ _ destination og ob') as nb'.
  assert (output_gap : outer_image destination og = outer_image source og).
  { unfold outer_image, slot_input_index in index |- *. now rewrite index, <- insert_width. }
  destruct (certified_action_aligned_gap old old' oc oc' old_inputs old_root
    og og ob ob' n x eq_refl) as (x' & host_action).
  destruct (certified_action_aligned_gap insert insert' ic ic' insert_inputs insert_root
    ig ig ib ib' 0 y eq_refl)
    as (y' & insert_action).
  exists destination, ob', ib', nb', x', y'.
  split; [exact index|]. split; [exact output_gap|].
  split; [exact host_action|]. split; [exact insert_action|].
  eapply (image_slot_outer_rows D E insert old new insert' old' new'
    it ot nt it' ot' nt' source destination oud ind nd oud' ind' nd' rho v left right
    source_split target_split unchanged_inputs); [apply formed_host|exact host_action|exact insert_action].
Qed.

Theorem certified_slot_inner_at_image_cuts ig og n
    (ob : og <= length (tree_inputs old)) (ib : ig <= length (tree_inputs insert))
    (nb : inner_image source ig <= length (tree_inputs new))
    (x : connected_piece_cells D T ambient old oc og ob 0)
    (y : connected_piece_cells D T ambient insert ic ig ib n) :
  exists (destination : slot_context insert' old' new')
    (ob' : og <= length (tree_inputs old')) (ib' : ig <= length (tree_inputs insert'))
    (nb' : inner_image destination ig <= length (tree_inputs new'))
    (x' : connected_piece_cells E U target old' oc' og ob' 0)
    (y' : connected_piece_cells E U target insert' ic' ig ib' n),
    slot_input_index destination = h /\
    inner_image destination ig = inner_image source ig /\
    plug_rows_are_images v (piece_kernel_row D old ot og ob 0 x)
      (piece_kernel_row E old' ot' og ob' 0 x') /\
    plug_rows_are_images v (piece_kernel_row D insert it ig ib n y)
      (piece_kernel_row E insert' it' ig ib' n y') /\
    plug_rows_are_images v
      (piece_kernel_row D new nt (inner_image source ig) nb n
        (slot_plug_inner D insert old new it ot nt source ig og ib ob nb n x y oud ind nd))
      (piece_kernel_row E new' nt' (inner_image destination ig) nb' n
        (slot_plug_inner E insert' old' new' it' ot' nt' destination ig og ib' ob' nb' n x' y' oud' ind' nd')).
Proof.
  destruct target_slot_exists as (destination & index).
  assert (ob' : og <= length (tree_inputs old')) by now rewrite old_inputs, length_map.
  assert (ib' : ig <= length (tree_inputs insert')) by now rewrite insert_inputs, length_map.
  pose proof (inner_image_bound _ _ _ destination ig ib') as nb'.
  assert (output_gap : inner_image destination ig = inner_image source ig).
  { unfold inner_image, slot_input_index in index |- *. now rewrite index. }
  destruct (certified_action_aligned_gap old old' oc oc' old_inputs old_root
    og og ob ob' 0 x eq_refl) as (x' & host_action).
  destruct (certified_action_aligned_gap insert insert' ic ic' insert_inputs insert_root
    ig ig ib ib' n y eq_refl)
    as (y' & insert_action).
  exists destination, ob', ib', nb', x', y'.
  split; [exact index|]. split; [exact output_gap|].
  split; [exact host_action|]. split; [exact insert_action|].
  eapply (image_slot_inner_rows D E insert old new insert' old' new'
    it ot nt it' ot' nt' source destination oud ind nd oud' ind' nd' rho v left right
    source_split target_split unchanged_inputs); [apply formed_host|exact host_action|exact insert_action].
Qed.

Theorem certified_slot_left_neighbour_at_image_cuts n m
    (ob : h <= length (tree_inputs old)) (ib : 0 <= length (tree_inputs insert))
    (nb : h <= length (tree_inputs new))
    (x : connected_piece_cells D T ambient old oc h ob n)
    (y : connected_piece_cells D T ambient insert ic 0 ib m) :
  exists (destination : slot_context insert' old' new')
    (ob' : slot_input_index destination <= length (tree_inputs old')) (ib' : 0 <= length (tree_inputs insert'))
    (nb' : slot_input_index destination <= length (tree_inputs new'))
    (x' : connected_piece_cells E U target old' oc' (slot_input_index destination) ob' n)
    (y' : connected_piece_cells E U target insert' ic' 0 ib' m),
    slot_input_index destination = h /\
    plug_rows_are_images v (piece_kernel_row D old ot h ob n x)
      (piece_kernel_row E old' ot' (slot_input_index destination) ob' n x') /\
    plug_rows_are_images v (piece_kernel_row D insert it 0 ib m y)
      (piece_kernel_row E insert' it' 0 ib' m y') /\
    plug_rows_are_images v
      (piece_kernel_row D new nt h nb (n + m)
        (slot_plug_left_neighbour D insert old new it ot nt source ib ob nb n m x y oud ind nd))
      (piece_kernel_row E new' nt' (slot_input_index destination) nb' (n + m)
        (slot_plug_left_neighbour E insert' old' new' it' ot' nt' destination ib' ob' nb' n m x' y' oud' ind' nd')).
Proof.
  destruct target_slot_exists as (destination & index).
  assert (ob' : slot_input_index destination <= length (tree_inputs old')).
  { rewrite index, old_inputs, length_map. exact ob. }
  assert (ib' : 0 <= length (tree_inputs insert')) by apply Nat.le_0_l.
  assert (nb' : slot_input_index destination <= length (tree_inputs new')).
  { rewrite index, new_inputs, length_map. exact nb. }
  destruct (certified_action_aligned_gap old old' oc oc' old_inputs old_root
    h (slot_input_index destination) ob ob' n x (eq_sym index)) as (x' & host_action).
  destruct (certified_action_aligned_gap insert insert' ic ic' insert_inputs insert_root
    0 0 ib ib' m y eq_refl)
    as (y' & insert_action).
  exists destination, ob', ib', nb', x', y'.
  split; [exact index|].
  split; [exact host_action|]. split; [exact insert_action|].
  eapply (image_slot_left_neighbour_rows D E insert old new insert' old' new'
    it ot nt it' ot' nt' source destination oud ind nd oud' ind' nd' rho v left right
    source_split target_split unchanged_inputs); [apply formed_host|exact host_action|exact insert_action].
Qed.

Theorem certified_slot_right_neighbour_at_image_cuts n m
    (ob : (S h) <= length (tree_inputs old)) (ib : a <= length (tree_inputs insert))
    (nb : h + a <= length (tree_inputs new))
    (x : connected_piece_cells D T ambient old oc (S h) ob n)
    (y : connected_piece_cells D T ambient insert ic a ib m) :
  exists (destination : slot_context insert' old' new')
    (ob' : (S (slot_input_index destination)) <= length (tree_inputs old')) (ib' : a' <= length (tree_inputs insert'))
    (nb' : slot_input_index destination + a' <= length (tree_inputs new'))
    (x' : connected_piece_cells E U target old' oc' (S (slot_input_index destination)) ob' n)
    (y' : connected_piece_cells E U target insert' ic' a' ib' m),
    slot_input_index destination = h /\
    slot_input_index destination + a' = h + a /\
    plug_rows_are_images v (piece_kernel_row D old ot (S h) ob n x)
      (piece_kernel_row E old' ot' (S (slot_input_index destination)) ob' n x') /\
    plug_rows_are_images v (piece_kernel_row D insert it a ib m y)
      (piece_kernel_row E insert' it' a' ib' m y') /\
    plug_rows_are_images v
      (piece_kernel_row D new nt (h + a) nb (m + n)
        (slot_plug_right_neighbour D insert old new it ot nt source ib ob nb n m x y oud ind nd))
      (piece_kernel_row E new' nt' (slot_input_index destination + a') nb' (m + n)
        (slot_plug_right_neighbour E insert' old' new' it' ot' nt' destination ib' ob' nb' n m x' y' oud' ind' nd')).
Proof.
  destruct target_slot_exists as (destination & index).
  assert (ob' : S (slot_input_index destination) <= length (tree_inputs old')).
  { rewrite index, old_inputs, length_map. exact ob. }
  assert (ib' : a' <= length (tree_inputs insert')) by apply Nat.le_refl.
  assert (nb' : slot_input_index destination + a' <= length (tree_inputs new')).
  { rewrite index, <- insert_width, new_inputs, length_map. exact nb. }
  assert (output_gap : slot_input_index destination + a' = h + a)
    by now rewrite index, <- insert_width.
  destruct (certified_action_aligned_gap old old' oc oc' old_inputs old_root
    (S h) (S (slot_input_index destination)) ob ob' n x (f_equal S (eq_sym index))) as (x' & host_action).
  destruct (certified_action_aligned_gap insert insert' ic ic' insert_inputs insert_root
    a a' ib ib' m y insert_width)
    as (y' & insert_action).
  exists destination, ob', ib', nb', x', y'.
  split; [exact index|]. split; [exact output_gap|].
  split; [exact host_action|]. split; [exact insert_action|].
  eapply (image_slot_right_neighbour_rows D E insert old new insert' old' new'
    it ot nt it' ot' nt' source destination oud ind nd oud' ind' nd' rho v left right
    source_split target_split unchanged_inputs); [apply formed_host|exact host_action|exact insert_action].
Qed.
End Certified.
