(* A certified assignment commutes with the full neighbouring Gray slot functors. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces NuStrictMaps
  PositiveTransport PositiveTensorTransport SlotGeometry SlotPlugging SlotGrayAction SlotConnected.
From CaTTExp.Facts Require Import CartesianChoices BoundarySlots GeneratorGapUniqueness PlanarImageRows PlanarPlugRows PlanarGrayPlugRows
  PlanarPositivePlugImage PlanarSemanticAction CertifiedGrayTensorAction ConnectedSlotImages
  CertifiedPositivePlug PlanarUniformAction.
Import ListNotations.

Section Certified.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).

Local Lemma certified_chain_aligned_gap S V (cut : connected_subtree S T)
    (cut' : connected_subtree V U)
    (inputs : tree_inputs V = map rho (tree_inputs S)) (output : root V = rho (root S))
    g g' (bound : g <= length (tree_inputs S)) (bound' : g' <= length (tree_inputs V))
    (equal : g = g') :
  let st := proj1 (connected_subtree_properties D T S cut) ambient in
  let vt := proj1 (connected_subtree_properties E U V cut') target in
  forall (component : piece_components D S st g),
    exists (component' : piece_components E V vt g')
      (f : dc_basis (piece_complex D S st g) -> list (dc_basis (piece_complex E V vt g'))),
        positive_chain_map _ _ f /\
        forall a, map (piece_basis_generator E V vt g' component') (f a) =
          image v (piece_basis_generator D S st g component a).
Proof.
  subst g'. exact (certified_piece_chain_action D E T U S V ambient target cut cut'
    xs ys names names' distinct distinct' rho v certified inputs output g bound bound').
Qed.

Section ImageCuts.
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
Local Lemma source_split : tree_inputs old = left ++ root insert :: right.
Proof. exact (proj1 (slot_context_boundary_inputs insert old new source)). Qed.

Local Lemma target_split : tree_inputs old' = map rho left ++ root insert' :: map rho right.
Proof. rewrite old_inputs, source_split, map_app. cbn [map]. now rewrite insert_root. Qed.

Local Lemma target_slot_exists :
  exists destination : slot_context insert' old' new', slot_input_index destination = h.
Proof.
  exact (corresponding_slot_of_image_cuts E U rho insert old new insert' old' new' source
    target en oc' ic' nc' old_inputs insert_inputs new_inputs old_root insert_root new_root).
Qed.

Local Lemma insert_width : a = a'.
Proof. now rewrite insert_inputs, length_map. Qed.

Definition gray_left_at_image_cuts :=
  forall (ob : h <= length (tree_inputs old)) (ib : 0 <= length (tree_inputs insert))
    (nb : h <= length (tree_inputs new)) n
    (outer : piece_components D old ot h) (inner : piece_components D insert it 0)
    (z : nu (tensor_complex (piece_complex D old ot h) (piece_complex D insert it 0)) n),
  exists (destination : slot_context insert' old' new'),
    let h' := slot_input_index destination in
    exists (ob' : h' <= length (tree_inputs old')) (ib' : 0 <= length (tree_inputs insert'))
      (nb' : h' <= length (tree_inputs new'))
      (outer' : piece_components E old' ot' h') (inner' : piece_components E insert' it' 0)
      (z' : nu (tensor_complex (piece_complex E old' ot' h') (piece_complex E insert' it' 0)) n),
    h' = h /\
    (forall i side, map (fun p => (piece_basis_generator E old' ot' h' outer' (fst p),
      piece_basis_generator E insert' it' 0 inner' (snd p))) (proj1_sig z' i side) =
      image_gray_pairs v (map (fun p => (piece_basis_generator D old ot h outer (fst p),
        piece_basis_generator D insert it 0 inner (snd p))) (proj1_sig z i side))) /\
    plug_rows_are_images v
      (piece_kernel_row D new nt h nb n
        (strict_action (slot_gray_left_neighbour D insert old new it ot nt source ib ob oud ind nd)
          n ((outer,inner),z)))
      (piece_kernel_row E new' nt' h' nb' n
        (strict_action (slot_gray_left_neighbour E insert' old' new' it' ot' nt' destination ib' ob' oud' ind' nd')
          n ((outer',inner'),z'))).

Theorem certified_connected_gray_left_at_image_cuts : gray_left_at_image_cuts.
Proof.
  intros ob ib nb n outer inner z.
  destruct target_slot_exists as (destination & index).
  set (h' := slot_input_index destination).
  assert (ob' : h' <= length (tree_inputs old')) by (unfold h'; now rewrite index, old_inputs, length_map).
  assert (ib' : 0 <= length (tree_inputs insert')) by apply Nat.le_0_l.
  assert (nb' : h' <= length (tree_inputs new')) by (unfold h'; now rewrite index, new_inputs, length_map).
  destruct (certified_chain_aligned_gap old old' oc oc' old_inputs old_root h h'
    ob ob' (eq_sym index) outer) as (outer' & f & cf & host).
  destruct (certified_chain_aligned_gap insert insert' ic ic' insert_inputs insert_root 0 0
    ib ib' eq_refl inner) as (inner' & k & ck & inserted).
  exists destination, ob', ib', nb', outer', inner'.
  exists (positive_tensor_transport _ _ _ _ f k cf ck n z). split; [exact index|]. split.
  - now apply positive_tensor_kernel_pairs.
  - intros i side. apply (positive_tensor_slot_gray_left_natural D E insert old new insert' old' new'
      it ot nt it' ot' nt' source destination oud ind nd oud' ind' nd' rho v left right
      source_split target_split).
    + exact (certified_host_edge_images D E T old ambient oc xs ys names rho v certified
        left right (root insert) source_split).
    + exact host.
    + exact inserted.
    + exact (certified_host_basis_arity D E T old ambient oc xs ys names distinct rho v
        certified h outer left right (root insert) source_split).
Qed.
Definition gray_right_at_image_cuts :=
  forall (ob : S h <= length (tree_inputs old)) (ib : a <= length (tree_inputs insert))
    (nb : h+a <= length (tree_inputs new)) n
    (outer : piece_components D old ot (S h)) (inner : piece_components D insert it a)
    (z : nu (tensor_complex (piece_complex D insert it a) (piece_complex D old ot (S h))) n),
  exists (destination : slot_context insert' old' new'),
    let h' := slot_input_index destination in
    exists (ob' : S h' <= length (tree_inputs old')) (ib' : a' <= length (tree_inputs insert'))
      (nb' : h'+a' <= length (tree_inputs new'))
      (outer' : piece_components E old' ot' (S h')) (inner' : piece_components E insert' it' a')
      (z' : nu (tensor_complex (piece_complex E insert' it' a') (piece_complex E old' ot' (S h'))) n),
    h' = h /\
    h' + a' = h + a /\
    (forall i side, Permutation (map (fun p => (piece_basis_generator E old' ot' (S h') outer' (snd p),
      piece_basis_generator E insert' it' a' inner' (fst p))) (proj1_sig z' i side))
      (image_gray_pairs v (map (fun p => (piece_basis_generator D old ot (S h) outer (snd p),
        piece_basis_generator D insert it a inner (fst p))) (proj1_sig z i side)))) /\
    plug_rows_are_images v
      (piece_kernel_row D new nt (h+a) nb n
        (strict_action (slot_gray_right_neighbour D insert old new it ot nt source ib ob oud ind nd)
          n ((inner,outer),z)))
      (piece_kernel_row E new' nt' (h'+a') nb' n
        (strict_action (slot_gray_right_neighbour E insert' old' new' it' ot' nt' destination ib' ob' oud' ind' nd')
          n ((inner',outer'),z'))).

Theorem certified_connected_gray_right_at_image_cuts : gray_right_at_image_cuts.
Proof.
  intros ob ib nb n outer inner z.
  destruct target_slot_exists as (destination & index).
  set (h' := slot_input_index destination).
  assert (ob' : S h' <= length (tree_inputs old')) by (unfold h'; now rewrite index, old_inputs, length_map).
  assert (ib' : a' <= length (tree_inputs insert')) by apply Nat.le_refl.
  assert (nb' : h'+a' <= length (tree_inputs new')) by (unfold h'; now rewrite index, <- insert_width, new_inputs, length_map).
  destruct (certified_chain_aligned_gap old old' oc oc' old_inputs old_root (S h) (S h')
    ob ob' (f_equal S (eq_sym index)) outer) as (outer' & f & cf & host).
  destruct (certified_chain_aligned_gap insert insert' ic ic' insert_inputs insert_root a a'
    ib ib' insert_width inner) as (inner' & k & ck & inserted).
  exists destination, ob', ib', nb', outer', inner'.
  exists (positive_tensor_transport _ _ _ _ k f ck cf n z). split; [exact index|].
  split; [unfold h'; now rewrite index, <- insert_width|]. split.
  - now apply positive_tensor_kernel_pairs_insert_first.
  - intros i side. apply (positive_tensor_slot_gray_right_natural D E insert old new insert' old' new'
      it ot nt it' ot' nt' source destination oud ind nd oud' ind' nd' rho v left right
      source_split target_split).
    + exact (certified_host_edge_images D E T old ambient oc xs ys names rho v certified
        left right (root insert) source_split).
    + exact host.
    + exact inserted.
    + exact (certified_host_basis_arity D E T old ambient oc xs ys names distinct rho v
        certified (S h) outer left right (root insert) source_split).
Qed.
End ImageCuts.
End Certified.

Theorem certified_connected_gray_plug D E T U (ambient : planar D T) (target : planar E U)
    xs ys (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys)
    (distinct : NoDup xs) (distinct' : NoDup ys) rho v
    (certified : planar_assignment D E xs ys rho v)
    insert old new (source : slot_context insert old new)
    (ic : connected_subtree insert T) (oc : connected_subtree old T) (nc : connected_subtree new T) :
  exists insert' old' new' (ic' : connected_subtree insert' U) (oc' : connected_subtree old' U)
    (nc' : connected_subtree new' U),
    planar_cut_image U insert insert' rho /\ planar_cut_image U old old' rho /\
    planar_cut_image U new new' rho /\
    gray_left_at_image_cuts D E T U ambient target xs ys names names' distinct distinct' v
      insert old new insert' old' new' ic oc nc ic' oc' nc' source /\
    gray_right_at_image_cuts D E T U ambient target xs ys names names' distinct distinct' v
      insert old new insert' old' new' ic oc nc ic' oc' nc' source.
Proof.
  destruct (certified_slot_image_cuts D E T U ambient target xs ys names names' distinct distinct'
    rho v certified insert old new source ic oc nc)
    as (insert' & old' & new' & destination &
      (ic' & insert_inputs & insert_root) & (oc' & old_inputs & old_root) &
      (nc' & new_inputs & new_root) & at_slot).
  exists insert', old', new', ic', oc', nc'.
  split; [now repeat split|]. split; [now repeat split|]. split; [now repeat split|].
  split.
  - exact (certified_connected_gray_left_at_image_cuts D E T U ambient target xs ys names names'
      distinct distinct' rho v certified insert old new insert' old' new' ic oc nc ic' oc' nc'
      old_inputs insert_inputs new_inputs old_root insert_root new_root source).
  - exact (certified_connected_gray_right_at_image_cuts D E T U ambient target xs ys names names'
      distinct distinct' rho v certified insert old new insert' old' new' ic oc nc ic' oc' nc'
      old_inputs insert_inputs new_inputs old_root insert_root new_root source).
Qed.

Theorem positive_transport_realizes_piece_action D E T U S V
    (ambient : planar D T) (target : planar E U)
    (cut : connected_subtree S T) (cut' : connected_subtree V U)
    g g' bound bound' v n
    (c : piece_components D S (proj1 (connected_subtree_properties D T S cut) ambient) g)
    (c' : piece_components E V (proj1 (connected_subtree_properties E U V cut') target) g')
    f (preserves : positive_chain_map _ _ f)
    (x : nu (piece_complex D S (proj1 (connected_subtree_properties D T S cut) ambient) g) n) :
  (forall a, map (piece_basis_generator E V (proj1 (connected_subtree_properties E U V cut') target) g' c')
      (f a) = image v
      (piece_basis_generator D S (proj1 (connected_subtree_properties D T S cut) ambient) g c a)) ->
  plug_rows_are_images v
    (semantic_piece_row D T S ambient cut g bound n (c,x))
    (semantic_piece_row E U V target cut' g' bound' n (c',positive_transport_nu _ _ _ preserves n x)).
Proof.
  intros reads i side.
  set (read_source := piece_basis_generator D S (proj1 (connected_subtree_properties D T S cut) ambient) g c).
  set (read_target := piece_basis_generator E V (proj1 (connected_subtree_properties E U V cut') target) g' c').
  change (Permutation (map read_target (flat_map f (proj1_sig x i side)))
    (flat_map (image v) (map read_source (proj1_sig x i side)))).
  apply Permutation_refl'.
  transitivity (flat_map (fun a => map read_target (f a)) (proj1_sig x i side)).
  - exact (CartesianChoices.map_flat_map_choices read_target f (proj1_sig x i side)).
  - transitivity (flat_map (fun a => image v (read_source a)) (proj1_sig x i side)).
    + apply flat_map_ext, reads.
    + symmetry. exact (BoundarySlots.flat_map_mapped (image v) read_source (proj1_sig x i side)).
Qed.

Theorem piece_rows_commuting_square_unique D E T U S V (ambient : planar D T) (target : planar E U)
    (cut : connected_subtree S T) (cut' : connected_subtree V U)
    ys (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys)
    g g' bound bound' v n (p : connected_piece_cells D T ambient S cut g bound n)
    (x y : connected_piece_cells E U target V cut' g' bound' n) :
  plug_rows_are_images v (semantic_piece_row D T S ambient cut g bound n p)
    (semantic_piece_row E U V target cut' g' bound' n x) ->
  plug_rows_are_images v (semantic_piece_row D T S ambient cut g bound n p)
    (semantic_piece_row E U V target cut' g' bound' n y) ->
  piece_cell_equal E V (proj1 (connected_subtree_properties E U V cut') target) g' bound' n x y.
Proof.
  intros first second. apply (semantic_piece_rows_determine_cell E U V target cut' ys names' distinct').
  intros i side. transitivity (flat_map (image v) (semantic_piece_row D T S ambient cut g bound n p i side)).
  - apply first.
  - symmetry. apply second.
Qed.
