(* The certified row action satisfies the intrinsic slot laws. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu NuStrictMaps PlanarPieces
  PositiveTransport PositiveTensorTransport StrictPositiveRelations SlotGeometry SlotPlugging
  SlotConnected SlotGrayAction.
From CaTTExp.Facts Require Import GeneratorGapUniqueness PlanarPlugRows PlanarPositivePlugImage PlanarImageRows PlanarImageFunctor
  PlanarSemanticAction CertifiedGrayTensorAction CertifiedConnectedGrayPlug IntrinsicPositiveMaps
  PlanarStructureMaps.
Import ListNotations.

Definition certified_piece_family D E T U ambient target v :
    piece_map_family D E T U ambient target :=
  fun S V cut cut' g bound bound' =>
    planar_piece_action D E T U S V ambient target cut cut' g bound bound' v.

Theorem certified_piece_family_aligned D E T U ambient target v S V cut cut'
    g g' bound bound' (aligned : g = g') n x y :
  piece_action_at_gaps D E T U ambient target (certified_piece_family D E T U ambient target v)
    S V cut cut' g g' bound bound' aligned n x y <->
  plug_rows_are_images v (semantic_piece_row D T S ambient cut g bound n x)
    (semantic_piece_row E U V target cut' g' bound' n y).
Proof. now destruct aligned. Qed.

Section Certified.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U)
  (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).
Context (insert old new insert' old' new' : tree)
  (ic : connected_subtree insert T) (oc : connected_subtree old T) (nc : connected_subtree new T)
  (ic' : connected_subtree insert' U) (oc' : connected_subtree old' U) (nc' : connected_subtree new' U).
Context (ii : tree_inputs insert' = map rho (tree_inputs insert))
  (oi : tree_inputs old' = map rho (tree_inputs old))
  (ir : root insert' = rho (root insert)) (orr : root old' = rho (root old)).
Context (slot : slot_context insert old new) (slot' : slot_context insert' old' new').
Local Abbreviation family := (certified_piece_family D E T U ambient target v).
Local Abbreviation h := (slot_input_index slot).
Local Abbreviation h' := (slot_input_index slot').
Local Abbreviation a := (length (tree_inputs insert)).
Local Abbreviation a' := (length (tree_inputs insert')).
Context (index : h = h') (width : a = a').
Local Abbreviation it := (proj1 (connected_subtree_properties D T insert ic) ambient).
Local Abbreviation ot := (proj1 (connected_subtree_properties D T old oc) ambient).
Local Abbreviation nt := (proj1 (connected_subtree_properties D T new nc) ambient).
Local Abbreviation it' := (proj1 (connected_subtree_properties E U insert' ic') target).
Local Abbreviation ot' := (proj1 (connected_subtree_properties E U old' oc') target).
Local Abbreviation nt' := (proj1 (connected_subtree_properties E U new' nc') target).
Local Abbreviation dn := (Permutation_NoDup (Permutation_sym names) distinct).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').
Context (od : NoDup (tree_vars old)) (id : NoDup (tree_vars insert)) (nd : NoDup (tree_vars new)).
Local Abbreviation od' := (connected_subtree_nodup _ _ oc' en).
Local Abbreviation id' := (connected_subtree_nodup _ _ ic' en).
Local Abbreviation nd' := (connected_subtree_nodup _ _ nc' en).
Local Abbreviation left := (slot_inputs (slot_context_left slot)).
Local Abbreviation right := (slot_inputs (slot_context_right slot)).
Local Lemma source_split : tree_inputs old = left ++ root insert :: right.
Proof. exact (proj1 (slot_context_boundary_inputs insert old new slot)). Qed.
Local Lemma target_split : tree_inputs old' = map rho left ++ root insert' :: map rho right.
Proof. rewrite oi, source_split, map_app. cbn [map]. now rewrite ir. Qed.
Local Abbreviation untouched := (certified_host_edge_images D E T old ambient oc xs ys names rho v
  certified left right (root insert) source_split).
Local Abbreviation host_basis g c := (certified_host_basis_arity D E T old ambient oc xs ys names distinct
  rho v certified g c left right (root insert) source_split).
Local Abbreviation host_cert og og' :=
  (semantic_positive_certificate D E T U old old' ambient target oc oc' v og og').
Local Abbreviation insert_cert ig ig' :=
  (semantic_positive_certificate D E T U insert insert' ambient target ic ic' v ig ig').

Local Lemma host_rows_formed og ob n (x : connected_piece_cells D T ambient old oc og ob n) :
  plug_host_rows_formed v left right (piece_kernel_row D old ot og ob n x).
Proof.
  intros i side. unfold piece_kernel_row, piece_basis_chain.
  apply Forall_map, Forall_forall. intros k _. exact (host_basis og (fst x) k).
Qed.

Local Lemma host_certificate_iff og og' ob ob' (equal : og = og') n x x' :
  positive_component_relation (host_cert og og') n x x' <->
  piece_action_at_gaps D E T U ambient target family old old' oc oc' og og' ob ob' equal n x x'.
Proof.
  rewrite certified_piece_family_aligned.
  exact (semantic_positive_relation_iff D E T U old old' ambient target oc oc' xs ys names names'
    distinct distinct' rho v certified oi orr og og' ob ob' equal n x x').
Qed.

Local Lemma insert_certificate_iff ig ig' ib ib' (equal : ig = ig') n y y' :
  positive_component_relation (insert_cert ig ig') n y y' <->
  piece_action_at_gaps D E T U ambient target family insert insert' ic ic' ig ig' ib ib' equal n y y'.
Proof.
  rewrite certified_piece_family_aligned.
  exact (semantic_positive_relation_iff D E T U insert insert' ambient target ic ic' xs ys names names'
    distinct distinct' rho v certified ii ir ig ig' ib ib' equal n y y').
Qed.

Theorem certified_preserves_outer_plug :
  preserves_outer_plug D E T U ambient target en family insert old new insert' old' new'
    ic oc nc ic' oc' nc' slot slot' od id nd index width.
Proof.
  intros og ob ob' ig ib ib' nb nb' n x y x' y' host inserted.
  apply certified_piece_family_aligned.
  exact (image_slot_outer_rows D E insert old new insert' old' new' it ot nt it' ot' nt'
    slot slot' od id nd od' id' nd' rho v left right source_split target_split untouched
    ig og ig og n ib ob nb ib' ob' nb' x y x' y' (host_rows_formed og ob n x) host inserted).
Qed.

Theorem certified_preserves_inner_plug :
  preserves_inner_plug D E T U ambient target en family insert old new insert' old' new'
    ic oc nc ic' oc' nc' slot slot' od id nd index.
Proof.
  intros og ob ob' ig ib ib' nb nb' n x y x' y' host inserted.
  apply certified_piece_family_aligned.
  exact (image_slot_inner_rows D E insert old new insert' old' new' it ot nt it' ot' nt'
    slot slot' od id nd od' id' nd' rho v left right source_split target_split untouched
    ig og ig og n ib ob nb ib' ob' nb' x y x' y' (host_rows_formed og ob 0 x) host inserted).
Qed.

Theorem certified_preserves_left_gray_plug :
  preserves_left_gray_plug D E T U ambient target en family insert old new insert' old' new'
    ic oc nc ic' oc' nc' slot slot' od id nd index.
Proof.
  intros ob ob' ib ib' nb nb'.
  exists (positive_component_relation (tensor_positive_certificate (host_cert h h') (insert_cert 0 0))).
  split.
  - apply positive_tensor_relation_strict.
    + exact (semantic_positive_certificate_total D E T U old old' ambient target oc oc' xs ys names names'
        distinct distinct' rho v certified oi orr h h' ob ob' index).
    + exact (semantic_positive_certificate_total D E T U insert insert' ambient target ic ic' xs ys names names'
        distinct distinct' rho v certified ii ir 0 0 ib ib' eq_refl).
    + exact (semantic_positive_certificate_unique D E T U old old' ambient target oc oc' ys names' distinct' v h h' ob ob').
    + exact (semantic_positive_certificate_unique D E T U insert insert' ambient target ic ic' ys names' distinct' v 0 0 ib ib').
  - split.
    + intros n m x y x' y' host inserted.
      apply (positive_tensor_relation_extension (host_cert h h') (insert_cert 0 0)).
      * now apply (proj2 (host_certificate_iff h h' ob ob' index n x x')).
      * now apply (proj2 (insert_certificate_iff 0 0 ib ib' eq_refl m y y')).
    + intros n [[outer inner] z] z' ([outer' inner'] & f_tensor & tensor_certificate &
        (f & k & cf & ck & host & inserted & ->) & graph).
      apply certified_piece_family_aligned. intros i side.
      set (image_tensor := ((outer',inner'), positive_tensor_transport _ _ _ _ f k cf ck n z)).
      set (target_plug := slot_gray_left_neighbour E insert' old' new' it' ot' nt' slot'
        ib' ob' od' id' nd').
      transitivity (piece_kernel_row E new' nt' h' nb' n (strict_action target_plug n image_tensor) i side).
      * symmetry. apply (semantic_rows_respect_piece_equal E U new' target nc' h' nb' n).
        apply strict_respects. exact graph.
      * exact (positive_tensor_slot_gray_left_natural D E insert old new insert' old' new'
          it ot nt it' ot' nt' slot slot' od id nd od' id' nd' rho v left right source_split target_split untouched
          ib ob nb ib' ob' nb' outer inner outer' inner' f k cf ck n z host inserted
          (host_basis h outer) i side).
Qed.
Theorem certified_preserves_right_gray_plug :
  preserves_right_gray_plug D E T U ambient target en family insert old new insert' old' new'
    ic oc nc ic' oc' nc' slot slot' od id nd index width.
Proof.
  intros ob ob' ib ib' nb nb'.
  exists (positive_component_relation (tensor_positive_certificate (insert_cert a a') (host_cert (S h) (S h')))).
  split.
  - apply positive_tensor_relation_strict.
    + exact (semantic_positive_certificate_total D E T U insert insert' ambient target ic ic' xs ys names names'
        distinct distinct' rho v certified ii ir a a' ib ib' width).
    + exact (semantic_positive_certificate_total D E T U old old' ambient target oc oc' xs ys names names'
        distinct distinct' rho v certified oi orr (S h) (S h') ob ob' (f_equal S index)).
    + exact (semantic_positive_certificate_unique D E T U insert insert' ambient target ic ic' ys names' distinct' v a a' ib ib').
    + exact (semantic_positive_certificate_unique D E T U old old' ambient target oc oc' ys names' distinct' v (S h) (S h') ob ob').
  - split.
    + intros n m x y x' y' host inserted.
      apply (positive_tensor_relation_extension (insert_cert a a') (host_cert (S h) (S h'))).
      * now apply (proj2 (insert_certificate_iff a a' ib ib' width n x x')).
      * now apply (proj2 (host_certificate_iff (S h) (S h') ob ob' (f_equal S index) m y y')).
    + intros n [[inner outer] z] z' ([inner' outer'] & f_tensor & tensor_certificate &
        (k & f & ck & cf & inserted & host & ->) & graph).
      apply certified_piece_family_aligned. intros i side.
      set (image_tensor := ((inner',outer'), positive_tensor_transport _ _ _ _ k f ck cf n z)).
      set (target_plug := slot_gray_right_neighbour E insert' old' new' it' ot' nt' slot'
        ib' ob' od' id' nd').
      transitivity (piece_kernel_row E new' nt' (h'+a') nb' n (strict_action target_plug n image_tensor) i side).
      * symmetry. apply (semantic_rows_respect_piece_equal E U new' target nc' (h'+a') nb' n).
        apply strict_respects. exact graph.
      * exact (positive_tensor_slot_gray_right_natural D E insert old new insert' old' new'
          it ot nt it' ot' nt' slot slot' od id nd od' id' nd' rho v left right source_split target_split untouched
          ib ob nb ib' ob' nb' outer inner outer' inner' f k cf ck n z host inserted
          (host_basis (S h) outer) i side).
Qed.
Theorem certified_preserves_slot :
  preserves_slot D E T U ambient target en family insert old new insert' old' new'
    ic oc nc ic' oc' nc' slot slot' od id nd index width.
Proof.
  split; [apply certified_preserves_outer_plug|].
  split; [apply certified_preserves_inner_plug|].
  split; [apply certified_preserves_left_gray_plug|apply certified_preserves_right_gray_plug].
Qed.
End Certified.
