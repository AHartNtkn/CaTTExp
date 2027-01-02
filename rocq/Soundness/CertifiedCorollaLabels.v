(* The source of a vertex label map has one active gap. The target
   can have several factors there, ordered by the image cut's word. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces DirectedComplex PositiveTransport BasisAtoms.
From CaTTExp.Facts Require Import PlanarUniformAction CertifiedGrayTensorAction PlanarSemanticAction GeneratorGapUniqueness
  PlanarDeclarationAtom PlanarDiagramDefinitions PlanarMapValues KernelPieces PastingOrder AssignmentSemanticDiagram.
From CaTTExp.Soundness Require Import CertifiedPlanarAssignments CertifiedPlanarSite PlanarAssignmentCongruence.
Import ListNotations.

Definition label_corolla P gap out ins := Vertex P gap out (map Edge ins).

Local Lemma edge_words inputs :
  concat (map input_word (map Edge inputs)) = map word_input inputs.
Proof. induction inputs; cbn; congruence. Qed.

Local Lemma input_prefix_offset xs n w :
  vertices_with_gaps n (map word_input xs ++ w) = vertices_with_gaps (n + length xs) w.
Proof.
  revert n. induction xs as [|x xs IH]; intros n; cbn.
  - now rewrite Nat.add_0_r.
  - rewrite IH. now rewrite Nat.add_succ_r.
Qed.

Local Lemma edge_words_no_vertices xs n :
  vertices_with_gaps n (map word_input xs) = [].
Proof. revert n. induction xs; cbn; auto. Qed.

Theorem corolla_gap_vertices P gap out ins :
  gap <= length ins -> gap_vertices (label_corolla P gap out ins) =
    [(gap, label_corolla P gap out ins)].
Proof.
  intro bound. unfold gap_vertices; unfold label_corolla at 1.
  cbn [input_word].
  rewrite !firstn_map, !skipn_map, !edge_words.
  rewrite input_prefix_offset. cbn [vertices_with_gaps Nat.add].
  rewrite length_firstn, Nat.min_l by exact bound.
  now rewrite edge_words_no_vertices.
Qed.

Theorem corolla_gap_label_factors P gap out ins h :
  gap <= length ins ->
  gap_factors (label_corolla P gap out ins) h =
    if has_shape (label_corolla P gap out ins) && Nat.eqb gap h
    then [label_corolla P gap out ins] else [].
Proof.
  intro bound. unfold gap_factors. rewrite corolla_gap_vertices by exact bound.
  cbn [filter]. unfold shape_in_gap. cbn [fst snd].
  now destruct (has_shape (label_corolla P gap out ins) && Nat.eqb gap h)%bool.
Qed.

Section VertexImage.
  Context {A B : CertifiedPlanarObject} (f : CertifiedPlanarAssignment A B).
  Context {P gap out ins} (source_cut : connected_subtree (label_corolla P gap out ins) (planar_object_tree A)).
  Local Abbreviation S := (label_corolla P gap out ins).
  Local Abbreviation source_typed := (proj1 (connected_subtree_properties _ _ _ source_cut) (planar_object_formed A)).
  Local Abbreviation target_typed V cut := (proj1 (connected_subtree_properties _ _ V cut) (planar_object_formed B)).

  Theorem certified_vertex_label_image :
    exists V (cut : connected_subtree V (planar_object_tree B)),
      tree_inputs V = map (assignment_edge f) (tree_inputs S) /\ root V = assignment_edge f (root S) /\
      (forall W, planar_cut_image (planar_object_tree B) S W (assignment_edge f) -> V = W) /\
      forall h, h <= length (tree_inputs S) ->
      gap_factors S h = (if has_shape S && Nat.eqb gap h then [S] else []) /\
      forall c : piece_components _ S source_typed h,
      exists c' (action : dc_basis (piece_complex _ S source_typed h) ->
        list (dc_basis (piece_complex _ V (target_typed V cut) h))),
        positive_chain_map _ _ action /\
        forall a, map (piece_basis_generator _ V (target_typed V cut) h c') (action a) =
          image (assignment_value f) (piece_basis_generator _ S source_typed h c a).
  Proof.
    destruct (certified_cut_image_total _ _ _ _ (planar_object_formed A) (planar_object_formed B)
      (planar_object_names A) (planar_object_names B) (Permutation_refl _) (Permutation_refl _)
      (planar_object_names_distinct A) (planar_object_names_distinct B)
      _ _ (assignment_certificate f) S source_cut)
      as (V & (cut & inputs & output) & unique).
    exists V, cut. split; [exact inputs|]. split; [exact output|]. split; [exact unique|].
    intros h bound. split.
    - apply corolla_gap_label_factors.
      pose proof source_typed as typed. unfold label_corolla in typed.
      inversion typed as [|? ? ? ? ? gap_bound ? ?].
      now rewrite length_map in gap_bound.
    - assert (other_bound : h <= length (tree_inputs V)) by now rewrite inputs, length_map.
      exact (certified_piece_chain_action _ _ _ _ _ _ (planar_object_formed A) (planar_object_formed B)
        source_cut cut (planar_object_names A) (planar_object_names B)
        (Permutation_refl _) (Permutation_refl _) (planar_object_names_distinct A) (planar_object_names_distinct B)
        _ _ (assignment_certificate f) inputs output h bound other_bound).
  Qed.
End VertexImage.

Definition same_certified_corolla_actions {A B : CertifiedPlanarObject}
    (f k : CertifiedPlanarAssignment A B) :=
  forall P g Y ins (cut : connected_subtree (label_corolla P g Y ins) (planar_object_tree A)),
    let corolla := label_corolla P g Y ins in
    let typed := proj1 (connected_subtree_properties _ _ _ cut) (planar_object_formed A) in
    forall component b,
      let G := piece_basis_generator (planar_object_lookup A) corolla typed g component b in
      Permutation (image (assignment_value f) G) (image (assignment_value k) G).

(* The atom for each declaration lies at its parent vertex's gap. *)
Local Lemma certified_corolla_images_determine_assignment {A B : CertifiedPlanarObject}
    (f k : CertifiedPlanarAssignment A B) :
  (forall x, In x (planar_object_names A) -> planar_object_lookup A x = star ->
    assignment_edge f x = assignment_edge k x) ->
  same_certified_corolla_actions f k ->
  equivalent_planar_assignment f k.
Proof.
  intros edges gap_maps. split; [exact edges|].
  intros c present.
  pose (D := planar_object_lookup A).
  destruct (planar_declaration_site D (planar_object_tree A) c (planar_object_formed A) present)
    as [object | (P & g & Y & Ts & vertex & globe & local & _)].
  - destruct (assignment_preserves_edges f c present object) as [_ [_ vf]].
    destruct (assignment_preserves_edges k c present object) as [_ [_ vk]].
    now rewrite vf, vk, (edges c present object).
  - set (ins := map root Ts).
    assert (cut : connected_subtree (label_corolla P g Y ins) (planar_object_tree A)).
    { apply (PlanarMapValues.vertex_cut_occurs _ (Vertex P g Y Ts) _ vertex).
      unfold label_corolla, ins. rewrite map_map.
      apply cut_vertex, PlanarMapValues.cut_children_at_roots. }
    assert (local_globe : globular D g (maps (map var ins) (var Y)) P).
    { unfold ins. now rewrite map_map. }
    destruct (local_declaration_atom D (planar_object_tree A) (planar_object_formed A)
      (planar_object_names A) (Permutation_refl _) (planar_object_names_distinct A)
      P g Y ins local_globe cut c local) as (b & x & degree & atom & rows).
    pose proof (rows (levels (D c)) false) as row.
    pose proof (atom_top _ _ _ atom false) as top. rewrite degree in top.
    unfold semantic_piece_row, piece_basis_chain in row.
    rewrite top, (PlanarDeclarationAtom.local_label_top D P g Y ins local_globe c local false) in row.
    pose proof (f_equal (hd (GE 0)) row) as generator.
    cbn [map hd] in generator.
    specialize (gap_maps P g Y ins cut (fst x) b).
    change (Permutation (image (assignment_value f) (piece_basis_generator D _ _ g (fst x) b))
      (image (assignment_value k) (piece_basis_generator D _ _ g (fst x) b))) in gap_maps.
    rewrite generator in gap_maps.
    assert (base : base_of (view (D c)) = Some (map var ins, var Y)).
    { exact (PlanarDeclarationAtom.local_base D P g Y ins local_globe c local). }
    assert (directed : all_to (D c)).
    { destruct (pasting_lookup_classification D (planar_object_names A) (planar_object_pasting A) c present)
        as [object | (? & ? & _ & directed)]; [|exact directed].
      now rewrite object in base. }
    assert (recover : forall m : CertifiedPlanarAssignment A B,
      image (assignment_value m) (GN c (map GE ins)) = assignment_value m c).
    { intros m. exact (assignment_on_declaration_generator D (planar_object_lookup B)
        (planar_object_tree A) (planar_object_formed A)
        (planar_object_names A) (planar_object_names B) (Permutation_refl _)
        _ _ (assignment_certificate m) c ins Y present base directed). }
    now rewrite !recover in gap_maps.
Qed.

Theorem certified_planar_map_corolla_readout {A B : CertifiedPlanarObject}
    (f k : CertifiedPlanarAssignment A B) :
  certified_planar_map_class f = certified_planar_map_class k <->
  (forall x, In x (planar_object_names A) -> planar_object_lookup A x = star ->
    assignment_edge f x = assignment_edge k x) /\
  same_certified_corolla_actions f k.
Proof.
  rewrite certified_planar_map_class_eq. split.
  - intros [edges values]. split; [exact edges|].
    intros P g Y ins cut corolla typed c b G.
    pose proof (connected_subtree_survivors_nodup corolla (planar_object_tree A) (planar_object_names A)
      cut (Permutation_refl _) (planar_object_names_distinct A)) as distinct.
    pose proof (piece_basis_generator_spec _ corolla typed g c b distinct) as represented.
    assert (formed : piece (planar_object_lookup A) (planar_object_names A) G
      (tree_inputs corolla) (root corolla)).
    { assert (realized : exists fixed active, generator_realizes_piece _ corolla typed g G fixed active).
      { exists c, b. exact represented. }
      exact (proj1 (proj2 (connected_piece_generator_realization _ _ _ corolla (planar_object_formed A)
        typed g G (Permutation_refl _) (planar_object_names_distinct A) cut) realized)). }
    exact (proj1 (planar_chain_congruence_mutual _ _ _ _ values) _ _ _ formed).
  - intros [edges actions]. now apply certified_corolla_images_determine_assignment.
Qed.
