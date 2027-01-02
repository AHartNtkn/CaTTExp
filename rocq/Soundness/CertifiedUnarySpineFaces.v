(* The faces of the binary spine are injective and meet precisely
   at the shared middle vertex on every planar source. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Soundness Require Import SimplicialSets SetQuotients UnaryChainSite PlanarUnaryMaps
  CertifiedPlanarAssignments CertifiedPlanarSite CertifiedUnaryChainObjects
  CertifiedUnaryTargets CertifiedUnaryChainMaps CertifiedUnaryChainFunctor.

Local Abbreviation E := certified_ordinal_map.
Local Abbreviation C := @certified_planar_map_comp.

Theorem certified_unary_face_cancel {A m n} (e : SimplexMap m n) :
  (forall x y, simplex_at e x = simplex_at e y -> x = y) ->
  forall (f g : CertifiedPlanarMap A (certified_unary_chain m)), C _ _ _ (E e) f = C _ _ _ (E e) g -> f = g.
Proof.
  intros injective.
  apply (quotient_induction (fun f => forall g, C _ _ _ (E e) f = C _ _ _ (E e) g -> f = g)).
  intros f.
  apply (quotient_induction (fun g => C _ _ _ (E e) (certified_planar_map_class f) =
    C _ _ _ (E e) g -> certified_planar_map_class f = g)).
  intros g.
  change (C _ _ _ (E e) (certified_planar_map_class f) =
    C _ _ _ (E e) (certified_planar_map_class g) -> certified_planar_map_class f = certified_planar_map_class g).
  unfold certified_ordinal_map. rewrite !certified_planar_map_comp_class.
  intros equal. destruct (proj1 (certified_planar_map_class_eq _ _) equal) as [same _].
  apply certified_planar_map_class_eq, certified_unary_target_assignments_equal.
  intros x present object.
  destruct (assigned_unary_edge A m f x present object) as [i fi].
  destruct (assigned_unary_edge A m g x present object) as [j gj].
  specialize (same x present object). cbn [certified_planar_assignment_comp assignment_edge] in same.
  rewrite fi, gj, !certified_ordinal_assignment_edges in same.
  assert (i = j) by (apply injective, simplex_vertex_ext; lia).
  now rewrite fi, gj, H.
Qed.

Local Lemma first_edge_position x : proj1_sig (simplex_at unary_chain_first_edge x) = proj1_sig x.
Proof. destruct x as [[|[|x]] bound]; cbn in *; lia. Qed.

Local Lemma last_edge_position x : proj1_sig (simplex_at unary_chain_last_edge x) = S (proj1_sig x).
Proof. destruct x as [[|[|x]] bound]; cbn in *; lia. Qed.

Lemma certified_unary_first_face_cancel A (f g : CertifiedPlanarMap A (certified_unary_chain 1)) :
  C _ _ _ (E unary_chain_first_edge) f = C _ _ _ (E unary_chain_first_edge) g -> f = g.
Proof.
  apply certified_unary_face_cancel. intros x y equal. apply simplex_vertex_ext.
  change (proj1_sig x = proj1_sig y). rewrite <- (first_edge_position x), <- (first_edge_position y).
  now rewrite equal.
Qed.

Lemma certified_unary_last_face_cancel A (f g : CertifiedPlanarMap A (certified_unary_chain 1)) :
  C _ _ _ (E unary_chain_last_edge) f = C _ _ _ (E unary_chain_last_edge) g -> f = g.
Proof.
  apply certified_unary_face_cancel. intros x y equal. apply simplex_vertex_ext.
  pose proof (f_equal (@proj1_sig _ _) equal) as positions. rewrite !last_edge_position in positions. lia.
Qed.

Local Definition collapse : SimplexMap 1 0 :=
  simplicial_at (simplicial_terminal (standard_simplex 1)) 1 (simplex_id 1).

Theorem certified_unary_faces_intersect A (f g : CertifiedPlanarMap A (certified_unary_chain 1)) :
  C _ _ _ (E unary_chain_first_edge) f = C _ _ _ (E unary_chain_last_edge) g ->
  exists h : CertifiedPlanarMap A (certified_unary_chain 0),
    f = C _ _ _ (E unary_chain_last_vertex) h /\ g = C _ _ _ (E unary_chain_first_vertex) h.
Proof.
  revert f g.
  apply (quotient_induction (fun f => forall g,
    C _ _ _ (E unary_chain_first_edge) f = C _ _ _ (E unary_chain_last_edge) g ->
    exists h : CertifiedPlanarMap A (certified_unary_chain 0),
      f = C _ _ _ (E unary_chain_last_vertex) h /\ g = C _ _ _ (E unary_chain_first_vertex) h)).
  intros f.
  apply (quotient_induction (fun g => C _ _ _ (E unary_chain_first_edge) (certified_planar_map_class f) =
    C _ _ _ (E unary_chain_last_edge) g ->
    exists h : CertifiedPlanarMap A (certified_unary_chain 0),
      certified_planar_map_class f = C _ _ _ (E unary_chain_last_vertex) h /\
      g = C _ _ _ (E unary_chain_first_vertex) h)).
  intros g equal.
  change (C _ _ _ (E unary_chain_first_edge) (certified_planar_map_class f) =
    C _ _ _ (E unary_chain_last_edge) (certified_planar_map_class g)) in equal.
  unfold certified_ordinal_map in equal. rewrite !certified_planar_map_comp_class in equal.
  destruct (proj1 (certified_planar_map_class_eq _ _) equal) as [same _].
  pose (h := certified_planar_assignment_comp (certified_ordinal_assignment collapse) f).
  exists (certified_planar_map_class h).
  change (certified_planar_map_class f = C _ _ _ (E unary_chain_last_vertex) (certified_planar_map_class h) /\
    certified_planar_map_class g = C _ _ _ (E unary_chain_first_vertex) (certified_planar_map_class h)).
  unfold certified_ordinal_map. rewrite !certified_planar_map_comp_class.
  assert (at_middle : forall x, In x (planar_object_names A) -> planar_object_lookup A x = star ->
    assignment_edge f x = 2 /\ assignment_edge g x = 0 /\ assignment_edge h x = 0).
  { intros x present object.
    destruct (assigned_unary_edge A 1 f x present object) as [i fi].
    destruct (assigned_unary_edge A 1 g x present object) as [j gj].
    specialize (same x present object). cbn [certified_planar_assignment_comp assignment_edge] in same.
    rewrite fi, gj, !certified_ordinal_assignment_edges, first_edge_position, last_edge_position in same.
    pose proof (proj2_sig i) as bound. change (proj1_sig i <= 1) in bound.
    assert (h_zero : assignment_edge h x = 0).
    { change (assignment_edge (certified_ordinal_assignment collapse) (assignment_edge f x) = 0).
      rewrite fi, certified_ordinal_assignment_edges.
      pose proof (proj2_sig (simplex_at collapse i)) as within.
      change (proj1_sig (simplex_at collapse i) <= 0) in within. lia. }
    split; [ |split]; lia. }
  split; apply certified_planar_map_class_eq, certified_unary_target_assignments_equal;
    intros x present object; destruct (at_middle x present object) as [fi [gj zero]];
    cbn [certified_planar_assignment_comp assignment_edge]; rewrite zero.
  - rewrite fi. exact (eq_sym (certified_ordinal_assignment_edges unary_chain_last_vertex (exist _ 0 (Nat.le_refl 0)))).
  - rewrite gj. exact (eq_sym (certified_ordinal_assignment_edges unary_chain_first_vertex (exist _ 0 (Nat.le_refl 0)))).
Qed.
