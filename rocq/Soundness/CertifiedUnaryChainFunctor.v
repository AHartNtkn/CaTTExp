(* The simplex category embeds on the kernel unit-labelled chains. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarMaps.
From CaTTExp.Facts Require Import PlanarAssignments MapPreservingImageAssignment.
From CaTTExp.Soundness Require Import SimplicialSets PlanarUnaryMaps CertifiedPlanarAssignments
  CertifiedPlanarSite CertifiedUnaryChainObjects CertifiedUnaryChainMaps CertifiedUnaryTargets
  SetQuotients PlanarUnaryIntervals PlanarUnaryReadout PlanarUnaryOrdinalComparison.
Import ListNotations.

Definition certified_ordinal_map {m n} (f : SimplexMap m n) :
  CertifiedPlanarMap (certified_unary_chain m) (certified_unary_chain n) :=
  certified_planar_map_class (certified_ordinal_assignment f).

Theorem certified_ordinal_id n :
  certified_ordinal_map (simplex_id n) = certified_planar_map_id (certified_unary_chain n).
Proof.
  unfold certified_ordinal_map, certified_planar_map_id.
  apply certified_planar_map_class_eq, certified_unary_target_assignments_equal.
  intros x present object.
  destruct (certified_unary_chain_edge_index _ x present object) as [k ->]. rewrite certified_ordinal_assignment_edges. reflexivity.
Qed.

Theorem certified_ordinal_comp {l m n} (g : SimplexMap m n) (f : SimplexMap l m) :
  certified_ordinal_map (simplex_comp g f) =
  certified_planar_map_comp (certified_ordinal_map g) (certified_ordinal_map f).
Proof.
  unfold certified_ordinal_map. rewrite certified_planar_map_comp_class.
  apply certified_planar_map_class_eq, certified_unary_target_assignments_equal.
  intros x present object.
  destruct (certified_unary_chain_edge_index _ x present object) as [k ->]. change (assignment_edge (certified_ordinal_assignment (simplex_comp g f)) (2 * proj1_sig k)
    = assignment_edge (certified_ordinal_assignment g)
        (assignment_edge (certified_ordinal_assignment f) (2 * proj1_sig k))).
  rewrite !certified_ordinal_assignment_edges. reflexivity.
Qed.

Theorem certified_ordinal_faithful {m n} (f g : SimplexMap m n) :
  certified_ordinal_map f = certified_ordinal_map g -> f = g.
Proof.
  unfold certified_ordinal_map. intros equality.
  destruct (proj1 (certified_planar_map_class_eq _ _) equality) as [same _].
  apply simplex_map_ext. intros k. apply simplex_vertex_ext.
  assert (known : In (2 * proj1_sig k) (planar_object_names (certified_unary_chain m))).
  { apply certified_unary_chain_name. pose proof (proj2_sig k) as bound. change (proj1_sig k <= m) in bound. lia. }
  specialize (same _ known (planar_unary_lookup_edge (proj1_sig k))).
  rewrite !certified_ordinal_assignment_edges in same. lia.
Qed.

Local Lemma unary_edge_index_double c : Nat.div2 (2 * c) = c.
Proof. rewrite Nat.div2_div. now rewrite Nat.mul_comm, Nat.div_mul. Qed.

Local Lemma unary_assignment_positions {m n}
  (f : CertifiedPlanarAssignment (certified_unary_chain m) (certified_unary_chain n)) x :
  x <= m -> exists k : SimplexVertex n, assignment_edge f (2*x) = 2 * proj1_sig k.
Proof.
  intros bound. apply assigned_unary_edge.
  - apply certified_unary_chain_name. lia.
  - apply planar_unary_lookup_edge.
Qed.

Local Lemma unary_assignment_diagram {m n}
  (f : CertifiedPlanarAssignment (certified_unary_chain m) (certified_unary_chain n)) :
  planar_diagram_into_unary_chain n (fun x => Nat.div2 (assignment_edge f x)) (planar_unary_interval 0 m).
Proof.
  apply planar_diagram_into_unary_chain_iff, planar_interval_positions_iff.
  split.
  - change (Nat.div2 (assignment_edge f (2 * m)) <= n).
    destruct (unary_assignment_positions f m (Nat.le_refl m)) as [k ->].
    rewrite unary_edge_index_double. apply proj2_sig.
  - intros x before.
    assert (present : In (2*x+1) (planar_object_names (certified_unary_chain m))).
    { apply certified_unary_chain_name. lia. }
    pose (T := certified_unary_chain n).
    destruct (generator_planar_map_image _ _ _ _ _ _ _
      (2*x+1) [2*x] (2*S x) (planar_object_formed T) (Permutation_refl _)
      (planar_object_names_distinct T) (planar_assignment_maps _ _ _ _ _ _ (assignment_certificate f))
      present (planar_unary_lookup_arrow x)) as [a _].
    destruct (connected_unary_interval_endpoints _ _ _ (planar_map_connected a)) as
      [j [k [_ [order [_ [inputs output]]]]]].
    rewrite (planar_map_inputs a) in inputs.
    change ([assignment_edge f (2 * x)] = [2 * j]) in inputs.
    injection inputs as input. rewrite (planar_map_output a) in output.
    change (assignment_edge f (2 * x) = 2 * j) in input.
    change (assignment_edge f (2 * S x) = 2 * k) in output.
    change (Nat.div2 (assignment_edge f (2 * x)) <= Nat.div2 (assignment_edge f (2 * S x))).
    now rewrite input, output, !unary_edge_index_double.
Qed.

Theorem certified_ordinal_full {m n}
  (f : CertifiedPlanarMap (certified_unary_chain m) (certified_unary_chain n)) :
  exists g : SimplexMap m n, certified_ordinal_map g = f.
Proof.
  revert f. apply (quotient_induction (fun f => exists g : SimplexMap m n, certified_ordinal_map g = f)).
  intros f. exists (planar_chain_to_ordinal (unary_assignment_diagram f)).
  change (certified_planar_map_class (certified_ordinal_assignment
    (planar_chain_to_ordinal (unary_assignment_diagram f))) = certified_planar_map_class f).
  apply certified_planar_map_class_eq, certified_unary_target_assignments_equal.
  intros x present object.
  destruct (certified_unary_chain_edge_index _ x present object) as [k ->].
  rewrite certified_ordinal_assignment_edges.
  change (2 * Nat.div2 (assignment_edge f (2 * proj1_sig k)) = assignment_edge f (2 * proj1_sig k)).
  destruct (unary_assignment_positions f _ (proj2_sig k)) as [j ->].
  now rewrite unary_edge_index_double.
Qed.
