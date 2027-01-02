(* On the certified planar site, even arbitrary source objects have
   at most one map into a unary target with prescribed edge images. *)
From Stdlib Require Import Lists.List Lia Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import BoundaryOrder PastingOrder KernelPieces TreeEnumeration PlanarAssignments
  PlanarMapValues PlanarMapSubstitution PlanarSemanticDiagram MapPreservingImageAssignment
  SimultaneousWhiskValueVariables.
From CaTTExp.Soundness Require Import SimplicialSets PlanarUnaryIntervals PlanarUnaryMaps
  CertifiedPlanarAssignments CertifiedUnaryChainObjects.
Import ListNotations.

Local Lemma planar_declaration_output_object D xs c ins out :
  pasting D xs -> In c xs -> base_of (view (D c)) = Some (map var ins, var out) ->
  In out xs /\ D out = star.
Proof.
  intros (T & typed & order) declared base.
  destruct (planar_declaration_site D T c typed
    (Permutation_in c (Permutation_sym order) declared))
    as [object | (P & g & Y & Ts & vertex & globe & known & _)].
  - now rewrite object in base.
  - pose proof (proj1 (globe_bases D g) _ P globe c known) as known_base.
    rewrite base in known_base. cbn [view base_of] in known_base.
    assert (out = Y) by congruence. subst out.
    destruct (SimultaneousWhiskValueVariables.planar_retained_vertex D T _ typed vertex)
      as [retained names].
    split.
    + apply (Permutation_in _ order), names. now left.
    + exact (planar_root _ _ retained).
Qed.

Local Lemma unary_target_degrees n :
  (forall G ins out, piece planar_unary_lookup (planar_object_names (certified_unary_chain n)) G ins out ->
    degree planar_unary_lookup G = 0) /\
  (forall Gs ins outs, pieces planar_unary_lookup (planar_object_names (certified_unary_chain n)) Gs ins outs ->
    sum (degree planar_unary_lookup) Gs = 0).
Proof.
  apply piece_mutual_ind.
  - reflexivity.
  - intros c ins out Gs leaves known _ base _ _ zero.
    change (levels (planar_unary_lookup c) + sum (degree planar_unary_lookup) Gs = 0).
    rewrite zero.
    destruct (certified_unary_chain_declaration n c known) as
      [[_ [_ [_ object]]] | [? [_ [_ arrow]]]].
    + now rewrite object in base.
    + now rewrite arrow.
  - reflexivity.
  - intros G Gs ins ins' X Xs _ zero _ zeros.
    change (degree planar_unary_lookup G + sum (degree planar_unary_lookup) Gs = 0).
    now rewrite zero, zeros.
Qed.

Theorem certified_unary_target_assignments_equal A n
  (f g : CertifiedPlanarAssignment A (certified_unary_chain n)) :
  (forall x, In x (planar_object_names A) -> planar_object_lookup A x = star ->
    assignment_edge f x = assignment_edge g x) ->
  equivalent_planar_assignment f g.
Proof.
  intros on_edges. split; [exact on_edges|].
  intros c present.
  pose (T := certified_unary_chain n).
  destruct (pasting_lookup_classification _ _ (planar_object_pasting A) c present)
    as [object | [ins [out [base directed]]]].
  - destruct (assignment_preserves_edges f _ present object) as [_ [_ f_value]].
    destruct (assignment_preserves_edges g _ present object) as [_ [_ g_value]].
    now rewrite f_value, g_value, (on_edges _ present object).
  - pose proof (generator_chain_image _ _ _ _ _ _ (assignment_generators f) c ins out present base directed) as f_chain.
    pose proof (generator_chain_image _ _ _ _ _ _ (assignment_generators g) c ins out present base directed) as g_chain.
    destruct (planar_object_lookup A c) as [|args dst|k h B t u] eqn:type; [discriminate| |].
    + cbn [view base_of] in base. assert (map_type : planar_object_lookup A c = maps (map var ins) (var out)) by congruence.
      assert (same_ins : map (assignment_edge f) ins = map (assignment_edge g) ins).
      { apply map_ext_in. intros x occurs.
        assert (source_base : base_of (view (planar_object_lookup A c)) = Some (map var ins, var out)) by now rewrite type.
        destruct (planar_declaration_input_objects _ _ c ins out (planar_object_pasting A) present source_base x occurs) as [known object].
        - now apply on_edges. }
      assert (same_out : assignment_edge f out = assignment_edge g out).
      { destruct (planar_declaration_output_object _ _ c ins out (planar_object_pasting A) present) as [known object].
        - now rewrite type.
        - now apply on_edges. }
      pose proof (generator_map_image _ _ _ _ _ _
        (planar_assignment_maps _ _ _ _ _ _ (assignment_certificate f)) c ins out present map_type) as left.
      pose proof (generator_map_image _ _ _ _ _ _
        (planar_assignment_maps _ _ _ _ _ _ (assignment_certificate g)) c ins out present map_type) as right.
      rewrite <- same_ins, <- same_out in right.
      pose proof (planar_map_chain_complete _ _ (planar_object_formed T) (planar_object_names T)
        (Permutation_refl _) (planar_object_names_distinct T) (map (assignment_edge f) ins) (assignment_edge f out)) as complete.
      destruct (complete _ left) as [u <-]. destruct (complete _ right) as [v <-].
      apply (proj1 (planar_map_chain_equal _ _ (planar_object_names T) (Permutation_refl _)
        (planar_object_names_distinct T) _ _ u v)).
      destruct (connected_unary_interval_endpoints _ _ _ (planar_map_connected u)) as
        [j [l [_ [_ [_ [inputs output]]]]]].
      rewrite (planar_map_inputs u) in inputs. rewrite (planar_map_output u) in output.
      revert u v. rewrite inputs, output. apply planar_unary_map_between_unique.
    + destruct (assignment_value f c) as [|G Gs]; [|exfalso].
      2: { destruct (Forall_inv f_chain) as [formed [positive _]].
           pose proof (proj1 (unary_target_degrees n) _ _ _ formed) as zero.
           change (degree planar_unary_lookup G = S (levels B)) in positive. lia. }
      destruct (assignment_value g c) as [|G Gs]; [reflexivity|exfalso].
      destruct (Forall_inv g_chain) as [formed [positive _]].
      pose proof (proj1 (unary_target_degrees n) _ _ _ formed) as zero.
           change (degree planar_unary_lookup G = S (levels B)) in positive. lia.
Qed.

Lemma assigned_unary_edge A n (f : CertifiedPlanarAssignment A (certified_unary_chain n)) x :
  In x (planar_object_names A) -> planar_object_lookup A x = star ->
  exists k : SimplexVertex n, assignment_edge f x = 2 * proj1_sig k.
Proof.
  intros present object.
  destruct (assignment_preserves_edges f x present object) as [known [edge _]].
  now apply certified_unary_chain_edge_index.
Qed.
