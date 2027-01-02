(* The certified assignment laws before taking the quotient by
   permutation of chains. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import PlanarAssignments PlanarAssignmentRows PlanarImageFunctor
  ImageAssociativity CompositeEvaluation GeneratorChecks KernelPieces PlanarSemanticDiagram.
From CaTTExp.Soundness Require Import CertifiedPlanarAssignments PlanarAssignmentCongruence.
Import ListNotations.

Local Infix "●" := certified_planar_assignment_comp (at level 40, left associativity).

Theorem certified_planar_assignment_comp_respects {A B C}
  (g g' : CertifiedPlanarAssignment B C) (f f' : CertifiedPlanarAssignment A B) :
  equivalent_planar_assignment g g' -> equivalent_planar_assignment f f' ->
  equivalent_planar_assignment (g ● f) (g' ● f').
Proof.
  intros [g_edge g_values] [f_edge f_values]. split.
  - intros x declared object.
    change (assignment_edge g (assignment_edge f x) = assignment_edge g' (assignment_edge f' x)).
    destruct (assignment_preserves_edges f x declared object) as [known [typed _]].
    now rewrite (g_edge _ known typed), (f_edge x declared object).
  - intros x declared.
    change (Permutation (flat_map (image (assignment_value g)) (assignment_value f x))
      (flat_map (image (assignment_value g')) (assignment_value f' x))).
    transitivity (flat_map (image (assignment_value g')) (assignment_value f x)).
    + destruct (assignment_images_are_chains f x declared) as [ins [out chain]].
      exact (planar_chain_image_congruence _ _ _ _ g_values _ _ _ chain).
    + apply Permutation_flat_map, f_values, declared.
Qed.

Theorem certified_planar_assignment_assoc {A B C D}
  (h : CertifiedPlanarAssignment C D) (g : CertifiedPlanarAssignment B C)
  (f : CertifiedPlanarAssignment A B) :
  equivalent_planar_assignment (h ● (g ● f)) ((h ● g) ● f).
Proof.
  split; [reflexivity|]. intros x declared.
  destruct (assignment_images_are_chains f x declared) as [ins [out chain]].
  exact (image_compose_piece_chain _ _ _ _ _ _ _ _ _ _
    ins out _ (planar_object_pasting B) (assignment_generators g) (assignment_generators h) chain).
Qed.

Local Lemma certified_identity_on_declarations A :
  identity_on_declarations (planar_object_lookup A) (planar_object_names A)
    (assignment_value (certified_planar_assignment_id A)).
Proof.
  destruct (planar_identity_on_declarations (planar_object_lookup A) (planar_object_names A))
    as [objects generators]. split.
  - intros x known object. cbn [certified_planar_assignment_id assignment_value].
    unfold planar_renaming_values. now rewrite objects.
  - intros c ins out known base directed. cbn [certified_planar_assignment_id assignment_value].
    unfold planar_renaming_values. rewrite (generators c ins out known base directed).
    cbn [map rename_generator]. f_equal. f_equal.
    clear base. induction ins as [|x xs IH]; [reflexivity|].
    cbn [map rename_generator]. now rewrite IH.
Qed.

Theorem certified_planar_assignment_id_left {A B} (f : CertifiedPlanarAssignment A B) :
  equivalent_planar_assignment (certified_planar_assignment_id B ● f) f.
Proof.
  split; [reflexivity|]. intros x declared.
  destruct (assignment_images_are_chains f x declared) as [ins [out chain]].
  change (Permutation (flat_map (image (assignment_value (certified_planar_assignment_id B)))
    (assignment_value f x)) (assignment_value f x)).
  induction chain as [|G rest formed chain IH]; [reflexivity|].
  cbn [flat_map].
  rewrite (proj1 (identity_image_piece _ _ _ (certified_identity_on_declarations B)) _ _ _ formed).
  now constructor.
Qed.

Theorem certified_planar_assignment_id_right {A B} (f : CertifiedPlanarAssignment A B) :
  equivalent_planar_assignment (f ● certified_planar_assignment_id A) f.
Proof.
  split; [reflexivity|]. intros x declared.
  change (Permutation (flat_map (image (assignment_value f))
    (assignment_value (certified_planar_assignment_id A) x)) (assignment_value f x)).
  destruct (certified_identity_on_declarations A) as [objects generators].
  destruct (pasting_lookup_classification _ _ (planar_object_pasting A) x declared)
    as [object | [ins [out [base directed]]]].
  - rewrite (objects x declared object). cbn [flat_map image]. now rewrite app_nil_r.
  - rewrite (generators x ins out declared base directed). cbn [flat_map]. rewrite app_nil_r.
    rewrite (image_on_fixed_inputs (planar_object_lookup B) (planar_object_names B)
      (assignment_value f) (assignment_edge f) ins x (assignment_edge f out)).
    + reflexivity.
    + intros u occurs.
      destruct (planar_declaration_input_objects _ _ _ _ _ (planar_object_pasting A) declared base u occurs)
        as [known typed].
      exact (proj2 (proj2 (assignment_preserves_edges f u known typed))).
    + eapply Forall_impl; [|exact (generator_chain_image _ _ _ _ _ _ (assignment_generators f) x ins out declared base directed)].
      intros G [formed _]. exact formed.
Qed.
