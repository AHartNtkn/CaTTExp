(* Named planar presentations and their certified generator maps.
   We compare maps only on declared data and compare each cell chain
   up to permutation, as in the kernel's free structure. *)
From Stdlib Require Import Lists.List Sorting.Permutation Classes.RelationClasses.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import PlanarAssignments PlanarSemanticAction PlanarRenamingAssignment
  PlanarImageFunctor RenamingSyntax KernelPieces.
From CaTTExp.Soundness Require Import PlanarAssignmentCongruence.
Import ListNotations.

Record CertifiedPlanarObject := {
  planar_object_tree : tree;
  planar_object_lookup : look;
  planar_object_formed : planar planar_object_lookup planar_object_tree;
  planar_object_names_distinct : NoDup (tree_vars planar_object_tree);
}.

Definition planar_object_names (A : CertifiedPlanarObject) := tree_vars (planar_object_tree A).

Lemma planar_object_pasting (A : CertifiedPlanarObject) :
  pasting (planar_object_lookup A) (planar_object_names A).
Proof. exists (planar_object_tree A). split; [apply planar_object_formed|reflexivity]. Qed.

Record CertifiedPlanarAssignment (A B : CertifiedPlanarObject) := {
  assignment_edge : nat -> nat;
  assignment_value : nat -> list gcell;
  assignment_certificate : planar_assignment (planar_object_lookup A) (planar_object_lookup B)
    (planar_object_names A) (planar_object_names B) assignment_edge assignment_value;
}.

Arguments assignment_edge {_ _} _ _.
Arguments assignment_value {_ _} _ _.
Arguments assignment_certificate {_ _} _.

Definition equivalent_planar_assignment {A B} (f g : CertifiedPlanarAssignment A B) : Prop :=
  (forall x, In x (planar_object_names A) -> planar_object_lookup A x = star ->
    assignment_edge f x = assignment_edge g x) /\
  (forall x, In x (planar_object_names A) -> Permutation (assignment_value f x) (assignment_value g x)).

Lemma equivalent_planar_assignment_equivalence A B : Equivalence (@equivalent_planar_assignment A B).
Proof.
  split.
  - intros f. split; intros; reflexivity.
  - intros f g [edge chain]. split; intros; symmetry; auto.
  - intros f g h [edge1 chain1] [edge2 chain2]. split; intros x known.
    + intros object. now rewrite (edge1 x known object), (edge2 x known object).
    + transitivity (assignment_value g x); auto.
Qed.

Definition certified_planar_assignment_id A : CertifiedPlanarAssignment A A.
Proof.
  refine (Build_CertifiedPlanarAssignment A A (fun x => x)
    (planar_renaming_values (planar_object_lookup A) (fun x => x)) _).
  apply planar_renaming_assignment.
  - apply planar_object_pasting.
  - apply planar_object_names_distinct.
  - intros. now rewrite ren_ty_id.
  - now rewrite map_id.
Defined.

Definition certified_planar_assignment_comp {A B C}
  (g : CertifiedPlanarAssignment B C) (f : CertifiedPlanarAssignment A B) :
  CertifiedPlanarAssignment A C.
Proof.
  refine (Build_CertifiedPlanarAssignment A C (fun x => assignment_edge g (assignment_edge f x))
    (compose_image_assignment (assignment_value g) (assignment_value f)) _).
  eapply certified_assignment_compose; [apply planar_object_pasting | apply assignment_certificate | apply assignment_certificate].
Defined.

Lemma assignment_generators {A B} (f : CertifiedPlanarAssignment A B) :
  generator_image_assignment (planar_object_lookup A) (planar_object_names A)
    (planar_object_lookup B) (planar_object_names B) (assignment_edge f) (assignment_value f).
Proof.
  apply (map_preserving_generators _ _ _ _ _ _
    (planar_assignment_maps _ _ _ _ _ _ (assignment_certificate f))).
Qed.

Lemma assignment_preserves_edges {A B} (f : CertifiedPlanarAssignment A B) x :
  In x (planar_object_names A) -> planar_object_lookup A x = star ->
  In (assignment_edge f x) (planar_object_names B) /\
  planar_object_lookup B (assignment_edge f x) = star /\
  assignment_value f x = [GE (assignment_edge f x)].
Proof. exact (generator_object_image _ _ _ _ _ _ (assignment_generators f) x). Qed.

Lemma assignment_images_are_chains {A B} (f : CertifiedPlanarAssignment A B) x :
  In x (planar_object_names A) -> exists ins out,
    Forall (fun G => piece (planar_object_lookup B) (planar_object_names B) G ins out) (assignment_value f x).
Proof.
  intros declared.
  destruct (pasting_lookup_classification _ _ (planar_object_pasting A) x declared)
    as [object | [ins [out [base directed]]]].
  - destruct (assignment_preserves_edges f x declared object) as [present [type value]].
    rewrite value. exists [assignment_edge f x], (assignment_edge f x). repeat constructor; assumption.
  - exists (map (assignment_edge f) ins), (assignment_edge f out).
    pose proof (generator_chain_image _ _ _ _ _ _ (assignment_generators f) x ins out declared base directed).
    eapply Forall_impl; [|eassumption]. now intros G [formed _].
Qed.
