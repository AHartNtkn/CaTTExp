(* The small category of certified named planar presentations. This
   gives a concrete presheaf site for the kernel's planar free maps. *)
From Stdlib Require Import Logic.FunctionalExtensionality.
From CaTTExp.Soundness Require Import SetQuotients SimplicialPresheaves
  CertifiedPlanarAssignments CertifiedPlanarAssignmentLaws.

Definition CertifiedPlanarMap A B := SetQuotient (@equivalent_planar_assignment A B).

Definition certified_planar_map_class {A B} (f : CertifiedPlanarAssignment A B) :
  CertifiedPlanarMap A B := quotient_class f.

Lemma certified_planar_map_class_eq {A B} (f g : CertifiedPlanarAssignment A B) :
  certified_planar_map_class f = certified_planar_map_class g <-> equivalent_planar_assignment f g.
Proof.
  split; [apply quotient_class_reflect | apply quotient_class_eq];
    apply equivalent_planar_assignment_equivalence.
Qed.

Definition certified_planar_map_id A : CertifiedPlanarMap A A :=
  certified_planar_map_class (certified_planar_assignment_id A).

Section Composition.
  Context {A B C : CertifiedPlanarObject}.

  Local Definition compose_right (g : CertifiedPlanarAssignment B C) :
    CertifiedPlanarMap A B -> CertifiedPlanarMap A C :=
    quotient_eliminate (fun f => certified_planar_map_class (certified_planar_assignment_comp g f)).

  Local Lemma compose_right_class (g : CertifiedPlanarAssignment B C) (f : CertifiedPlanarAssignment A B) :
    compose_right g (certified_planar_map_class f) =
    certified_planar_map_class (certified_planar_assignment_comp g f).
  Proof.
    unfold compose_right.
    refine (quotient_eliminate_class (equivalent_planar_assignment_equivalence A B)
      (fun f => certified_planar_map_class (certified_planar_assignment_comp g f)) _ f).
    intros x y same. apply certified_planar_map_class_eq, certified_planar_assignment_comp_respects.
    - destruct (equivalent_planar_assignment_equivalence B C) as [refl _ _]. apply refl.
    - exact same.
  Qed.

  Definition certified_planar_map_comp :
    CertifiedPlanarMap B C -> CertifiedPlanarMap A B -> CertifiedPlanarMap A C :=
    quotient_eliminate compose_right.

  Local Lemma compose_right_compatible g g' :
    equivalent_planar_assignment g g' -> compose_right g = compose_right g'.
  Proof.
    intros same. apply functional_extensionality.
    apply (quotient_induction (fun f => compose_right g f = compose_right g' f)).
    intros f. change (compose_right g (certified_planar_map_class f) =
      compose_right g' (certified_planar_map_class f)).
    rewrite !compose_right_class.
    apply certified_planar_map_class_eq, certified_planar_assignment_comp_respects; [exact same|].
    destruct (equivalent_planar_assignment_equivalence A B) as [refl _ _]. apply refl.
  Qed.

  Theorem certified_planar_map_comp_class (g : CertifiedPlanarAssignment B C) (f : CertifiedPlanarAssignment A B) :
    certified_planar_map_comp (certified_planar_map_class g) (certified_planar_map_class f) =
    certified_planar_map_class (certified_planar_assignment_comp g f).
  Proof.
    transitivity (compose_right g (certified_planar_map_class f)).
    - exact (f_equal (fun h => h (certified_planar_map_class f))
        (quotient_eliminate_class (equivalent_planar_assignment_equivalence B C)
          compose_right compose_right_compatible g)).
    - apply compose_right_class.
  Qed.
End Composition.

Definition certified_planar_site : PresheafSite.
Proof.
  refine {| site_object := CertifiedPlanarObject;
    site_map := CertifiedPlanarMap; site_identity := certified_planar_map_id;
    site_compose := @certified_planar_map_comp |}.
  - intros A B. apply (quotient_induction (fun f =>
      certified_planar_map_comp f (certified_planar_map_id A) = f)).
    intros f. change (certified_planar_map_comp (certified_planar_map_class f) (certified_planar_map_id A) =
      certified_planar_map_class f).
    unfold certified_planar_map_id. rewrite certified_planar_map_comp_class.
    apply certified_planar_map_class_eq, certified_planar_assignment_id_right.
  - intros A B. apply (quotient_induction (fun f =>
      certified_planar_map_comp (certified_planar_map_id B) f = f)).
    intros f. change (certified_planar_map_comp (certified_planar_map_id B) (certified_planar_map_class f) =
      certified_planar_map_class f).
    unfold certified_planar_map_id. rewrite certified_planar_map_comp_class.
    apply certified_planar_map_class_eq, certified_planar_assignment_id_left.
  - intros A B C D.
    apply (quotient_induction (fun h => forall g f, certified_planar_map_comp h (certified_planar_map_comp g f) =
      certified_planar_map_comp (certified_planar_map_comp h g) f)).
    intros h.
    apply (quotient_induction (fun g => forall f,
      certified_planar_map_comp (certified_planar_map_class h) (certified_planar_map_comp g f) =
      certified_planar_map_comp (certified_planar_map_comp (certified_planar_map_class h) g) f)).
    intros g.
    apply (quotient_induction (fun f =>
      certified_planar_map_comp (certified_planar_map_class h)
        (certified_planar_map_comp (certified_planar_map_class g) f) =
      certified_planar_map_comp (certified_planar_map_comp (certified_planar_map_class h)
        (certified_planar_map_class g)) f)).
    intros f.
    change (certified_planar_map_comp (certified_planar_map_class h)
      (certified_planar_map_comp (certified_planar_map_class g) (certified_planar_map_class f)) =
      certified_planar_map_comp (certified_planar_map_comp (certified_planar_map_class h)
        (certified_planar_map_class g)) (certified_planar_map_class f)).
    rewrite !certified_planar_map_comp_class.
    apply certified_planar_map_class_eq, certified_planar_assignment_assoc.
Defined.
