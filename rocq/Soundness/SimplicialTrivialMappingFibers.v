(* Pointwise lifting for a trivial test-shape inclusion, using the
   concrete simplicial probes. Unlike Kan lifting, this applies to
   every probe monomorphism by the acyclic-cofibration side of SM7. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingBoundary ShapeMappingFiberKan
  SimplicialSets SimplicialProbes SimplicialMappingFibers.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.

Section TrivialInclusion.
  Context {C : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).
  Context (interval : forall A : Ob, MappingInterval A)
    (interval_map : forall A R : Ob, Hom A R ->
      Hom (interval_object (interval A)) (interval_object (interval R)))
    {X : Ob} (complexes : MappingBoundaryComplexes simplicial_probes interval interval_map X)
    (tensor : MappingProbeTensor simplicial_probes interval interval_map X complexes)
    {A R : Ob} (i : Hom A R).
  Local Abbreviation pushout := (MappingProbePushout simplicial_probes interval interval_map X complexes tensor i).
  Local Abbreviation tensor_probe := (tensor_probe_map simplicial_probes interval interval_map X complexes tensor).
  Local Abbreviation tensor_domain := (tensor_domain_map simplicial_probes interval interval_map X complexes tensor).

  Context (P : forall K L (j : SimplicialMap K L), pushout j)
    (commute : forall (K L : SimplicialSet) (j : SimplicialMap K L),
      tensor_domain i ∘ tensor_probe j = tensor_probe j ∘ tensor_domain i)
    (point : Ob) (terminal : forall Y, Hom Y point)
    (terminal_unique : forall Y (f : Hom Y point), f = terminal Y)
    (sm7_lift : forall K L (j : SimplicialMap K L), simplicial_cofibration j ->
      MappingRightLiftingProperty (mapping_probe_pushout_product simplicial_probes interval
        interval_map X complexes tensor i j (P K L j) (commute K L j)) (terminal X)).

  Theorem simplicial_trivial_inclusion_fiber_acyclic (d : Hom A X) :
    MappingBoundaryAcyclic simplicial_probes (fiber_complex simplicial_probes interval interval_map
      complexes i d (simplicial_mapping_fiber simplicial_probes interval interval_map complexes i d)).
  Proof.
    intros K L j cof.
    apply (mapping_fiber_lifts_against_probe simplicial_probes interval interval_map complexes i d
      (simplicial_mapping_fiber simplicial_probes interval interval_map complexes i d) j).
    - apply simplicial_mapping_fiber_monic.
    - exact (mapping_precompose_lifts_against_probe simplicial_probes interval interval_map X
        complexes tensor i j (P K L j) (commute K L j) point terminal terminal_unique
        (sm7_lift K L j cof)).
  Qed.
End TrivialInclusion.
