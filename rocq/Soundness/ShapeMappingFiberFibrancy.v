(* Kan fibrancy of strict fibers of a simplicial mapping-complex map. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingBoundary
  ShapeMappingFiberKan ShapeMappingProbeModel.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.

Section ContractibleFibers.
  Context {C S : MappingCategory} (probes : @MappingBoundaryProbes S)
    (probe_model : MappingProbeModel probes).
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).
  Local Abbreviation Test := (mapping_object S).
  Local Abbreviation TestMap := (mapping_hom S).
  Local Abbreviation horn := (probe_horn_inclusion probes probe_model).

  Context (interval : forall A : Ob, MappingInterval A)
    (interval_map : forall A R, Hom A R ->
      Hom (interval_object (interval A)) (interval_object (interval R)))
    {X : Ob} (complexes : MappingBoundaryComplexes probes interval interval_map X)
    (tensor : MappingProbeTensor probes interval interval_map X complexes)
    {A R : Ob} (i : Hom A R).

  Context (pushout : forall k,
    MappingProbePushout probes interval interval_map X complexes tensor i (horn k))
    (commute : forall k,
      tensor_domain_map _ _ _ _ _ tensor i ∘ tensor_probe_map _ _ _ _ _ tensor (horn k) =
      tensor_probe_map _ _ _ _ _ tensor (horn k) ∘ tensor_domain_map _ _ _ _ _ tensor i)
    (point : Ob) (terminal : forall Z, Hom Z point)
    (terminal_unique : forall Z (f : Hom Z point), f = terminal Z)
    (sm7_lift : forall k, MappingRightLiftingProperty
      (mapping_probe_pushout_product probes interval interval_map X complexes tensor
        i (horn k) (pushout k) (commute k)) (terminal X)).

  Local Lemma precompose_horn_lift k :
    MappingRightLiftingProperty (horn k)
      (complex_precompose probes interval interval_map X complexes i).
  Proof.
    exact (mapping_precompose_lifts_against_probe probes interval interval_map X complexes tensor i
      (horn k) (pushout k) (commute k) point terminal terminal_unique (sm7_lift k)).
  Qed.

  Theorem mapping_strict_fiber_kan (d : Hom A X)
    (F : MappingComplexFiber probes interval interval_map complexes i d) :
    let F_obj := fiber_complex probes interval interval_map complexes i d F in
    let inclusion := fiber_inclusion probes interval interval_map complexes i d F in
    (forall K (u v : TestMap K F_obj), inclusion ∘ u = inclusion ∘ v -> u = v) ->
    MappingProbeKan probes probe_model F_obj.
  Proof.
    intros F_obj inclusion monic k. exact (mapping_fiber_lifts_against_probe probes interval interval_map complexes
      i d F (horn k) monic (precompose_horn_lift k)).
  Qed.
  Local Arguments interval_start {_ _} _.
  Local Arguments interval_end {_ _} _.

  Theorem selected_mapping_strict_fiber_kan (d : Hom A X)
    (member : Hom R X -> Prop)
    (F : SelectedMappingComplexFiber probes interval interval_map complexes i d member) :
    let F_obj := selected_fiber_complex probes interval interval_map complexes i d member F in
    let inclusion := selected_fiber_inclusion probes interval interval_map complexes i d member F in
    let I := probe_interval probes (probe_point probes) in
    let restrict := complex_precompose probes interval interval_map X complexes i in
    let vertex := vertex_map probes interval interval_map X complexes (A := R) in
    let datum := complex_vertex probes interval interval_map X complexes d in
    (forall k, MappingProbeVerticesReachable probes (horn k)) ->
    (forall e : TestMap (interval_object I) (boundary_complex probes interval interval_map X complexes R),
      restrict ∘ e = datum ∘ probe_terminal probes (interval_object I) ->
      (member (vertex (e ∘ interval_start I)) <-> member (vertex (e ∘ interval_end I)))) ->
    (forall K (u v : TestMap K F_obj), inclusion ∘ u = inclusion ∘ v -> u = v) ->
    MappingProbeKan probes probe_model F_obj.
  Proof.
    intros F_obj inclusion I restrict vertex datum reach stable monic k. exact (selected_mapping_fiber_lifts_against_probe probes interval interval_map
      complexes i d member F (horn k) (reach k) stable monic (precompose_horn_lift k)).
  Qed.
End ContractibleFibers.
