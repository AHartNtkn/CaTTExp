(* Concrete instance of the mapping boundary interface. The model's
   lifting properties are independent of these mapping-complex laws. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingEndpoints ShapeMappingBoundary
  ShapeMappingFiberKan SimplicialSets SimplicialProbes SimplicialPresheaves
  SimplicialPresheafComplexes SimplicialPresheafCotensors SimplicialPresheafIntervalReadout SimplicialPresheafIntervalLaws.

Local Arguments endpoint_object {_ _ _ _ _} _.
Local Arguments endpoint_prescribed {_ _ _ _ _} _.
Local Arguments endpoint_start {_ _ _ _ _} _.
Local Arguments endpoint_end {_ _ _ _ _} _.

Section Instance.
  Context {S : PresheafSite} (X : SimplicialPresheaf S).
  Local Abbreviation C := (simplicial_presheaf_category S).
  Local Abbreviation Ob := (SimplicialPresheaf S).
  Local Abbreviation Hom := (SimplicialPresheafMap S).
  Local Abbreviation Map := (fun P => presheaf_complex P X).
  Local Abbreviation vertex := (presheaf_vertex X).
  Local Infix "∘" := presheaf_map_comp (at level 40, left associativity).
  Local Infix "●" := simplicial_comp (at level 40, left associativity).

  Lemma presheaf_complex_endpoint_ext {A R : Ob} (i : Hom A R)
    (P : @EndpointPushout C A R (presheaf_interval A) i)
    K (f g : SimplicialMap K (Map (endpoint_object P))) :
    presheaf_complex_precompose (endpoint_prescribed P) ● f = presheaf_complex_precompose (endpoint_prescribed P) ● g ->
    presheaf_complex_precompose (endpoint_start P) ● f = presheaf_complex_precompose (endpoint_start P) ● g ->
    presheaf_complex_precompose (endpoint_end P) ● f = presheaf_complex_precompose (endpoint_end P) ● g ->
    f = g.
  Proof.
    intros prescribed start finish.
    rewrite <- (presheaf_tensor_transpose_to_from f), <- (presheaf_tensor_transpose_to_from g).
    f_equal. apply presheaf_cotensor_read_injective.
    assert (agree : forall B (piece : Hom B (endpoint_object P)),
      presheaf_complex_precompose piece ● f = presheaf_complex_precompose piece ● g ->
      presheaf_cotensor_read (presheaf_tensor_untranspose f) ∘ piece =
      presheaf_cotensor_read (presheaf_tensor_untranspose g) ∘ piece).
    { intros B piece same.
      now rewrite <- !presheaf_cotensor_read_precompose, <- !presheaf_untranspose_domain, same. }
    apply (@endpoint_ext C A R (presheaf_interval A) i P).
    all: apply agree; assumption.
  Qed.

  Definition simplicial_presheaf_boundary_complexes :
    @MappingBoundaryComplexes C simplicial_category simplicial_probes (@presheaf_interval S)
      (fun _ _ i => presheaf_interval_map i) X.
  Proof.
    refine (@Build_MappingBoundaryComplexes C simplicial_category simplicial_probes
      (@presheaf_interval S) (fun _ _ i => presheaf_interval_map i) X
      Map (fun A R i => @presheaf_complex_precompose S A R X i) _
      (fun P v => presheaf_vertex X v) (fun P v => presheaf_read_vertex X v)
      (presheaf_vertex_to_from X) (presheaf_vertex_from_to X) _
      (fun P K => @presheaf_interval_read S X P K) (fun P K => @presheaf_interval_write S X P K)
      (presheaf_interval_read_write_law X) (presheaf_interval_write_read_law X)
      (presheaf_interval_read_probe_law X) (presheaf_interval_read_domain_law X)
      (fun P K => presheaf_interval_read_end_law X P K false)
      (fun P K => presheaf_interval_read_end_law X P K true)
      (presheaf_interval_read_constant_law X)
      (fun A R i => @presheaf_complex_endpoint_ext A R i)).
    - intros. apply simplicial_map_ext. intros. apply presheaf_map_ext. intros.
      apply simplicial_map_ext. reflexivity.
    - intros. apply simplicial_map_ext. intros. apply presheaf_map_ext. intros.
      apply simplicial_map_ext. reflexivity.
  Defined.

  Definition simplicial_presheaf_probe_tensor :
    @MappingProbeTensor C simplicial_category simplicial_probes (@presheaf_interval S)
      (fun _ _ i => presheaf_interval_map i) X simplicial_presheaf_boundary_complexes.
  Proof.
    refine (@Build_MappingProbeTensor C simplicial_category simplicial_probes (@presheaf_interval S)
      (fun _ _ i => presheaf_interval_map i) X simplicial_presheaf_boundary_complexes
      (presheaf_tensor S)
      (fun P R K i => presheaf_tensor_map i (simplicial_id K))
      (fun P K L j => presheaf_tensor_map (presheaf_map_id S P) j)
      (fun P K => @presheaf_tensor_transpose S P X K)
      (fun P K => @presheaf_tensor_untranspose S P X K)
      _ _ _ _).
    - intros. apply presheaf_tensor_transpose_to_from.
    - intros. apply presheaf_tensor_transpose_from_to.
    - intros. apply presheaf_tensor_transpose_domain.
    - intros. apply presheaf_tensor_transpose_probe.
  Defined.
End Instance.
