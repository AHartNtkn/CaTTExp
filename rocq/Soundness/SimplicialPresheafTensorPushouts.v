(* Concrete tensor pushouts used for SM7 and start-horn lifting. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeCellIdentification ShapeMappingFiberKan
  SimplicialSets SimplicialProbes SimplicialPresheaves SimplicialPresheafPushouts
  SimplicialPresheafIntervalReadout SimplicialPresheafBoundary.

Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
Local Arguments pushout_include {_ _ _ _ _ _} _.
Local Arguments pushout_attach {_ _ _ _ _ _} _.
Local Arguments pushout_overlap {_ _ _ _ _ _} _.
Local Arguments pushout_assemble {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_assemble_include {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_assemble_attach {_ _ _ _ _ _} _ {_} _ _ _.
Local Arguments pushout_ext {_ _ _ _ _ _} _ {_} _ _ _ _.

Section TensorPushout.
  Context {S : PresheafSite} {A R : SimplicialPresheaf S} (i : SimplicialPresheafMap S A R).
  Local Abbreviation C := (simplicial_presheaf_category S).
  Local Abbreviation I := (@presheaf_interval S).
  Local Abbreviation I_map := (fun A R => @presheaf_interval_map S A R).

  Definition presheaf_start_horn : @StartHornPushout C A R (I A) i.
  Proof.
    pose (P := presheaf_pushout (presheaf_interval_end_map A false) i).
    exact (@Build_StartHornPushout C A R (I A) i (mapping_pushout_object P)
      (pushout_include P) (pushout_attach P) (pushout_overlap P)
      (fun X r a same => pushout_assemble P r a same)
      (fun X r a same => pushout_assemble_include P r a same)
      (fun X r a same => pushout_assemble_attach P r a same)
      (fun X r a => pushout_ext P r a)).
  Defined.

  Context {K L : SimplicialSet} (j : SimplicialMap K L).
  Local Abbreviation in_probe := (presheaf_tensor_map (presheaf_map_id S A) j).
  Local Abbreviation in_target := (presheaf_tensor_map i (simplicial_id K)).

  Definition presheaf_tensor_pushout := presheaf_pushout in_target in_probe.

  Lemma presheaf_tensor_pushout_square :
    presheaf_map_comp (presheaf_tensor_map i (simplicial_id L)) in_probe =
    presheaf_map_comp (presheaf_tensor_map (presheaf_map_id S R) j) in_target.
  Proof. apply presheaf_map_ext. intros. apply simplicial_map_ext. intros n [x k]. reflexivity. Qed.

  Definition presheaf_probe_pushout (X : SimplicialPresheaf S) :
    @MappingProbePushout C simplicial_category simplicial_probes I I_map X
      (simplicial_presheaf_boundary_complexes X) (simplicial_presheaf_probe_tensor X) A R K L i j :=
    @Build_MappingProbePushout C simplicial_category simplicial_probes I I_map X
      (simplicial_presheaf_boundary_complexes X) (simplicial_presheaf_probe_tensor X) A R K L i j
      (mapping_pushout_object presheaf_tensor_pushout)
      (pushout_include presheaf_tensor_pushout) (pushout_attach presheaf_tensor_pushout)
      (pushout_overlap presheaf_tensor_pushout)
      (fun Y u v same => pushout_assemble presheaf_tensor_pushout u v same)
      (fun Y u v same => pushout_assemble_include presheaf_tensor_pushout u v same)
      (fun Y u v same => pushout_assemble_attach presheaf_tensor_pushout u v same).

  Definition presheaf_tensor_pushout_product :
    SimplicialPresheafMap S (mapping_pushout_object presheaf_tensor_pushout) (presheaf_tensor S R L) :=
    pushout_assemble presheaf_tensor_pushout (presheaf_tensor_map i (simplicial_id L))
      (presheaf_tensor_map (presheaf_map_id S R) j) presheaf_tensor_pushout_square.

  Lemma presheaf_probe_pushout_product (X : SimplicialPresheaf S) :
    @mapping_probe_pushout_product C simplicial_category simplicial_probes I I_map X
      (simplicial_presheaf_boundary_complexes X) (simplicial_presheaf_probe_tensor X) A R K L i j
      (presheaf_probe_pushout X) presheaf_tensor_pushout_square = presheaf_tensor_pushout_product.
  Proof. reflexivity. Qed.
End TensorPushout.
