(* Concrete iteration of the boundary step for a target package.
   Model-specific lifting is used solely against tensor pushout
   products and remains an explicit input. *)
From Stdlib Require Import Logic.ProofIrrelevance.
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeRelativeMatching
  ShapeMappingHorn ShapeMappingTower ShapeMappingBoundary ShapeMappingFiberKan
  SimplicialSets SimplicialProbes SimplicialMappingFibers SimplicialTrivialMappingFibers
  SimplicialPresheaves SimplicialPresheafBoundary SimplicialPresheafIntervalReadout
  SimplicialPresheafEndpointPushouts.

Section Terminal.
  Context (S : PresheafSite).

  Definition presheaf_terminal_object : SimplicialPresheaf S.
  Proof.
    refine (Build_SimplicialPresheaf S (fun _ => standard_simplex 0)
      (fun _ _ _ => simplicial_id (standard_simplex 0)) _ _).
    - reflexivity.
    - intros. apply simplicial_map_ext. reflexivity.
  Defined.

  Definition presheaf_to_terminal (A : SimplicialPresheaf S) :
    SimplicialPresheafMap S A presheaf_terminal_object.
  Proof.
    refine (Build_SimplicialPresheafMap S A presheaf_terminal_object
      (fun T => simplicial_terminal (presheaf_value A T)) _).
    intros. transitivity (simplicial_terminal (presheaf_value A Y)).
    - apply simplicial_terminal_unique.
    - symmetry. apply simplicial_terminal_unique.
  Defined.

  Lemma presheaf_terminal_unique A (f : SimplicialPresheafMap S A presheaf_terminal_object) :
    f = presheaf_to_terminal A.
  Proof. apply presheaf_map_ext. intros. apply simplicial_terminal_unique. Qed.
End Terminal.

Section CubicalExtension.
  Context {S : PresheafSite}.
  Local Abbreviation C := (simplicial_presheaf_category S).
  Context (Z : @ShapeModelDiagram C).
  Local Abbreviation Ob := (SimplicialPresheaf S).
  Local Abbreviation cof := (fun A R => @presheaf_cofibration S A R).
  Local Abbreviation I := (@presheaf_interval S).
  Local Abbreviation I_map := (fun A R => @presheaf_interval_map S A R).
  Local Abbreviation start := (fun A R i => @presheaf_interval_end_natural S A R i false).
  Local Abbreviation finish := (fun A R i => @presheaf_interval_end_natural S A R i true).
  Local Abbreviation endpoints := (fun A R => @presheaf_endpoint_pushout S A R).
  Local Abbreviation endpoint_cof := (fun A R => @presheaf_endpoint_product_cofibration S A R).

  Local Lemma map_sets (A : Ob) : ShapeValuesAreSets (maps_into_diagram Z A).
  Proof. intros J x y p q. apply proof_irrelevance. Qed.

  Context (h : MappingPackage Z cof).
  Local Abbreviation A := (package_prescribed Z cof h).
  Local Abbreviation R := (package_whole Z cof h).
  Local Abbreviation i := (package_inclusion Z cof h).
  Local Abbreviation complexes := (fun J => simplicial_presheaf_boundary_complexes (model_at Z J)).
  Local Abbreviation tensors := (fun J => simplicial_presheaf_probe_tensor (model_at Z J)).
  Local Abbreviation datum := (package_datum Z cof h).
  Local Abbreviation fiber := (fun J x => @simplicial_mapping_fiber C simplicial_probes I I_map (model_at Z J)
    (complexes J) A R i (map_shape_value datum J x)).

  Local Lemma tensor_commutes K L (j : SimplicialMap K L) :
    presheaf_map_comp (presheaf_tensor_map i (simplicial_id L))
      (presheaf_tensor_map (presheaf_map_id S A) j) =
    presheaf_map_comp (presheaf_tensor_map (presheaf_map_id S R) j)
      (presheaf_tensor_map i (simplicial_id K)).
  Proof. apply presheaf_map_ext. intros T. apply simplicial_map_ext. intros n [x k]. reflexivity. Qed.

  Context (P : forall J K L (j : SimplicialMap K L),
      @MappingProbePushout C simplicial_category simplicial_probes I I_map
        (model_at Z J) (complexes J) (tensors J) A R K L i j)
    (sm7 : forall J K L (j : SimplicialMap K L), simplicial_cofibration j ->
      MappingRightLiftingProperty (@mapping_probe_pushout_product C simplicial_category simplicial_probes I I_map
        (model_at Z J) (complexes J) (tensors J) A R K L i j (P J K L j) (tensor_commutes K L j))
        (presheaf_to_terminal S (model_at Z J))).

  Theorem presheaf_mapping_boundary_extensions_from_sm7 :
    MappingPackageBoundaryExtensions Z I I_map start finish endpoints cof endpoint_cof map_sets h.
  Proof.
    apply (mapping_package_boundary_extensions_from_trivial_fibers simplicial_probes Z I I_map
      start finish endpoints cof endpoint_cof map_sets complexes h fiber).
    intros J x.
    exact (@simplicial_trivial_inclusion_fiber_acyclic C I I_map (model_at Z J) (complexes J) (tensors J) A R i
      (P J) tensor_commutes (presheaf_terminal_object S) (presheaf_to_terminal S) (presheaf_terminal_unique S)
      (sm7 J) (map_shape_value datum J x)).
  Qed.
End CubicalExtension.
