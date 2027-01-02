(* The unary composition head as a mapping package for arbitrary
   diagrams of simplicial presheaves on the certified planar site. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeRelativeMatching ShapeMappingHorn
  ShapeMappingTower ShapeSectionChoices ShapeCellIdentification
  SimplicialSets SimplicialHorns SimplicialProbes SimplicialPresheaves SimplicialPresheafEndpointPushouts
  SimplicialPresheafTensorPushouts SimplicialPresheafBoundaryLifting
  UnaryChainSite CertifiedPlanarSite CertifiedUnarySpine.

Local Abbreviation Site := certified_planar_site.
Local Abbreviation C := (simplicial_presheaf_category Site).
Local Abbreviation Ob := (SimplicialPresheaf Site).
Local Abbreviation Hom := (SimplicialPresheafMap Site).
Local Abbreviation cof := (fun A R => @presheaf_cofibration Site A R).
Local Infix "●" := (@mapping_comp C _ _ _) (at level 40, left associativity).

Section Composition.
  Context (Z : @ShapeModelDiagram C).
  Local Abbreviation A := certified_binary_spine.
  Local Abbreviation R := (certified_unary_disk 2).
  Local Abbreviation i := certified_binary_spine_inclusion.
  Local Abbreviation D := (maps_into_diagram Z A).
  Local Abbreviation restriction := (precompose_diagram_maps Z i).

  Local Abbreviation map_sets := (SimplicialPresheafBoundaryLifting.map_sets Z).

  Local Definition datum : ShapePresheafMap D D.
  Proof. exact (Build_ShapePresheafMap D D (fun _ x => x) (fun _ _ _ _ => eq_refl)). Defined.

  Definition certified_unary_package : MappingPackage Z cof :=
    @Build_MappingPackage C Z cof A R i certified_binary_spine_cofibration D (map_sets A) datum.

  Local Abbreviation projection := (mapping_package_projection Z cof map_sets certified_unary_package).

  Section Reading.
    Context (s : StrictShapeSection projection).

    Local Definition chosen :=
      compose_shape_presheaf_maps (pullback_value_map datum restriction (map_sets A)) (section_map projection s).

    Definition certified_unary_composite : ShapePresheafMap D (maps_into_diagram Z (certified_unary_disk 1)) :=
      compose_shape_presheaf_maps (precompose_diagram_maps Z (certified_unary_disk_map unary_chain_long_edge)) chosen.

    Local Lemma chosen_restricts J (d : shape_value D J) :
      map_shape_value chosen J d ● i = d.
    Proof.
      pose (v := map_shape_value (section_map projection s) J d).
      pose proof (pullback_over v) as over.
      change (map_shape_value chosen J d ● i = map_shape_value projection J v) in over.
      unfold v in over. now rewrite (section_right_inverse projection s) in over.
    Qed.

    Theorem certified_unary_composite_endpoints J (d : shape_value D J) :
      map_shape_value certified_unary_composite J d ● certified_unary_disk_map unary_chain_first_vertex =
        (d ● certified_binary_spine_first) ● certified_unary_disk_map unary_chain_first_vertex /\
      map_shape_value certified_unary_composite J d ● certified_unary_disk_map unary_chain_last_vertex =
        (d ● certified_binary_spine_last) ● certified_unary_disk_map unary_chain_last_vertex.
    Proof.
      pose (z := map_shape_value chosen J d).
      pose (long := certified_unary_disk_map unary_chain_long_edge).
      pose (first := certified_unary_disk_map unary_chain_first_vertex).
      pose (last := certified_unary_disk_map unary_chain_last_vertex).
      assert (source : long ● first = certified_unary_disk_map unary_chain_first_edge ● first).
      { change (presheaf_map_comp long first = presheaf_map_comp (certified_unary_disk_map unary_chain_first_edge) first).
        unfold long, first. now rewrite <- !certified_unary_disk_map_comp, unary_chain_long_first. }
      assert (target : long ● last = certified_unary_disk_map unary_chain_last_edge ● last).
      { change (presheaf_map_comp long last = presheaf_map_comp (certified_unary_disk_map unary_chain_last_edge) last).
        unfold long, last. now rewrite <- !certified_unary_disk_map_comp, unary_chain_long_last. }
      change ((z ● long) ● first = (d ● certified_binary_spine_first) ● first /\
        (z ● long) ● last = (d ● certified_binary_spine_last) ● last).
      assert (extends : z ● i = d) by apply chosen_restricts.
      split.
      - rewrite <- !mapping_comp_assoc, source, <- certified_binary_spine_inclusion_first.
        now rewrite !mapping_comp_assoc, extends.
      - rewrite <- !mapping_comp_assoc, target, <- certified_binary_spine_inclusion_last.
        now rewrite !mapping_comp_assoc, extends.
    Qed.
  End Reading.

  Context (M : forall J, ShapeModelMatchingObject Z J)
    (pointwise_sm7 : forall J K L (j : SimplicialMap K L), simplicial_cofibration j ->
      @MappingRightLiftingProperty C _ _ _ _
        (presheaf_tensor_pushout_product i j) (presheaf_to_terminal Site (model_at Z J)))
    (matching_sm7 : forall X Y (a : Hom X Y), presheaf_cofibration a ->
      forall J, @MappingRightLiftingProperty C _ _ _ _
        (presheaf_tensor_pushout_product a standard_interval_start) (model_matching_map Z J (M J))).

  Theorem extend_certified_unary_composition (prescription : ShapeSectionPrescription projection) :
    { s : StrictShapeSection projection | ExtendsShapePrescription prescription s }.
  Proof.
    exact (extend_presheaf_mapping_package_section_from_sm7 Z certified_unary_package
      pointwise_sm7 M matching_sm7 prescription).
  Defined.
End Composition.
