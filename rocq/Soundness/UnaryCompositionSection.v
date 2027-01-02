(* Strict composition for the equality-free unary binary head on the
   ordinal chain site. Its model premise is lifting against the
   concrete spine inclusion at the relative matching map. *)
From Stdlib Require Import Logic.ProofIrrelevance Logic.Classical_Prop Logic.ClassicalEpsilon.
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeRelativeMatching ShapeMappingHorn
  ShapeCellIdentification ShapeDirectMatching ShapeSectionChoices
  SimplicialPresheaves UnaryChainSite UnaryChainSpine.

Local Abbreviation Site := unary_chain_site.
Local Abbreviation Model := (simplicial_presheaf_category Site).
Local Abbreviation Hom := (SimplicialPresheafMap Site).
Local Infix "●" := (@mapping_comp Model _ _ _) (at level 40, left associativity).
Local Arguments pushout_assemble {_ _ _ _ _ _} _ {_} _ _ _.

Definition unary_composition_datum {X : SimplicialPresheaf Site}
  (f g : Hom (unary_chain 1) X)
  (joint : f ● unary_chain_site_map unary_chain_last_vertex = g ● unary_chain_site_map unary_chain_first_vertex) :
  Hom unary_binary_spine X :=
  pushout_assemble unary_binary_spine_pushout f g joint.

Lemma unary_composition_datum_first {X} (f g : Hom (unary_chain 1) X) joint :
  unary_composition_datum f g joint ● unary_binary_spine_first = f.
Proof. apply pushout_assemble_include. Qed.

Lemma unary_composition_datum_last {X} (f g : Hom (unary_chain 1) X) joint :
  unary_composition_datum f g joint ● unary_binary_spine_last = g.
Proof. apply pushout_assemble_attach. Qed.

Section Composition.
  Context (Z : @ShapeModelDiagram Model).
  Local Abbreviation D := (maps_into_diagram Z unary_binary_spine).
  Local Abbreviation datum := (precompose_diagram_maps Z unary_binary_spine_inclusion).
  Local Abbreviation long := (unary_chain_site_map unary_chain_long_edge).

  Context (M : forall J, ShapeModelMatchingObject Z J)
    (spine_lift : forall J, @MappingRightLiftingProperty Model _ _ _ _ unary_binary_spine_inclusion (model_matching_map Z J (M J))).

  Local Definition data_id : ShapePresheafMap D D.
  Proof. exact (Build_ShapePresheafMap D D (fun _ x => x) (fun _ _ _ _ => eq_refl)). Defined.

  Local Lemma data_sets : ShapeValuesAreSets D.
  Proof. intros J x y p q. apply proof_irrelevance. Qed.

  Local Definition projection := pullback_datum_map data_id datum data_sets.

  Definition unary_composition_section : StrictShapeSection projection.
  Proof.
    apply (strict_shape_section projection).
    - exact (choose_degeneracy_root_by_classical_choice classic
        (fun P => constructive_indefinite_description P) D).
    - exact (@mapping_package_direct_matching_lift Model Z unary_binary_spine (unary_chain 2)
        unary_binary_spine_inclusion D data_id data_sets M spine_lift
        (fun J test => constructive_indefinite_description test)).
  Defined.

  Local Definition chosen_diagram :=
    compose_shape_presheaf_maps (pullback_value_map data_id datum data_sets)
      (section_map projection unary_composition_section).

  Definition unary_composite : ShapePresheafMap D (maps_into_diagram Z (unary_chain 1)) :=
    compose_shape_presheaf_maps (precompose_diagram_maps Z long) chosen_diagram.

  Local Lemma chosen_diagram_extends J (d : shape_value D J) :
    map_shape_value chosen_diagram J d ● unary_binary_spine_inclusion = d.
  Proof.
    pose (v := map_shape_value (section_map projection unary_composition_section) J d).
    pose proof (pullback_over v) as over.
    change (map_shape_value chosen_diagram J d ● unary_binary_spine_inclusion =
      map_shape_value projection J v) in over.
    unfold v in over. now rewrite (section_right_inverse projection unary_composition_section) in over.
  Qed.

  Theorem unary_composite_endpoints J (d : shape_value D J) :
    map_shape_value unary_composite J d ● unary_chain_site_map unary_chain_first_vertex =
      (d ● unary_binary_spine_first) ● unary_chain_site_map unary_chain_first_vertex /\
    map_shape_value unary_composite J d ● unary_chain_site_map unary_chain_last_vertex =
      (d ● unary_binary_spine_last) ● unary_chain_site_map unary_chain_last_vertex.
  Proof.
    pose (z := map_shape_value chosen_diagram J d).
    assert (source : long ● unary_chain_site_map unary_chain_first_vertex =
      unary_chain_site_map unary_chain_first_edge ● unary_chain_site_map unary_chain_first_vertex).
    { change (presheaf_map_comp long (unary_chain_site_map unary_chain_first_vertex) =
        presheaf_map_comp (unary_chain_site_map unary_chain_first_edge) (unary_chain_site_map unary_chain_first_vertex)).
      now rewrite <- !unary_chain_site_map_comp, unary_chain_long_first. }
    assert (target : long ● unary_chain_site_map unary_chain_last_vertex =
      unary_chain_site_map unary_chain_last_edge ● unary_chain_site_map unary_chain_last_vertex).
    { change (presheaf_map_comp long (unary_chain_site_map unary_chain_last_vertex) =
        presheaf_map_comp (unary_chain_site_map unary_chain_last_edge) (unary_chain_site_map unary_chain_last_vertex)).
      now rewrite <- !unary_chain_site_map_comp, unary_chain_long_last. }
    change ((z ● long) ● unary_chain_site_map unary_chain_first_vertex =
      (d ● unary_binary_spine_first) ● unary_chain_site_map unary_chain_first_vertex /\
      (z ● long) ● unary_chain_site_map unary_chain_last_vertex =
      (d ● unary_binary_spine_last) ● unary_chain_site_map unary_chain_last_vertex).
    assert (extends : z ● unary_binary_spine_inclusion = d) by apply chosen_diagram_extends.
    split.
    - rewrite <- !mapping_comp_assoc, source, <- unary_binary_spine_inclusion_first.
      now rewrite !mapping_comp_assoc, extends.
    - rewrite <- !mapping_comp_assoc, target, <- unary_binary_spine_inclusion_last.
      now rewrite !mapping_comp_assoc, extends.
  Qed.
End Composition.
