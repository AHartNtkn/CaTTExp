(* Strict naturality of the binary composition head in diagrams of
   representable unary chains. Uniqueness of the spine extension
   proves naturality directly, without a matching-fibration input. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeRelativeMatching ShapeMappingHorn
  SimplicialSets SimplicialPresheaves UnaryChainSite UnaryChainSpine UnaryRepresentableComposition.

Local Abbreviation Site := unary_chain_site.
Local Abbreviation Model := (simplicial_presheaf_category Site).
Local Infix "●" := (@mapping_comp Model _ _ _) (at level 40, left associativity).

Section Diagrams.
  Context (length : Shape -> nat)
    (read_shape : forall J K, ShapeMap J K -> SimplexMap (length K) (length J))
    (read_id : forall J, read_shape J J (shape_id J) = simplex_id (length J))
    (read_comp : forall J K L (f : ShapeMap K L) (g : ShapeMap J K),
      read_shape J L (shape_comp f g) = simplex_comp (read_shape J K g) (read_shape K L f)).

  Definition representable_chain_model_diagram : @ShapeModelDiagram Model.
  Proof.
    refine (@Build_ShapeModelDiagram Model (fun J => unary_chain (length J))
      (fun J K f => unary_chain_site_map (read_shape J K f)) _ _).
    - intros. rewrite read_id. apply presheaf_map_ext. intros. apply simplicial_map_ext.
      intros n x. apply simplex_comp_id_left.
    - intros. rewrite read_comp. apply unary_chain_site_map_comp.
  Defined.

  Local Abbreviation Z := representable_chain_model_diagram.
  Local Abbreviation D := (maps_into_diagram Z unary_binary_spine).
  Local Abbreviation R := (maps_into_diagram Z (unary_chain 2)).

  Definition representable_chain_spine_section :
    StrictShapeSection (precompose_diagram_maps Z unary_binary_spine_inclusion).
  Proof.
    unshelve refine (Build_StrictShapeSection D R (precompose_diagram_maps Z unary_binary_spine_inclusion)
      (Build_ShapePresheafMap D R (fun J d => representable_binary_spine_extension d) _) _).
    - intros J K f d.
      change (representable_binary_spine_extension
        (model_restrict Z J K f ● d) =
        model_restrict Z J K f ● representable_binary_spine_extension d).
      apply representable_binary_spine_extension_unique.
      rewrite representable_binary_spine_extension_restricts.
      symmetry. transitivity (model_restrict Z J K f ●
        (representable_binary_spine_extension d ● unary_binary_spine_inclusion)).
      + symmetry. apply mapping_comp_assoc.
      + exact (f_equal (fun u => model_restrict Z J K f ● u)
          (representable_binary_spine_extension_restricts d)).
    - intros J d. exact (representable_binary_spine_extension_restricts d).
  Defined.

  Definition representable_chain_composite : ShapePresheafMap D (maps_into_diagram Z (unary_chain 1)) :=
    compose_shape_presheaf_maps (precompose_diagram_maps Z (unary_chain_site_map unary_chain_long_edge))
      (section_map _ representable_chain_spine_section).
End Diagrams.
