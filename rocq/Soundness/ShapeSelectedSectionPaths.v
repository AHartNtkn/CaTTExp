(* Strict section paths on the selected components of a mapping package (theorem-r-proof.md, §3). *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeMatchingPaths
  ShapeRelativeMatching ShapeMappingHorn ShapeMappingEndpoints ShapeMappingTower
  ShapeSectionChoices ShapeMappingBoundary ShapeSelectedPaths ShapeSectionPathEndpoints ShapeSectionPaths.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.
Local Arguments interval_start {_ _} _.
Local Arguments interval_end {_ _} _.
Local Arguments interval_collapse {_ _} _.
Local Arguments endpoint_object {_ _ _ _ _} _.
Local Arguments endpoint_prescribed {_ _ _ _ _} _.
Local Arguments endpoint_start {_ _ _ _ _} _.
Local Arguments endpoint_end {_ _ _ _ _} _.
Local Arguments complex_precompose {_ _ _ _ _ _} _ {_ _} _.
Local Arguments complex_vertex {_ _ _ _ _ _} _ {_} _.
Local Arguments vertex_map {_ _ _ _ _ _} _ {_} _.
Local Arguments interval_read {_ _ _ _ _ _} _ {_ _} _.
Local Arguments interval_write {_ _ _ _ _ _} _ {_ _} _.

Section MappingPackagePaths.
  Context {C : MappingCategory} (Z : @ShapeModelDiagram C).
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).

  Context (tensor_interval : forall X : Ob, MappingInterval X).
  Context (tensor_map : forall A R : Ob, Hom A R ->
    Hom (interval_object (tensor_interval A)) (interval_object (tensor_interval R))).
  Context (tensor_start : forall A R (i : Hom A R),
      interval_start (tensor_interval R) ∘ i = tensor_map A R i ∘ interval_start (tensor_interval A))
    (tensor_end : forall A R (i : Hom A R),
      interval_end (tensor_interval R) ∘ i = tensor_map A R i ∘ interval_end (tensor_interval A)).
  Context (start_pushout : forall A R (i : Hom A R), StartHornPushout (tensor_interval A) i)
    (endpoint_pushout : forall A R (i : Hom A R), EndpointPushout (tensor_interval A) i).
  Context (cofibration : forall A R : Ob, Hom A R -> Prop).
  Context (endpoint_cofibration : forall A R (i : Hom A R), cofibration A R i ->
    cofibration _ _ (endpoint_pushout_product (tensor_interval A) (tensor_interval R) i
      (tensor_map A R i) (tensor_start A R i) (tensor_end A R i) (endpoint_pushout A R i))).
  Context (M : forall J, ShapeModelMatchingObject Z J).
  Context (matching_lifts : forall A R (i : Hom A R), cofibration A R i ->
    forall J, MappingRightLiftingProperty
      (start_horn_pushout_product (tensor_interval A) (tensor_interval R) i
        (tensor_map A R i) (tensor_start A R i) (start_pushout A R i))
      (model_matching_map Z J (M J))).
  Context (map_sets : forall X, ShapeValuesAreSets (maps_into_diagram Z X)).
  Context (choose_map : forall X J (F : Hom X (model_at Z J) -> Prop),
    (exists x, F x) -> { x | F x }).
  Context (excluded_middle : forall P : Prop, P \/ ~ P)
    (describe_bool : forall test : bool -> Prop, (exists b, test b) -> { b : bool | test b }).

  Local Arguments package_data {_ _ _} _.
  Local Arguments package_data_sets {_ _ _} _.

  Local Abbreviation projection := (mapping_package_projection Z cofibration map_sets).
  Local Abbreviation Extensions := (MappingPackageBoundaryExtensions Z tensor_interval tensor_map tensor_start
    tensor_end endpoint_pushout cofibration endpoint_cofibration map_sets).
  Local Abbreviation next := (next_mapping_package Z tensor_interval tensor_map tensor_start tensor_end
    endpoint_pushout cofibration endpoint_cofibration map_sets).

  Section SelectedFibers.
    Context (h : MappingPackage Z cofibration).
    Local Abbreviation Vertices := (shape_pullback (package_datum Z cofibration h)
      (precompose_diagram_maps Z (package_inclusion Z cofibration h)) (map_sets (package_prescribed Z cofibration h))).
    Context (member : forall J, shape_value Vertices J -> Prop)
      (stable : forall J K (f : ShapeMap J K) x, member K x -> member J (shape_restrict Vertices f x))
      (irrelevant : forall J x (m m' : member J x), m = m').

    Local Abbreviation selected_projection := (selected_shape_projection (projection h) member stable irrelevant).
    Local Abbreviation chosen_next := (next_selected_mapping_package Z tensor_interval tensor_map tensor_start
      tensor_end endpoint_pushout cofibration endpoint_cofibration map_sets h member stable irrelevant).
    Context (s t : StrictShapeSection selected_projection).

    Definition selected_mapping_package_section_path :=
      section_path_projection (package_data_sets h) s t (projection chosen_next) (package_data_sets chosen_next).

    Local Abbreviation I := (tensor_interval (package_whole Z cofibration h)).
    Local Abbreviation A := (package_prescribed Z cofibration h).
    Local Abbreviation i := (package_inclusion Z cofibration h).
    Local Abbreviation path_edge := (section_path_map (package_data_sets h) s t (projection chosen_next)
      (package_data_sets chosen_next)).

    Definition selected_mapping_package_section_path_map (path : StrictShapeSection selected_mapping_package_section_path) :
      ShapePresheafMap (package_data h) (maps_into_diagram Z (interval_object I)) :=
      compose_shape_presheaf_maps
        (pullback_value_map (package_datum Z cofibration chosen_next)
          (precompose_diagram_maps Z (package_inclusion Z cofibration chosen_next))
          (map_sets (package_prescribed Z cofibration chosen_next))) (path_edge path).

    Lemma selected_mapping_package_section_path_map_parts
      (path : StrictShapeSection selected_mapping_package_section_path) J x :
      let w := map_shape_value (selected_mapping_package_section_path_map path) J x in
      w ∘ tensor_map A (package_whole Z cofibration h) i =
        map_shape_value (package_datum Z cofibration h) J x ∘ interval_collapse (tensor_interval A) /\
      w ∘ interval_start I = pullback_value (proj1_sig (map_shape_value (section_map selected_projection s) J x)) /\
      w ∘ interval_end I = pullback_value (proj1_sig (map_shape_value (section_map selected_projection t) J x)).
    Proof.
      pose (chosen_pair := map_shape_value (section_endpoint_pair (package_data_sets h) s t) J x).
      pose (pair := map_shape_value (ShapeMappingTower.forget_chosen_pair Z cofibration map_sets
        h member stable irrelevant) J chosen_pair).
      pose (edge := map_shape_value (path_edge path) J x).
      apply (mapping_package_endpoint_parts_over Z tensor_interval tensor_map tensor_start tensor_end endpoint_pushout cofibration endpoint_cofibration map_sets h J x pair).
      - pose proof (section_path_map_endpoints (package_data_sets h) s t (projection chosen_next)
          (package_data_sets chosen_next) path J x) as ends.
        change (pullback_datum edge = chosen_pair) in ends.
        pose proof (pullback_over edge) as over.
        now rewrite ends in over.
      - exact (section_right_inverse selected_projection s J x).
    Qed.

    Section ConstantPaths.
      Context {S : MappingCategory} (probes : @MappingBoundaryProbes S)
        (complexes : forall J : Shape, MappingBoundaryComplexes probes tensor_interval tensor_map (model_at Z J)).

      Local Abbreviation Selected := (selected_shape_values member stable irrelevant).
      Local Abbreviation d := (package_datum Z cofibration chosen_next).
      Local Abbreviation test := (precompose_diagram_maps Z (package_inclusion Z cofibration chosen_next)).
      Local Abbreviation sets := (map_sets (package_prescribed Z cofibration chosen_next)).
      Local Abbreviation Edges := (shape_pullback d test sets).

      Local Definition selected_mapping_package_constant_paths : ShapePresheafMap Selected Edges.
      Proof.
        unshelve refine (Build_ShapePresheafMap Selected Edges (fun J v =>
          Build_ShapePullbackValue d test J (Build_ShapePullbackValue selected_projection selected_projection J v v eq_refl)
            (map_shape_value (mapping_constant_interval Z tensor_interval cofibration map_sets h) J (proj1_sig v)) _) _).
        - apply (constant_extends_endpoint_pair Z tensor_interval tensor_map tensor_start tensor_end endpoint_pushout cofibration endpoint_cofibration map_sets h probes complexes J
            (Build_ShapePullbackValue (projection h) (projection h) J (proj1_sig v) (proj1_sig v) eq_refl)).
          reflexivity.
        - intros J K f v. apply (shape_pullback_ext d test sets).
          + apply (shape_pullback_ext selected_projection selected_projection (package_data_sets h)); reflexivity.
          + apply (map_shape_restrict _ _ (mapping_constant_interval Z tensor_interval cofibration map_sets h)).
      Defined.

      Definition selected_mapping_package_constant_path_prescription
        (common : ShapeSectionPrescription selected_projection)
        (agrees_s : ExtendsShapePrescription common s) (agrees_t : ExtendsShapePrescription common t) :
        ShapeSectionPrescription selected_mapping_package_section_path :=
        constant_shape_section_path_prescription (package_data_sets h) s t (projection chosen_next)
          (package_data_sets chosen_next) selected_mapping_package_constant_paths
          (fun _ _ => eq_refl) (fun _ _ => eq_refl) common agrees_s agrees_t.
      Lemma selected_mapping_package_section_path_constant
        (common : ShapeSectionPrescription selected_projection)
        (agrees_s : ExtendsShapePrescription common s) (agrees_t : ExtendsShapePrescription common t)
        (path : StrictShapeSection selected_mapping_package_section_path) :
        ExtendsShapePrescription (selected_mapping_package_constant_path_prescription common agrees_s agrees_t) path ->
        forall J x (m : prescribed_domain common J x),
          map_shape_value (selected_mapping_package_section_path_map path) J x =
          pullback_value (proj1_sig (prescribed_value common J x m)) ∘ interval_collapse I.
      Proof.
        intros extends J x m.
        exact (f_equal (fun v : shape_value (shape_pullback (section_endpoint_pair (package_data_sets h) s t)
          (projection chosen_next) (package_data_sets chosen_next)) J => pullback_value (pullback_value v)) (extends J x m)).
      Qed.
    End ConstantPaths.

    Definition extend_selected_mapping_package_section_path
      (extend : Extensions chosen_next) (prescription : ShapeSectionPrescription selected_mapping_package_section_path) :
      { path : StrictShapeSection selected_mapping_package_section_path | ExtendsShapePrescription prescription path } :=
      extend_shape_section_path (package_data_sets h) s t (projection chosen_next) (package_data_sets chosen_next)
        (choose_degeneracy_root_by_classical_choice excluded_middle describe_bool (package_data h))
        (package_path_lift Z tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout cofibration endpoint_cofibration M matching_lifts map_sets choose_map chosen_next extend) prescription
        (decide_shape_prescription excluded_middle describe_bool prescription).

    Definition join_selected_mapping_package_sections (extend : Extensions chosen_next) :
      StrictShapeSection selected_mapping_package_section_path :=
      shape_section_path (package_data_sets h) s t (projection chosen_next) (package_data_sets chosen_next)
        (choose_degeneracy_root_by_classical_choice excluded_middle describe_bool (package_data h))
        (package_path_lift Z tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout cofibration endpoint_cofibration M matching_lifts map_sets choose_map chosen_next extend).

    Definition extend_selected_mapping_package_section_path_from_trivial_fibers :=
      fun {S} probes complexes vertices fibers trivial prescription =>
        extend_selected_mapping_package_section_path
          (@selected_mapping_package_boundary_extensions_from_trivial_fibers C S probes Z
            tensor_interval tensor_map tensor_start tensor_end endpoint_pushout cofibration
            endpoint_cofibration map_sets complexes vertices h member stable irrelevant fibers trivial) prescription.

    Definition join_selected_mapping_package_sections_relatively_from_trivial_fibers :=
      fun {S} (probes : @MappingBoundaryProbes S) complexes vertices fibers trivial common agrees_s agrees_t =>
        extend_selected_mapping_package_section_path_from_trivial_fibers probes complexes vertices fibers trivial
          (selected_mapping_package_constant_path_prescription probes complexes common agrees_s agrees_t).

    Definition join_selected_mapping_package_sections_from_trivial_fibers :=
      fun {S} probes complexes vertices fibers trivial =>
        join_selected_mapping_package_sections
          (@selected_mapping_package_boundary_extensions_from_trivial_fibers C S probes Z
            tensor_interval tensor_map tensor_start tensor_end endpoint_pushout cofibration
            endpoint_cofibration map_sets complexes vertices h member stable irrelevant fibers trivial).
  End SelectedFibers.
End MappingPackagePaths.
