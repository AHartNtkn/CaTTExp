(* The uniqueness clause of the strict section lemma (theorem-r-proof.md, §3). *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeMatchingPaths
  ShapeRelativeMatching ShapeMappingHorn ShapeMappingEndpoints ShapeMappingTower
  ShapeSectionChoices ShapeMappingBoundary ShapeSelectedPaths.

Section SectionEndpoints.
  Context {D V : ShapePresheaf} {p : ShapePresheafMap V D}
    (sets : ShapeValuesAreSets D) (s t : StrictShapeSection p).

  Definition section_endpoint_pair : ShapePresheafMap D (shape_pullback p p sets).
  Proof.
    refine (Build_ShapePresheafMap D (shape_pullback p p sets) (fun J x =>
      Build_ShapePullbackValue p p J (map_shape_value (section_map p s) J x)
        (map_shape_value (section_map p t) J x)
        (eq_trans (section_right_inverse p t J x) (eq_sym (section_right_inverse p s J x)))) _).
    intros J K f x. apply (shape_pullback_ext p p sets); apply map_shape_restrict.
  Defined.

  Context {E : ShapePresheaf} (ends : ShapePresheafMap E (shape_pullback p p sets))
    (pair_sets : ShapeValuesAreSets (shape_pullback p p sets)).

  (* Pull back the endpoint map along the pair of sections. A section of
     this projection is a natural family of paths with the given ends. *)
  Definition section_path_projection := pullback_datum_map section_endpoint_pair ends pair_sets.

  Local Lemma section_endpoint_pair_nondegenerate J (x : shape_value D J) :
    IsNondegenerate D x ->
    IsNondegenerate (shape_pullback p p sets) (map_shape_value section_endpoint_pair J x).
  Proof.
    intros nondeg K f y proj lower equality.
    apply (nondeg K f (map_shape_value p K (pullback_datum y)) proj lower).
    rewrite <- map_shape_restrict.
    change (map_shape_value p J (pullback_datum (shape_restrict (shape_pullback p p sets) f y)) = x).
    rewrite equality. apply (section_right_inverse p s).
  Qed.

  Local Definition section_path_matching_lift (fill : ShapeMatchingLift ends) :
    ShapeMatchingLift section_path_projection.
  Proof.
    intros J x nondeg boundary over.
    pose (B := shape_pullback section_endpoint_pair ends pair_sets).
    unshelve epose (edges := Build_ShapeBoundary E J (fun K f face lower =>
      pullback_value (boundary_value boundary K f face lower)) _).
    { intros L K f g face_f lower_K face_fg lower_L face_g.
      change (pullback_value (shape_restrict B g (boundary_value boundary K f face_f lower_K)) =
        pullback_value (boundary_value boundary L (shape_comp f g) face_fg lower_L)).
      exact (f_equal (fun e => pullback_value e)
        (boundary_restrict _ _ boundary L K f g face_f lower_K face_fg lower_L face_g)). }
    assert (ends_over : forall K f face lower,
      map_shape_value ends K (boundary_value edges K f face lower) =
      shape_restrict (shape_pullback p p sets) f (map_shape_value section_endpoint_pair J x)).
    { intros K f face lower.
      change (map_shape_value ends K (pullback_value (boundary_value boundary K f face lower)) =
        shape_restrict (shape_pullback p p sets) f (map_shape_value section_endpoint_pair J x)).
      rewrite (pullback_over (boundary_value boundary K f face lower)).
      rewrite <- map_shape_restrict.
      exact (f_equal (map_shape_value section_endpoint_pair K) (over K f face lower)). }
    destruct (fill J _ (section_endpoint_pair_nondegenerate J x nondeg) edges ends_over)
      as [edge [ends_edge faces]].
    exists (Build_ShapePullbackValue section_endpoint_pair ends J x edge ends_edge).
    split; [reflexivity |].
    intros K f face lower. apply (shape_pullback_ext _ _ pair_sets).
    - symmetry. exact (over K f face lower).
    - exact (faces K f face lower).
  Defined.

  (* This also allows a previously chosen family of paths to be fixed on
     a subpresheaf of the data. *)
  Definition extend_shape_section_path
    (roots : forall J (x : shape_value D J), DegeneracyRoot D x)
    (fill : ShapeMatchingLift ends)
    (prescription : ShapeSectionPrescription section_path_projection)
    (decide : DecidePrescription prescription) :
    { path : StrictShapeSection section_path_projection | ExtendsShapePrescription prescription path } :=
    extend_strict_shape_section section_path_projection roots
      (section_path_matching_lift fill) prescription decide.

  Definition shape_section_path
    (roots : forall J (x : shape_value D J), DegeneracyRoot D x)
    (fill : ShapeMatchingLift ends) : StrictShapeSection section_path_projection :=
    strict_shape_section section_path_projection roots (section_path_matching_lift fill).

  Definition section_path_map (path : StrictShapeSection section_path_projection) : ShapePresheafMap D E :=
    compose_shape_presheaf_maps (pullback_value_map section_endpoint_pair ends pair_sets)
      (section_map section_path_projection path).

  Lemma section_path_map_endpoints (path : StrictShapeSection section_path_projection) :
    forall J x, map_shape_value ends J (map_shape_value (section_path_map path) J x) =
      map_shape_value section_endpoint_pair J x.
  Proof.
    intros J x.
    pose (e := map_shape_value (section_map section_path_projection path) J x).
    change (map_shape_value ends J (pullback_value e) = map_shape_value section_endpoint_pair J x).
    rewrite (pullback_over e).
    exact (f_equal (map_shape_value section_endpoint_pair J) (section_right_inverse section_path_projection path J x)).
  Qed.
  Section ConstantPrescription.
    Context (constant_path : ShapePresheafMap V E)
      (constant_source : forall J v, pullback_datum (map_shape_value ends J (map_shape_value constant_path J v)) = v)
      (constant_target : forall J v, pullback_value (map_shape_value ends J (map_shape_value constant_path J v)) = v).
    Context (common : ShapeSectionPrescription p)
      (agrees_s : ExtendsShapePrescription common s) (agrees_t : ExtendsShapePrescription common t).

    Local Definition prescribed_constant_path J x (member : prescribed_domain common J x) :
      shape_value (shape_pullback section_endpoint_pair ends pair_sets) J.
    Proof.
      refine (Build_ShapePullbackValue section_endpoint_pair ends J x
        (map_shape_value constant_path J (prescribed_value common J x member)) _).
      apply (shape_pullback_ext p p sets).
      - rewrite constant_source. symmetry. exact (agrees_s J x member).
      - rewrite constant_target. symmetry. exact (agrees_t J x member).
    Defined.

    Definition constant_shape_section_path_prescription : ShapeSectionPrescription section_path_projection.
    Proof.
      refine {| prescribed_domain := prescribed_domain common;
        prescribed_closed := prescribed_closed _ common;
        prescribed_value := prescribed_constant_path |}.
      - reflexivity.
      - intros J K f x member restricts. apply (shape_pullback_ext _ _ pair_sets); [reflexivity |].
        change (shape_restrict E f (map_shape_value constant_path K (prescribed_value common K x member)) =
          map_shape_value constant_path J (prescribed_value common J (shape_restrict D f x) restricts)).
        rewrite <- map_shape_restrict.
        now rewrite (prescribed_restrict _ common J K f x member restricts).
    Defined.
  End ConstantPrescription.
End SectionEndpoints.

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

Section ConstantInterval.
  Context {C S : MappingCategory} (probes : @MappingBoundaryProbes S).
  Context (tensor_interval : forall X : mapping_object C, MappingInterval X).
  Context (tensor_map : forall A R, mapping_hom C A R ->
    mapping_hom C (interval_object (tensor_interval A)) (interval_object (tensor_interval R))).
  Context {X : mapping_object C} (E : MappingBoundaryComplexes probes tensor_interval tensor_map X).

  Local Lemma mapping_constant_interval_precompose A R (i : mapping_hom C A R) (v : mapping_hom C R X) :
    (v ∘ interval_collapse (tensor_interval R)) ∘ tensor_map A R i =
    (v ∘ i) ∘ interval_collapse (tensor_interval A).
  Proof.
    pose proof (probe_terminal_unique probes (probe_point probes)
      (mapping_id S (probe_point probes))) as terminal_point.
    assert (read_constant : forall B (w : mapping_hom C B X),
      interval_read E (complex_vertex E (w ∘ interval_collapse (tensor_interval B))) =
      complex_vertex E w ∘ probe_terminal probes (interval_object (probe_interval probes (probe_point probes)))).
    { intros B w.
      pose proof (interval_read_constant probes tensor_interval tensor_map X E B (probe_point probes) w) as read.
      now rewrite <- terminal_point, mapping_comp_id_right in read. }
    assert (same : interval_read E (complex_vertex E ((v ∘ interval_collapse (tensor_interval R)) ∘ tensor_map A R i)) =
      interval_read E (complex_vertex E ((v ∘ i) ∘ interval_collapse (tensor_interval A)))).
    { rewrite <- complex_vertex_precompose, interval_read_precompose, !read_constant.
      now rewrite mapping_comp_assoc, complex_vertex_precompose. }
    apply (f_equal (fun f => vertex_map E (interval_write E f))) in same.
    now rewrite !interval_write_read, !complex_vertex_from_to in same.
  Qed.
End ConstantInterval.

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

  Local Definition package_path_lift (h : MappingPackage Z cofibration)
    (extend : Extensions h) : ShapeMatchingLift (projection h) :=
    shape_matching_lift_from_contractible_fibers (projection h) (fun n =>
      mapping_package_fiber_path_tower Z tensor_interval tensor_map tensor_start tensor_end
        start_pushout endpoint_pushout cofibration endpoint_cofibration M matching_lifts map_sets choose_map
        n h extend).

  Section EndpointPieces.
    Context (h : MappingPackage Z cofibration).
    Local Abbreviation A := (package_prescribed Z cofibration h).
    Local Abbreviation R := (package_whole Z cofibration h).
    Local Abbreviation i := (package_inclusion Z cofibration h).
    Local Abbreviation P := (endpoint_pushout A R i).
    Local Abbreviation I := (tensor_interval R).
    Local Abbreviation base_datum := (package_datum Z cofibration h).
    Local Abbreviation cylinder_datum := (package_datum Z cofibration (next h)).

    (* Describe the cylinder by its restriction to the original prescribed
       part and by its two endpoint maps. *)
    Lemma mapping_package_endpoint_parts J (pair : shape_value (package_data (next h)) J)
      (w : Hom (interval_object I) (model_at Z J)) :
      w ∘ package_inclusion Z cofibration (next h) = map_shape_value cylinder_datum J pair <->
      w ∘ tensor_map A R i =
        map_shape_value base_datum J (pullback_datum (pullback_datum pair)) ∘ interval_collapse (tensor_interval A) /\
      w ∘ interval_start I = pullback_value (pullback_datum pair) /\
      w ∘ interval_end I = pullback_value (pullback_value pair).
    Proof.
      cbn [next_mapping_package package_inclusion package_datum ShapeMappingEndpoints.endpoint_datum map_shape_value].
      unfold ShapeMappingTower.next_inclusion, endpoint_pushout_product, ShapeMappingEndpoints.endpoint_map.
      split.
      - intros extends. split; [| split].
        + pose proof (f_equal (fun f => f ∘ endpoint_prescribed P) extends) as part.
          cbn beta in part.
          rewrite <- (mapping_comp_assoc C _ _ _ _ w _ (endpoint_prescribed P)) in part.
          now rewrite !endpoint_assemble_prescribed in part.
        + pose proof (f_equal (fun f => f ∘ endpoint_start P) extends) as part.
          cbn beta in part.
          rewrite <- (mapping_comp_assoc C _ _ _ _ w _ (endpoint_start P)) in part.
          now rewrite !endpoint_assemble_start in part.
        + pose proof (f_equal (fun f => f ∘ endpoint_end P) extends) as part.
          cbn beta in part.
          rewrite <- (mapping_comp_assoc C _ _ _ _ w _ (endpoint_end P)) in part.
          now rewrite !endpoint_assemble_end in part.
      - intros [over [source target]]. apply (endpoint_ext (tensor_interval A) i P).
        + now rewrite <- (mapping_comp_assoc C _ _ _ _ w _ (endpoint_prescribed P)), !endpoint_assemble_prescribed.
        + now rewrite <- (mapping_comp_assoc C _ _ _ _ w _ (endpoint_start P)), !endpoint_assemble_start.
        + now rewrite <- (mapping_comp_assoc C _ _ _ _ w _ (endpoint_end P)), !endpoint_assemble_end.
    Qed.
    Local Abbreviation Vertices := (shape_pullback base_datum (precompose_diagram_maps Z i) (map_sets A)).

    Local Definition mapping_constant_interval : ShapePresheafMap Vertices (maps_into_diagram Z (interval_object I)).
    Proof.
      refine (Build_ShapePresheafMap Vertices (maps_into_diagram Z (interval_object I))
        (fun J v => pullback_value v ∘ interval_collapse I) _).
      intros J K f v. symmetry. apply mapping_comp_assoc.
    Defined.

    Local Lemma constant_extends_endpoint_pair {S} (probes : @MappingBoundaryProbes S)
      (complexes : forall J : Shape, MappingBoundaryComplexes probes tensor_interval tensor_map (model_at Z J))
      J (pair : shape_value (package_data (next h)) J) :
      pullback_value (pullback_datum pair) = pullback_value (pullback_value pair) ->
      map_shape_value mapping_constant_interval J (pullback_datum pair) ∘ package_inclusion Z cofibration (next h) =
      map_shape_value cylinder_datum J pair.
    Proof.
      intros same. apply (mapping_package_endpoint_parts J pair). split; [| split].
      - cbn [mapping_constant_interval map_shape_value].
        rewrite (mapping_constant_interval_precompose probes tensor_interval tensor_map (complexes J)).
        exact (f_equal (fun f => f ∘ interval_collapse (tensor_interval A)) (pullback_over (pullback_datum pair))).
      - cbn [mapping_constant_interval map_shape_value].
        now rewrite <- (mapping_comp_assoc C _ _ _ _ (pullback_value (pullback_datum pair))),
          interval_collapse_start, mapping_comp_id_right.
      - cbn [mapping_constant_interval map_shape_value].
        now rewrite <- (mapping_comp_assoc C _ _ _ _ (pullback_value (pullback_datum pair))),
          interval_collapse_end, mapping_comp_id_right.
    Qed.
  End EndpointPieces.

  Section WholeFibers.
    Context (h : MappingPackage Z cofibration)
      (s t : StrictShapeSection (projection h)).

    Definition mapping_package_section_path :=
      section_path_projection (package_data_sets h) s t (projection (next h)) (package_data_sets (next h)).

    Local Abbreviation I := (tensor_interval (package_whole Z cofibration h)).
    Local Abbreviation A := (package_prescribed Z cofibration h).
    Local Abbreviation i := (package_inclusion Z cofibration h).
    Local Abbreviation path_edge := (section_path_map (package_data_sets h) s t (projection (next h))
      (package_data_sets (next h))).

    Definition mapping_package_section_path_map (path : StrictShapeSection mapping_package_section_path) :
      ShapePresheafMap (package_data h) (maps_into_diagram Z (interval_object I)) :=
      compose_shape_presheaf_maps
        (pullback_value_map (package_datum Z cofibration (next h))
          (precompose_diagram_maps Z (package_inclusion Z cofibration (next h)))
          (map_sets (package_prescribed Z cofibration (next h)))) (path_edge path).

    Lemma mapping_package_section_path_map_parts (path : StrictShapeSection mapping_package_section_path) J x :
      let w := map_shape_value (mapping_package_section_path_map path) J x in
      w ∘ tensor_map A (package_whole Z cofibration h) i =
        map_shape_value (package_datum Z cofibration h) J x ∘ interval_collapse (tensor_interval A) /\
      w ∘ interval_start I = pullback_value (map_shape_value (section_map (projection h) s) J x) /\
      w ∘ interval_end I = pullback_value (map_shape_value (section_map (projection h) t) J x).
    Proof.
      pose (e := map_shape_value (path_edge path) J x).
      pose proof (pullback_over e) as over.
      pose proof (section_path_map_endpoints (package_data_sets h) s t (projection (next h))
        (package_data_sets (next h)) path J x) as ends.
      change (pullback_datum e = map_shape_value (section_endpoint_pair (package_data_sets h) s t) J x) in ends.
      rewrite ends in over.
      apply mapping_package_endpoint_parts in over.
      cbn [section_endpoint_pair map_shape_value pullback_datum pullback_value] in over.
      pose proof (section_right_inverse (projection h) s J x) as source_over.
      change (pullback_datum (map_shape_value (section_map (projection h) s) J x) = x) in source_over.
      destruct over as [over [source target]].
      split; [| exact (conj source target)].
      etransitivity; [exact over |].
      exact (f_equal (fun y => map_shape_value (package_datum Z cofibration h) J y ∘
        interval_collapse (tensor_interval A)) source_over).
    Qed.

    Section ConstantPaths.
      Context {S : MappingCategory} (probes : @MappingBoundaryProbes S)
        (complexes : forall J : Shape, MappingBoundaryComplexes probes tensor_interval tensor_map (model_at Z J)).

      Local Abbreviation n := (next h).
      Local Abbreviation Vertices := (shape_pullback (package_datum Z cofibration h)
        (precompose_diagram_maps Z (package_inclusion Z cofibration h)) (map_sets (package_prescribed Z cofibration h))).
      Local Abbreviation d := (package_datum Z cofibration n).
      Local Abbreviation test := (precompose_diagram_maps Z (package_inclusion Z cofibration n)).
      Local Abbreviation sets := (map_sets (package_prescribed Z cofibration n)).
      Local Abbreviation Edges := (shape_pullback d test sets).

      Local Definition mapping_package_constant_paths : ShapePresheafMap Vertices Edges.
      Proof.
        unshelve refine (Build_ShapePresheafMap Vertices Edges (fun J v =>
          Build_ShapePullbackValue d test J (Build_ShapePullbackValue (projection h) (projection h) J v v eq_refl)
            (map_shape_value (mapping_constant_interval h) J v) _) _).
        - apply (constant_extends_endpoint_pair h probes complexes J
            (Build_ShapePullbackValue (projection h) (projection h) J v v eq_refl)). reflexivity.
        - intros J K f v. apply (shape_pullback_ext d test sets).
          + apply (shape_pullback_ext (projection h) (projection h) (package_data_sets h)); reflexivity.
          + apply (map_shape_restrict _ _ (mapping_constant_interval h)).
      Defined.

      Definition mapping_package_constant_path_prescription
        (common : ShapeSectionPrescription (projection h))
        (agrees_s : ExtendsShapePrescription common s) (agrees_t : ExtendsShapePrescription common t) :
        ShapeSectionPrescription mapping_package_section_path :=
        constant_shape_section_path_prescription (package_data_sets h) s t (projection n) (package_data_sets n)
          mapping_package_constant_paths (fun _ _ => eq_refl) (fun _ _ => eq_refl) common agrees_s agrees_t.
      Lemma mapping_package_section_path_constant
        (common : ShapeSectionPrescription (projection h))
        (agrees_s : ExtendsShapePrescription common s) (agrees_t : ExtendsShapePrescription common t)
        (path : StrictShapeSection mapping_package_section_path) :
        ExtendsShapePrescription (mapping_package_constant_path_prescription common agrees_s agrees_t) path ->
        forall J x (m : prescribed_domain common J x),
          map_shape_value (mapping_package_section_path_map path) J x =
          pullback_value (prescribed_value common J x m) ∘ interval_collapse I.
      Proof.
        intros extends J x m.
        exact (f_equal (fun v : shape_value (shape_pullback (section_endpoint_pair (package_data_sets h) s t)
          (projection n) (package_data_sets n)) J => pullback_value (pullback_value v)) (extends J x m)).
      Qed.
    End ConstantPaths.

    Definition extend_mapping_package_section_path
      (extend : Extensions h) (prescription : ShapeSectionPrescription mapping_package_section_path) :
      { path : StrictShapeSection mapping_package_section_path | ExtendsShapePrescription prescription path } :=
      extend_shape_section_path (package_data_sets h) s t (projection (next h)) (package_data_sets (next h))
        (choose_degeneracy_root_by_classical_choice excluded_middle describe_bool (package_data h))
        (package_path_lift (next h) (fun n J x => extend (S n) J x)) prescription
        (decide_shape_prescription excluded_middle describe_bool prescription).

    Definition join_mapping_package_sections (extend : Extensions h) : StrictShapeSection mapping_package_section_path :=
      shape_section_path (package_data_sets h) s t (projection (next h)) (package_data_sets (next h))
        (choose_degeneracy_root_by_classical_choice excluded_middle describe_bool (package_data h))
        (package_path_lift (next h) (fun n J x => extend (S n) J x)).

    Definition extend_mapping_package_section_path_from_trivial_fibers :=
      fun {S} probes complexes fibers trivial prescription =>
        extend_mapping_package_section_path
          (@mapping_package_boundary_extensions_from_trivial_fibers C S probes Z
            tensor_interval tensor_map tensor_start tensor_end endpoint_pushout cofibration
            endpoint_cofibration map_sets complexes h fibers trivial) prescription.

    Definition join_mapping_package_sections_relatively_from_trivial_fibers :=
      fun {S} (probes : @MappingBoundaryProbes S) complexes fibers trivial common agrees_s agrees_t =>
        extend_mapping_package_section_path_from_trivial_fibers probes complexes fibers trivial
          (mapping_package_constant_path_prescription probes complexes common agrees_s agrees_t).

    Definition join_mapping_package_sections_from_trivial_fibers :=
      fun {S} probes complexes fibers trivial =>
        join_mapping_package_sections
          (@mapping_package_boundary_extensions_from_trivial_fibers C S probes Z
            tensor_interval tensor_map tensor_start tensor_end endpoint_pushout cofibration
            endpoint_cofibration map_sets complexes h fibers trivial).
  End WholeFibers.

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
      pose (e := map_shape_value (path_edge path) J x).
      pose proof (pullback_over e) as over.
      pose proof (section_path_map_endpoints (package_data_sets h) s t (projection chosen_next)
        (package_data_sets chosen_next) path J x) as ends.
      change (pullback_datum e = map_shape_value (section_endpoint_pair (package_data_sets h) s t) J x) in ends.
      rewrite ends in over.
      pose (pair := map_shape_value (ShapeMappingTower.forget_chosen_pair Z cofibration map_sets
        h member stable irrelevant) J (map_shape_value (section_endpoint_pair (package_data_sets h) s t) J x)).
      change (pullback_value e ∘ package_inclusion Z cofibration (next h) =
        map_shape_value (package_datum Z cofibration (next h)) J pair) in over.
      apply mapping_package_endpoint_parts in over.
      cbn [pair ShapeMappingTower.forget_chosen_pair ShapeMappingTower.forget_selected_pairs
        ShapeMappingTower.map_fiber_pairs ShapeMappingTower.forget_selected_vertices
        section_endpoint_pair map_shape_value pullback_datum pullback_value] in over.
      pose proof (section_right_inverse selected_projection s J x) as source_over.
      change (pullback_datum (proj1_sig (map_shape_value (section_map selected_projection s) J x)) = x) in source_over.
      destruct over as [over [source target]].
      split; [| exact (conj source target)].
      etransitivity; [exact over |].
      exact (f_equal (fun y => map_shape_value (package_datum Z cofibration h) J y ∘
        interval_collapse (tensor_interval A)) source_over).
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
            (map_shape_value (mapping_constant_interval h) J (proj1_sig v)) _) _).
        - apply (constant_extends_endpoint_pair h probes complexes J
            (Build_ShapePullbackValue (projection h) (projection h) J (proj1_sig v) (proj1_sig v) eq_refl)).
          reflexivity.
        - intros J K f v. apply (shape_pullback_ext d test sets).
          + apply (shape_pullback_ext selected_projection selected_projection (package_data_sets h)); reflexivity.
          + apply (map_shape_restrict _ _ (mapping_constant_interval h)).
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
        (package_path_lift chosen_next extend) prescription
        (decide_shape_prescription excluded_middle describe_bool prescription).

    Definition join_selected_mapping_package_sections (extend : Extensions chosen_next) :
      StrictShapeSection selected_mapping_package_section_path :=
      shape_section_path (package_data_sets h) s t (projection chosen_next) (package_data_sets chosen_next)
        (choose_degeneracy_root_by_classical_choice excluded_middle describe_bool (package_data h))
        (package_path_lift chosen_next extend).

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
