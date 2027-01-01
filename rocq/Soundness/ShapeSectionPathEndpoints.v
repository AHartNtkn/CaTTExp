(* Endpoint coordinates and constant paths for a mapping package. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeMatchingPaths
  ShapeRelativeMatching ShapeMappingHorn ShapeMappingEndpoints ShapeMappingTower
  ShapeSectionChoices ShapeMappingBoundary ShapeSelectedPaths.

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

Section MappingPackageEndpoints.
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
  Context (endpoint_pushout : forall A R (i : Hom A R), EndpointPushout (tensor_interval A) i).
  Context (cofibration : forall A R : Ob, Hom A R -> Prop).
  Context (endpoint_cofibration : forall A R (i : Hom A R), cofibration A R i ->
    cofibration _ _ (endpoint_pushout_product (tensor_interval A) (tensor_interval R) i
      (tensor_map A R i) (tensor_start A R i) (tensor_end A R i) (endpoint_pushout A R i))).
  Context (map_sets : forall X, ShapeValuesAreSets (maps_into_diagram Z X)).

  Local Arguments package_data {_ _ _} _.
  Local Arguments package_data_sets {_ _ _} _.

  Local Abbreviation next := (next_mapping_package Z tensor_interval tensor_map tensor_start tensor_end
    endpoint_pushout cofibration endpoint_cofibration map_sets).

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

    Lemma mapping_package_endpoint_parts_over J x (pair : shape_value (package_data (next h)) J)
      (w : Hom (interval_object I) (model_at Z J)) :
      w ∘ package_inclusion Z cofibration (next h) = map_shape_value cylinder_datum J pair ->
      pullback_datum (pullback_datum pair) = x ->
      w ∘ tensor_map A R i = map_shape_value base_datum J x ∘ interval_collapse (tensor_interval A) /\
      w ∘ interval_start I = pullback_value (pullback_datum pair) /\
      w ∘ interval_end I = pullback_value (pullback_value pair).
    Proof.
      intros extends <-. now apply (mapping_package_endpoint_parts J pair).
    Qed.

    Local Abbreviation Vertices := (shape_pullback base_datum (precompose_diagram_maps Z i) (map_sets A)).

    Definition mapping_constant_interval : ShapePresheafMap Vertices (maps_into_diagram Z (interval_object I)).
    Proof.
      refine (Build_ShapePresheafMap Vertices (maps_into_diagram Z (interval_object I))
        (fun J v => pullback_value v ∘ interval_collapse I) _).
      intros J K f v. symmetry. apply mapping_comp_assoc.
    Defined.

    Lemma constant_extends_endpoint_pair {S} (probes : @MappingBoundaryProbes S)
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

End MappingPackageEndpoints.
