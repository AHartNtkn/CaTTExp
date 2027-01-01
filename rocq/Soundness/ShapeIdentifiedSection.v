(* Strict, relative choices for the identified-cell attachment in
   theorem-r-proof.md §4.1, once its shape and model lifting data are
   given. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeRelativeMatching
  ShapeMappingHorn ShapeCellIdentification ShapeDirectMatching.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.
Local Arguments interval_start {_ _} _.
Local Arguments interval_end {_ _} _.
Local Arguments interval_collapse {_ _} _.
Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
Local Arguments pushout_include {_ _ _ _ _ _} _.
Local Arguments pushout_attach {_ _ _ _ _ _} _.

Section IdentifiedSection.
  Context {C : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).
  Context {B D E : Ob} (boundary : Hom B D) (IB : MappingInterval B) (ID : MappingInterval D)
    (boundary_interval : Hom (interval_object IB) (interval_object ID))
    (start_natural : interval_start ID ∘ boundary = boundary_interval ∘ interval_start IB)
    (H : StartHornPushout IB boundary) (cell : Hom D E).
  Local Abbreviation horn := (start_horn_pushout_product IB ID boundary boundary_interval start_natural H).
  Context (P : MappingPushout horn (identification_attaching_map boundary IB H cell)).
  Local Abbreviation R := (mapping_pushout_object P).
  Local Abbreviation inclusion := (pushout_include P).
  Local Abbreviation identified := (identification_cell boundary IB ID boundary_interval start_natural H cell P).

  Context (Z : @ShapeModelDiagram C)
    {Data : ShapePresheaf} (datum : ShapePresheafMap Data (maps_into_diagram Z E))
    (sets : ShapeValuesAreSets (maps_into_diagram Z E))
    (M : forall J, ShapeModelMatchingObject Z J)
    (matching_horn_lifts : forall J, MappingRightLiftingProperty horn (model_matching_map Z J (M J)))
    (choose_map : forall J (test : Hom R (model_at Z J) -> Prop),
      (exists x, test x) -> {x | test x})
    (roots : forall J (d : shape_value Data J), DegeneracyRoot Data d).
  Local Abbreviation p := (precompose_diagram_maps Z inclusion).
  Local Abbreviation q := (pullback_datum_map datum p sets).

  Definition extend_identified_cell_section
    (prescription : ShapeSectionPrescription q) (decide : DecidePrescription prescription) :
    { s : StrictShapeSection q | ExtendsShapePrescription prescription s } :=
    extend_mapping_package_directly Z inclusion datum sets M
      (fun J => mapping_pushout_cobase_lifts horn _ P (model_matching_map Z J (M J)) (matching_horn_lifts J))
      choose_map roots prescription decide.

  Context (s : StrictShapeSection q).
  Local Abbreviation solutions := (compose_shape_presheaf_maps (pullback_value_map datum p sets) (section_map q s)).
  Definition identified_cell_values : ShapePresheafMap Data (maps_into_diagram Z D) :=
    compose_shape_presheaf_maps (precompose_diagram_maps Z identified) solutions.
  Definition identified_cell_paths : ShapePresheafMap Data (maps_into_diagram Z (interval_object ID)) :=
    compose_shape_presheaf_maps (precompose_diagram_maps Z (pushout_attach P)) solutions.

  Theorem identified_cell_path_restricts J (x : shape_value Data J) :
    map_shape_value identified_cell_paths J x ∘ interval_start ID = map_shape_value datum J x ∘ cell /\
    map_shape_value identified_cell_paths J x ∘ boundary_interval =
      (map_shape_value datum J x ∘ cell ∘ boundary) ∘ interval_collapse IB /\
    map_shape_value identified_cell_paths J x ∘ interval_end ID =
      map_shape_value identified_cell_values J x.
  Proof.
    pose (v := map_shape_value (section_map q s) J x).
    pose (r := pullback_value v).
    assert (over : r ∘ inclusion = map_shape_value datum J x).
    { pose proof (pullback_over v) as agrees.
      change (r ∘ inclusion = map_shape_value datum J (map_shape_value q J v)) in agrees.
      unfold v in agrees. now rewrite (section_right_inverse q s) in agrees. }
    change ((r ∘ pushout_attach P) ∘ interval_start ID = map_shape_value datum J x ∘ cell /\
      (r ∘ pushout_attach P) ∘ boundary_interval =
        (map_shape_value datum J x ∘ cell ∘ boundary) ∘ interval_collapse IB /\
      (r ∘ pushout_attach P) ∘ interval_end ID = r ∘ identified).
    destruct (identification_cell_path_readout boundary IB ID boundary_interval start_natural H cell P r)
      as [at_start at_boundary].
    rewrite over in at_start, at_boundary. split; [exact at_start|]. split; [exact at_boundary|].
    unfold identification_cell. symmetry. apply mapping_comp_assoc.
  Qed.
End IdentifiedSection.
