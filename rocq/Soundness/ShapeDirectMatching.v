(* When the package inclusion is a trivial cofibration, the
   model matching fibration lifts the boundary directly. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections
  ShapeRelativeMatching ShapeMappingHorn.

Local Infix "∘" := mapping_comp (at level 40, left associativity).

Section DirectMatching.
  Context {C : MappingCategory} (Z : @ShapeModelDiagram C)
    {A R : mapping_object C} (i : mapping_hom C A R)
    {D : ShapePresheaf} (datum : ShapePresheafMap D (maps_into_diagram Z A))
    (sets : ShapeValuesAreSets (maps_into_diagram Z A)).
  Local Abbreviation p := (precompose_diagram_maps Z i).
  Local Abbreviation P := (pullback_datum_map datum p sets).
  Local Arguments pullback_datum {_ _ _ _ _ _} _.
  Local Arguments pullback_value {_ _ _ _ _ _} _.

  Context (M : forall J, ShapeModelMatchingObject Z J)
    (lift : forall J, MappingRightLiftingProperty i (model_matching_map Z J (M J)))
    (choose_map : forall J (test : mapping_hom C R (model_at Z J) -> Prop),
      (exists x, test x) -> {x | test x}).

  Local Definition direct_matching_boundary J (b : ShapeBoundary (shape_pullback datum p sets) J) :
    ShapeBoundary (maps_into_diagram Z R) J.
  Proof.
    refine (Build_ShapeBoundary (maps_into_diagram Z R) J
      (fun K f face lower => pullback_value (boundary_value b K f face lower)) _).
    intros L K f g face lower face' lower' face_g.
    exact (f_equal pullback_value (boundary_restrict _ _ b L K f g face lower face' lower' face_g)).
  Defined.

  Theorem mapping_package_direct_matching_lift : ShapeMatchingLift P.
  Proof.
    intros J d _ b over.
    pose (shell := direct_matching_boundary J b).
    pose (matched := model_matching_assemble Z (M J) shell).
    pose (at_datum := map_shape_value datum J d).
    assert (square : model_matching_map Z J (M J) ∘ at_datum = matched ∘ i).
    { apply (model_matching_ext Z J (M J)).
      intros K f face lower. rewrite !mapping_comp_assoc, model_matching_map_face.
      unfold matched. rewrite model_matching_assemble_face.
      pose proof (pullback_over (boundary_value b K f face lower)) as agrees.
      change (boundary_value shell K f face lower ∘ i =
        map_shape_value datum K (map_shape_value P K (boundary_value b K f face lower))) in agrees.
      rewrite over, map_shape_restrict in agrees. symmetry. exact agrees. }
    destruct (choose_map J _ (lift J at_datum matched square)) as [e [extends eq_faces]].
    exists (Build_ShapePullbackValue datum p J d e extends). split; [reflexivity|].
    intros K f face lower. apply (shape_pullback_ext datum p sets).
    - symmetry. apply over.
    - pose proof (f_equal (fun q => model_matching_face Z J (M J) K f face lower ∘ q) eq_faces) as same.
      change (model_matching_face Z J (M J) K f face lower ∘ (model_matching_map Z J (M J) ∘ e) =
        model_matching_face Z J (M J) K f face lower ∘ matched) in same.
      rewrite mapping_comp_assoc, model_matching_map_face in same.
      unfold matched in same. now rewrite model_matching_assemble_face in same.
  Defined.

  Theorem extend_mapping_package_directly
    (roots : forall J (x : shape_value D J), DegeneracyRoot D x)
    (prescription : ShapeSectionPrescription P) (decide : DecidePrescription prescription) :
    { s : StrictShapeSection P | ExtendsShapePrescription prescription s }.
  Proof. exact (extend_strict_shape_section P roots mapping_package_direct_matching_lift prescription decide). Defined.
End DirectMatching.
