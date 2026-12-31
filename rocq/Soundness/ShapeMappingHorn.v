(* The pushout-product argument for the start horn in theorem-r-proof.md,
   Lemma 2.3. Tensoring with the simplicial 0-simplex is identified with
   the identity. The interval objects below use the simplicial interval,
   independently of the diagram shape 𝔼. *)
From CaTTExp.Soundness Require Import Shapes ShapeReedy ShapeEZ ShapeSections
  ShapeMatchingPaths ShapeRelativeMatching.

Record MappingCategory := {
  mapping_object : Type;
  mapping_hom : mapping_object -> mapping_object -> Type;
  mapping_id : forall X, mapping_hom X X;
  mapping_comp : forall {X Y Z}, mapping_hom Y Z -> mapping_hom X Y -> mapping_hom X Z;
  mapping_comp_id_right : forall X Y (f : mapping_hom X Y), mapping_comp f (mapping_id X) = f;
  mapping_comp_id_left : forall X Y (f : mapping_hom X Y), mapping_comp (mapping_id Y) f = f;
  mapping_comp_assoc : forall W X Y Z (h : mapping_hom Y Z) (g : mapping_hom X Y)
    (f : mapping_hom W X), mapping_comp h (mapping_comp g f) = mapping_comp (mapping_comp h g) f;
}.

Arguments mapping_comp {_ _ _ _} _ _.
Local Infix "∘" := mapping_comp (at level 40, left associativity).

Definition MappingRightLiftingProperty {C : MappingCategory} {A B X Y : mapping_object C}
  (i : mapping_hom C A B) (p : mapping_hom C X Y) : Prop :=
  forall (top : mapping_hom C A X) (bottom : mapping_hom C B Y),
    p ∘ top = bottom ∘ i ->
    exists e : mapping_hom C B X, e ∘ i = top /\ p ∘ e = bottom.

Definition MappingRightLiftingOperation {C : MappingCategory} {A B X Y : mapping_object C}
  (i : mapping_hom C A B) (p : mapping_hom C X Y) : Type :=
  forall (top : mapping_hom C A X) (bottom : mapping_hom C B Y),
    p ∘ top = bottom ∘ i ->
    { e : mapping_hom C B X | e ∘ i = top /\ p ∘ e = bottom }.

Section Diagram.
  Context {C : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).

  Record ShapeModelDiagram := {
    model_at : Shape -> Ob;
    model_restrict : forall J K, ShapeMap J K -> Hom (model_at K) (model_at J);
    model_restrict_id : forall J, model_restrict J J (shape_id J) = mapping_id C (model_at J);
    model_restrict_comp : forall J K L (f : ShapeMap K L) (g : ShapeMap J K),
      model_restrict J L (shape_comp f g) = model_restrict J K g ∘ model_restrict K L f;
  }.

  Context (Z : ShapeModelDiagram).

  Definition maps_into_diagram (R : Ob) : ShapePresheaf.
  Proof.
    refine {| shape_value := fun J => Hom R (model_at Z J);
      shape_restrict := fun J K f x => model_restrict Z J K f ∘ x |}.
    - intros J x. cbn. rewrite model_restrict_id. apply mapping_comp_id_left.
    - intros J K L f g x. cbn. rewrite model_restrict_comp. symmetry. apply mapping_comp_assoc.
  Defined.

  Definition precompose_diagram_maps {R S : Ob} (a : Hom R S) :
    ShapePresheafMap (maps_into_diagram S) (maps_into_diagram R).
  Proof.
    refine (Build_ShapePresheafMap (maps_into_diagram S) (maps_into_diagram R)
      (fun J x => x ∘ a) _).
    intros. symmetry. apply mapping_comp_assoc.
  Defined.

  (* The limit of the proper-face restrictions, with its ordinary
     universal property expressed using cones of maps from any R. *)
  Record ShapeModelMatchingObject (J : Shape) := {
    model_matching_object : Ob;
    model_matching_face : forall K (f : ShapeMap K J), IsShapeFace f ->
      shape_degree K < shape_degree J -> Hom model_matching_object (model_at Z K);
    model_matching_cone : forall K L (f : ShapeMap K J) (g : ShapeMap L K)
      face_f lower_K face_fg lower_L, IsShapeFace g ->
      model_restrict Z L K g ∘ model_matching_face K f face_f lower_K =
        model_matching_face L (shape_comp f g) face_fg lower_L;
    model_matching_assemble : forall R,
      ShapeBoundary (maps_into_diagram R) J -> Hom R model_matching_object;
    model_matching_assemble_face : forall R (b : ShapeBoundary (maps_into_diagram R) J)
      K f face lower, model_matching_face K f face lower ∘ model_matching_assemble R b =
      boundary_value b K f face lower;
    model_matching_ext : forall R (x y : Hom R model_matching_object),
      (forall K f face lower, model_matching_face K f face lower ∘ x =
        model_matching_face K f face lower ∘ y) -> x = y;
  }.

  Arguments model_matching_object {_} _.
  Arguments model_matching_face {_} _ _ _ _ _.
  Arguments model_matching_assemble {_} _ {_} _.

  Local Definition restrictions_cone J : ShapeBoundary (maps_into_diagram (model_at Z J)) J.
  Proof.
    refine (Build_ShapeBoundary (maps_into_diagram (model_at Z J)) J
      (fun K f _ _ => model_restrict Z K J f) _).
    intros. cbn. symmetry. apply model_restrict_comp.
  Defined.

  Definition model_matching_map J (M : ShapeModelMatchingObject J) :
    Hom (model_at Z J) (model_matching_object M) :=
    model_matching_assemble M (restrictions_cone J).

  Lemma model_matching_map_face J (M : ShapeModelMatchingObject J) K f face lower :
    model_matching_face M K f face lower ∘ model_matching_map J M =
      model_restrict Z K J f.
  Proof. apply (model_matching_assemble_face J M _ (restrictions_cone J)). Qed.
End Diagram.

Arguments model_matching_object {_} _ {_} _.
Arguments model_matching_assemble {_} _ {_} _ {_} _.

Section Interval.
  Context {C : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).

  (* The tensor of R with Δ¹ and its maps induced by the simplicial
     endpoint inclusions and the map Δ¹ → Δ⁰. *)
  Record MappingInterval (R : Ob) := {
    interval_object : Ob;
    interval_start : Hom R interval_object;
    interval_end : Hom R interval_object;
    interval_collapse : Hom interval_object R;
    interval_collapse_start : interval_collapse ∘ interval_start = mapping_id C R;
    interval_collapse_end : interval_collapse ∘ interval_end = mapping_id C R;
  }.

  Arguments interval_object {_} _.
  Arguments interval_start {_} _.
  Arguments interval_end {_} _.
  Arguments interval_collapse {_} _.

  Context (Z : @ShapeModelDiagram C).

  Definition diagram_mapping_edges {R : Ob} (I : MappingInterval R) : ShapeEdgeDiagram.
  Proof.
    refine {| edge_vertices := maps_into_diagram Z R;
      edge_cells := maps_into_diagram Z (interval_object I);
      edge_source := precompose_diagram_maps Z (interval_start I);
      edge_target := precompose_diagram_maps Z (interval_end I);
      constant_edge := precompose_diagram_maps Z (interval_collapse I) |};
      intros J x; cbn; rewrite <- mapping_comp_assoc.
    - rewrite interval_collapse_start. apply mapping_comp_id_right.
    - rewrite interval_collapse_end. apply mapping_comp_id_right.
  Defined.

  Context {R₀ R : Ob} (I₀ : MappingInterval R₀) (I : MappingInterval R).
  Context (i : Hom R₀ R) (i_interval : Hom (interval_object I₀) (interval_object I)).
  Context (i_start : interval_start I ∘ i = i_interval ∘ interval_start I₀)
    (i_end : interval_end I ∘ i = i_interval ∘ interval_end I₀).

  Definition diagram_mapping_projection :
    ShapeEdgeProjection (diagram_mapping_edges I) (diagram_mapping_edges I₀).
  Proof.
    refine (Build_ShapeEdgeProjection (diagram_mapping_edges I) (diagram_mapping_edges I₀)
      (precompose_diagram_maps Z i) (precompose_diagram_maps Z i_interval) _ _);
      intros J e; cbn; rewrite <- !mapping_comp_assoc.
    - now rewrite i_start.
    - now rewrite i_end.
  Defined.

  (* R ⨿_{R₀} (R₀ ⊗ Δ¹) is the domain of the pushout product of
     i with Δ⁰ → Δ¹. *)
  Record StartHornPushout := {
    start_horn_object : Ob;
    horn_vertex : Hom R start_horn_object;
    horn_prescribed : Hom (interval_object I₀) start_horn_object;
    horn_overlap : horn_vertex ∘ i = horn_prescribed ∘ interval_start I₀;
    horn_assemble : forall X (v : Hom R X) (a : Hom (interval_object I₀) X),
      v ∘ i = a ∘ interval_start I₀ -> Hom start_horn_object X;
    horn_assemble_vertex : forall X v a same, horn_assemble X v a same ∘ horn_vertex = v;
    horn_assemble_prescribed : forall X v a same, horn_assemble X v a same ∘ horn_prescribed = a;
    horn_ext : forall X (a b : Hom start_horn_object X),
      a ∘ horn_vertex = b ∘ horn_vertex ->
      a ∘ horn_prescribed = b ∘ horn_prescribed -> a = b;
  }.

  Context (H : StartHornPushout).

  Local Arguments horn_assemble _ {_} _ _ _.
  Local Arguments horn_assemble_vertex _ {_} _ _ _.
  Local Arguments horn_assemble_prescribed _ {_} _ _ _.
  Local Arguments horn_ext _ {_} _ _ _ _.

  Definition start_horn_pushout_product : Hom (start_horn_object H) (interval_object I) :=
    horn_assemble H (interval_start I) i_interval i_start.

  Context (M : forall J, ShapeModelMatchingObject Z J).

  Local Abbreviation q := diagram_mapping_projection.
  Local Abbreviation k := start_horn_pushout_product.

  Section Square.
    Context J (v : Hom R (model_at Z J))
      (shell : RelativeMatchingCell (project_edges q) J).
    Context (source : relative_matching_agrees (relative_matching_source q J shell)
      (relative_matching_map (project_vertices q) J v)).

    Local Definition horn_top : Hom (start_horn_object H) (model_at Z J) :=
      horn_assemble H v (matching_cell_base shell) (eq_sym (proj1 source)).

    Local Definition horn_bottom : Hom (interval_object I) (model_matching_object Z (M J)) :=
      model_matching_assemble Z (M J) (matching_cell_faces shell).

    Let m := model_matching_map Z J (M J).

    Local Lemma horn_square : m ∘ horn_top = horn_bottom ∘ k.
    Proof.
      apply (horn_ext H).
      - unfold horn_top, start_horn_pushout_product. rewrite <- !mapping_comp_assoc, !horn_assemble_vertex.
        apply (model_matching_ext Z J (M J)). intros K f face lower.
        rewrite !mapping_comp_assoc. unfold m, horn_bottom.
        rewrite model_matching_map_face, model_matching_assemble_face.
        exact (eq_sym (proj2 source K f face lower)).
      - unfold horn_top, start_horn_pushout_product. rewrite <- !mapping_comp_assoc, !horn_assemble_prescribed.
        apply (model_matching_ext Z J (M J)). intros K f face lower.
        rewrite !mapping_comp_assoc. unfold m, horn_bottom.
        rewrite model_matching_map_face, model_matching_assemble_face.
        exact (eq_sym (matching_cell_over shell K f face lower)).
    Qed.

    Local Definition horn_edge (e : Hom (interval_object I) (model_at Z J))
      (top : e ∘ k = horn_top) (bottom : m ∘ e = horn_bottom) :
      { e' : shape_value (edge_cells (diagram_mapping_edges I)) J |
        map_shape_value (edge_source (diagram_mapping_edges I)) J e' = v /\
        relative_matching_agrees (relative_matching_map (project_edges q) J e') shell }.
    Proof.
      assert (precompose_vertex : e ∘ interval_start I = v).
      { rewrite <- (horn_assemble_vertex H (interval_start I) i_interval i_start).
        change (e ∘ (k ∘ horn_vertex H) = v).
        rewrite mapping_comp_assoc, top. apply horn_assemble_vertex. }
      assert (precompose_prescribed : e ∘ i_interval = matching_cell_base shell).
      { rewrite <- (horn_assemble_prescribed H (interval_start I) i_interval i_start) at 1.
        change (e ∘ (k ∘ horn_prescribed H) = matching_cell_base shell).
        rewrite mapping_comp_assoc, top. apply horn_assemble_prescribed. }
      exists e. split; [exact precompose_vertex | split; [exact precompose_prescribed |]].
      intros K f face lower. change (model_restrict Z K J f ∘ e =
        boundary_value (matching_cell_faces shell) K f face lower).
      rewrite <- (model_matching_map_face Z J (M J) K f face lower).
      unfold m in bottom. rewrite <- mapping_comp_assoc, bottom. apply model_matching_assemble_face.
    Defined.
  End Square.

  (* The left map is a trivial cofibration by the simplicial
     pushout-product axiom. The right map is the given matching
     fibration. Its ordinary right lifting property gives the filler for
     each individual horn. *)
  Theorem relative_matching_start_horn_exists
    (matching_lifts : forall J, MappingRightLiftingProperty k (model_matching_map Z J (M J))) :
    forall J v (shell : RelativeMatchingCell (project_edges q) J),
      relative_matching_agrees (relative_matching_source q J shell)
        (relative_matching_map (project_vertices q) J v) ->
      exists e : shape_value (edge_cells (diagram_mapping_edges I)) J,
        map_shape_value (edge_source (diagram_mapping_edges I)) J e = v /\
        relative_matching_agrees (relative_matching_map (project_edges q) J e) shell.
  Proof.
    intros J v shell source.
    destruct (matching_lifts J (horn_top J v shell source) (horn_bottom J shell)
      (horn_square J v shell source)) as [e [top bottom]].
    destruct (horn_edge J v shell source e top bottom) as [edge lifts].
    now exists edge.
  Qed.

  (* A fibration with a chosen filler for these squares gives the
     Type-valued operation used by the strict-section construction. *)
  Theorem relative_matching_start_horn_from_pushout_product
    (matching_lifts : forall J, MappingRightLiftingOperation k (model_matching_map Z J (M J))) :
    RelativeMatchingStartHorn q.
  Proof.
    intros J v shell source.
    destruct (matching_lifts J (horn_top J v shell source) (horn_bottom J shell)
      (horn_square J v shell source)) as [e [top bottom]].
    exact (horn_edge J v shell source e top bottom).
  Defined.
  (* Indefinite description can choose one filler in each hom-set.
     Keeping it explicit also permits models that provide their own
     operation without a global choice axiom. *)
  Context (choose_edge : forall J (P : Hom (interval_object I) (model_at Z J) -> Prop),
    (exists e, P e) -> { e | P e }).

  Theorem relative_matching_start_horn_from_matching_fibration
    (matching_lifts : forall J, MappingRightLiftingProperty k (model_matching_map Z J (M J))) :
    RelativeMatchingStartHorn q.
  Proof.
    intros J v shell source.
    apply (choose_edge J).
    exact (relative_matching_start_horn_exists matching_lifts J v shell source).
  Defined.

  Corollary shape_matching_paths_from_matching_fibration
    (matching_lifts : forall J, MappingRightLiftingProperty k (model_matching_map Z J (M J)))
    {D : ShapePresheaf} (d : ShapePresheafMap D (edge_vertices (diagram_mapping_edges I₀)))
    (vertex_sets : ShapeValuesAreSets (edge_vertices (diagram_mapping_edges I₀)))
    (edge_sets : ShapeValuesAreSets (edge_cells (diagram_mapping_edges I₀)))
    (datum_sets : ShapeValuesAreSets D) :
    ShapeMatchingPaths (fixed_datum_base q d vertex_sets).
  Proof.
    exact (shape_matching_paths_from_relative_start_horn q d vertex_sets edge_sets datum_sets
      (relative_matching_start_horn_from_matching_fibration matching_lifts)).
  Defined.
End Interval.
