(* The start-horn part of SM7 with a prescribed datum (theorem-r-proof.md, Lemma 2.3).
   This file uses vertices and edges of the mapping complexes. *)
From CaTTExp.Soundness Require Import Shapes ShapeReedy ShapeEZ ShapeSections ShapeMatchingPaths.

Definition ShapeValuesAreSets (P : ShapePresheaf) : Prop :=
  forall J (x y : shape_value P J) (e e' : x = y), e = e'.

Definition compose_shape_presheaf_maps {P Q R} (g : ShapePresheafMap Q R)
  (f : ShapePresheafMap P Q) : ShapePresheafMap P R.
Proof.
  refine {| map_shape_value := fun J x => map_shape_value g J (map_shape_value f J x) |}.
  intros. now rewrite !map_shape_restrict.
Defined.

Local Definition map_shape_boundary {P Q} (p : ShapePresheafMap P Q)
  {J} (boundary : ShapeBoundary P J) : ShapeBoundary Q J.
Proof.
  refine {| boundary_value := fun K f face lower =>
    map_shape_value p K (boundary_value boundary K f face lower) |}.
  intros. rewrite <- map_shape_restrict. f_equal. now apply boundary_restrict.
Defined.

Record RelativeMatchingCell {P Q} (p : ShapePresheafMap Q P) J := {
  matching_cell_base : shape_value P J;
  matching_cell_faces : ShapeBoundary Q J;
  matching_cell_over : forall K f face lower,
    map_shape_value p K (boundary_value matching_cell_faces K f face lower) =
    shape_restrict P f matching_cell_base;
}.

Arguments matching_cell_base {_ _ _ _} _.
Arguments matching_cell_faces {_ _ _ _} _.
Arguments matching_cell_over {_ _ _ _} _ _ _ _ _.

(* Equality in the relative shell is expressed by its base and each of
   its face values. The compatibility proofs play no role in the lift. *)
Definition relative_matching_agrees {P Q} {p : ShapePresheafMap Q P} {J}
  (left right : RelativeMatchingCell p J) : Prop :=
  matching_cell_base left = matching_cell_base right /\
  forall K f face lower,
    boundary_value (matching_cell_faces left) K f face lower =
    boundary_value (matching_cell_faces right) K f face lower.

Definition relative_matching_map {P Q} (p : ShapePresheafMap Q P) J
  (x : shape_value Q J) : RelativeMatchingCell p J.
Proof.
  unshelve refine {| matching_cell_base := map_shape_value p J x; matching_cell_faces := _ |}.
  - refine {| boundary_value := fun _ f _ _ => shape_restrict Q f x |}.
    intros. symmetry. apply shape_restrict_comp.
  - intros. apply map_shape_restrict.
Defined.

Record ShapeEdgeDiagram := {
  edge_vertices : ShapePresheaf;
  edge_cells : ShapePresheaf;
  edge_source : ShapePresheafMap edge_cells edge_vertices;
  edge_target : ShapePresheafMap edge_cells edge_vertices;
  constant_edge : ShapePresheafMap edge_vertices edge_cells;
  constant_edge_source : forall J x, map_shape_value edge_source J
    (map_shape_value constant_edge J x) = x;
  constant_edge_target : forall J x, map_shape_value edge_target J
    (map_shape_value constant_edge J x) = x;
}.

Record ShapeEdgeProjection (E B : ShapeEdgeDiagram) := {
  project_vertices : ShapePresheafMap (edge_vertices E) (edge_vertices B);
  project_edges : ShapePresheafMap (edge_cells E) (edge_cells B);
  project_source : forall J e,
    map_shape_value project_vertices J (map_shape_value (edge_source E) J e) =
    map_shape_value (edge_source B) J (map_shape_value project_edges J e);
  project_target : forall J e,
    map_shape_value project_vertices J (map_shape_value (edge_target E) J e) =
    map_shape_value (edge_target B) J (map_shape_value project_edges J e);
}.

Arguments project_vertices {_ _} _.
Arguments project_edges {_ _} _.
Arguments project_source {_ _} _ _ _.
Arguments project_target {_ _} _ _ _.

Definition relative_matching_source {E B} (p : ShapeEdgeProjection E B) J
  (shell : RelativeMatchingCell (project_edges p) J) :
  RelativeMatchingCell (project_vertices p) J.
Proof.
  refine {| matching_cell_base := map_shape_value (edge_source B) J (matching_cell_base shell);
    matching_cell_faces := map_shape_boundary (edge_source E) (matching_cell_faces shell) |}.
  intros K f face lower. cbn [map_shape_boundary boundary_value].
  rewrite project_source, matching_cell_over. apply map_shape_restrict.
Defined.

(* The chosen lift of a start horn for the relative matching map of E → B.
   In the mapping-space application B is the diagram of the prescribed
   parts of maps and the bottom edge is allowed to vary in B. *)
Definition RelativeMatchingStartHorn {E B} (p : ShapeEdgeProjection E B) : Type :=
  forall J (v : shape_value (edge_vertices E) J)
    (shell : RelativeMatchingCell (project_edges p) J),
    relative_matching_agrees (relative_matching_source p J shell)
      (relative_matching_map (project_vertices p) J v) ->
    { e : shape_value (edge_cells E) J |
      map_shape_value (edge_source E) J e = v /\
      relative_matching_agrees (relative_matching_map (project_edges p) J e) shell }.

Section Pullback.
  Context {D B E : ShapePresheaf} (d : ShapePresheafMap D B) (p : ShapePresheafMap E B).

  Record ShapePullbackValue J := {
    pullback_datum : shape_value D J;
    pullback_value : shape_value E J;
    pullback_over : map_shape_value p J pullback_value = map_shape_value d J pullback_datum;
  }.

  Local Arguments pullback_datum {_} _.
  Local Arguments pullback_value {_} _.
  Local Arguments pullback_over {_} _.

  Context (sets : ShapeValuesAreSets B).

  Lemma shape_pullback_ext J (x y : ShapePullbackValue J) :
    pullback_datum x = pullback_datum y -> pullback_value x = pullback_value y -> x = y.
  Proof.
    destruct x, y. cbn. intros -> ->. f_equal. apply sets.
  Qed.

  Local Definition restrict_pullback J K (f : ShapeMap J K)
    (v : ShapePullbackValue K) : ShapePullbackValue J.
  Proof.
    refine {| pullback_datum := shape_restrict D f (pullback_datum v);
      pullback_value := shape_restrict E f (pullback_value v) |}.
    now rewrite !map_shape_restrict, (pullback_over v).
  Defined.

  Definition shape_pullback : ShapePresheaf.
  Proof.
    refine {| shape_value := ShapePullbackValue; shape_restrict := restrict_pullback |}.
    - intros. apply shape_pullback_ext; cbn; apply shape_restrict_id.
    - intros. apply shape_pullback_ext; cbn; apply shape_restrict_comp.
  Defined.

  Definition pullback_datum_map : ShapePresheafMap shape_pullback D :=
    Build_ShapePresheafMap shape_pullback D (fun J v => pullback_datum v)
      (fun _ _ _ _ => eq_refl).

  Definition pullback_value_map : ShapePresheafMap shape_pullback E :=
    Build_ShapePresheafMap shape_pullback E (fun J v => pullback_value v)
      (fun _ _ _ _ => eq_refl).
End Pullback.

Arguments pullback_datum {_ _ _ _ _ _} _.
Arguments pullback_value {_ _ _ _ _ _} _.
Arguments pullback_over {_ _ _ _ _ _} _.

Section FixedDatum.
  Context {E B : ShapeEdgeDiagram} (p : ShapeEdgeProjection E B) {D : ShapePresheaf}
    (d : ShapePresheafMap D (edge_vertices B)).
  Context (vertex_sets : ShapeValuesAreSets (edge_vertices B))
    (edge_sets : ShapeValuesAreSets (edge_cells B)) (datum_sets : ShapeValuesAreSets D).

  Definition fixed_datum_vertices := shape_pullback d (project_vertices p) vertex_sets.
  Definition fixed_datum_base := pullback_datum_map d (project_vertices p) vertex_sets.
  Local Definition datum_edge := compose_shape_presheaf_maps (constant_edge B) d.
  Definition fixed_datum_edges := shape_pullback datum_edge (project_edges p) edge_sets.

  Local Definition fixed_datum_end (end_E : ShapePresheafMap (edge_cells E) (edge_vertices E))
    (end_B : ShapePresheafMap (edge_cells B) (edge_vertices B))
    (preserves_end : forall J e, map_shape_value (project_vertices p) J (map_shape_value end_E J e) =
       map_shape_value end_B J (map_shape_value (project_edges p) J e))
    (end_constant : forall J b,
       map_shape_value end_B J (map_shape_value (constant_edge B) J b) = b)
    J (e : shape_value fixed_datum_edges J) : shape_value fixed_datum_vertices J.
  Proof.
    refine {| pullback_datum := pullback_datum e;
      pullback_value := map_shape_value end_E J (pullback_value e) |}.
    rewrite preserves_end, (pullback_over e). apply end_constant.
  Defined.

  Definition fixed_datum_endpoint_pairs := shape_pullback fixed_datum_base fixed_datum_base datum_sets.

  Definition fixed_datum_endpoints : ShapePresheafMap fixed_datum_edges fixed_datum_endpoint_pairs.
  Proof.
    pose (source := fixed_datum_end (edge_source E) (edge_source B) (project_source p)
      (constant_edge_source B)).
    pose (target := fixed_datum_end (edge_target E) (edge_target B) (project_target p)
      (constant_edge_target B)).
    refine (Build_ShapePresheafMap fixed_datum_edges fixed_datum_endpoint_pairs (fun J e =>
      Build_ShapePullbackValue fixed_datum_base fixed_datum_base J (source J e) (target J e)
        eq_refl) _).
    intros. apply (shape_pullback_ext _ _ datum_sets);
      apply (shape_pullback_ext _ _ vertex_sets); try reflexivity;
      cbn [source target fixed_datum_end restrict_pullback pullback_value]; apply map_shape_restrict.
  Defined.

  Local Definition forget_datum_endpoints :
    ShapePresheafMap fixed_datum_endpoint_pairs (shape_endpoint_pairs fixed_datum_vertices) :=
    Build_ShapePresheafMap fixed_datum_endpoint_pairs (shape_endpoint_pairs fixed_datum_vertices)
      (fun _ ends => (pullback_datum ends, pullback_value ends))
      (fun _ _ _ _ => eq_refl).

  Local Definition as_section_endpoints :=
    compose_shape_presheaf_maps forget_datum_endpoints fixed_datum_endpoints.

  Local Definition fixed_datum_shell J (v : shape_value fixed_datum_vertices J)
    (b : ShapeBoundary fixed_datum_edges J)
    (source : forall K f face lower,
      fst (map_shape_value as_section_endpoints K (boundary_value b K f face lower)) =
      shape_restrict fixed_datum_vertices f v) :
    RelativeMatchingCell (project_edges p) J.
  Proof.
    pose (forget := pullback_value_map datum_edge (project_edges p) edge_sets).
    refine {| matching_cell_base := map_shape_value datum_edge J (pullback_datum v);
      matching_cell_faces := map_shape_boundary forget b |}.
    intros K f face lower.
    pose proof (f_equal (@pullback_datum _ _ _ d (project_vertices p) K)
      (source K f face lower)) as same_datum.
    change (pullback_datum (boundary_value b K f face lower) =
      shape_restrict D f (pullback_datum v)) in same_datum.
    change (map_shape_value (project_edges p) K (pullback_value (boundary_value b K f face lower)) =
      shape_restrict (edge_cells B) f (map_shape_value datum_edge J (pullback_datum v))).
    now rewrite (pullback_over (boundary_value b K f face lower)), same_datum, map_shape_restrict.
  Defined.

  Theorem shape_matching_paths_from_relative_start_horn :
    RelativeMatchingStartHorn p -> ShapeMatchingPaths fixed_datum_base.
  Proof.
    intros lift.
    refine {| matching_path_space := fixed_datum_edges; matching_path_ends := as_section_endpoints |}.
    - intros J edge. unfold shape_endpoints_same_fiber.
      exact (eq_sym (pullback_over (map_shape_value fixed_datum_endpoints J edge))).
    - intros J v b source.
      pose (shell := fixed_datum_shell J v b source).
      assert (source_over : map_shape_value (edge_source B) J (matching_cell_base shell) =
          map_shape_value (project_vertices p) J (pullback_value v)).
      { change (map_shape_value (edge_source B) J
          (map_shape_value (constant_edge B) J (map_shape_value d J (pullback_datum v))) =
          map_shape_value (project_vertices p) J (pullback_value v)).
        now rewrite constant_edge_source, (pullback_over v). }
      assert (source_faces : forall K f face lower,
        map_shape_value (edge_source E) K
          (boundary_value (matching_cell_faces shell) K f face lower) =
        shape_restrict (edge_vertices E) f (pullback_value v)).
      { intros K f face lower. exact (f_equal (@pullback_value _ _ _ d (project_vertices p) K)
          (source K f face lower)). }
      destruct (lift J (pullback_value v) shell (conj source_over source_faces)) as [e [start [over faces]]].
      exists (Build_ShapePullbackValue _ _ J (pullback_datum v) e over). split.
      + apply (shape_pullback_ext _ _ vertex_sets); [reflexivity | exact start].
      + intros K f face lower. apply (shape_pullback_ext _ _ edge_sets).
        * symmetry. exact (f_equal (@pullback_datum _ _ _ d (project_vertices p) K)
            (source K f face lower)).
        * exact (faces K f face lower).
  Defined.
End FixedDatum.
