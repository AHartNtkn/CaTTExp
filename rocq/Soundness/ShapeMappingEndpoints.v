(* Fixed endpoints are represented by the pushout product of the
   prescribed inclusion with ∂Δ¹ → Δ¹. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeMatchingPaths
  ShapeRelativeMatching ShapeMappingHorn.

Local Infix "∘" := mapping_comp (at level 40, left associativity).

(* Reindex a path lift along an isomorphism of the vertex diagrams.
   The new base forgets conditions that are already forced on endpoints. *)
Section TransportPaths.
  Context {P P' Q Q' : ShapePresheaf} (p : ShapePresheafMap Q P) (p' : ShapePresheafMap Q' P').
  Context (to : ShapePresheafMap Q Q') (from : ShapePresheafMap Q' Q) (base : ShapePresheafMap P' P).
  Context (from_to : forall J x, map_shape_value from J (map_shape_value to J x) = x)
    (to_from : forall J x, map_shape_value to J (map_shape_value from J x) = x).
  Context (over : forall J x, map_shape_value p J (map_shape_value from J x) =
      map_shape_value base J (map_shape_value p' J x)).
  Context (paths : ShapeMatchingPaths p').

  Local Definition translate_path_ends :
    ShapePresheafMap (matching_path_space paths) (shape_endpoint_pairs Q).
  Proof.
    refine (Build_ShapePresheafMap (matching_path_space paths) (shape_endpoint_pairs Q)
      (fun J e => let ends := map_shape_value (matching_path_ends paths) J e in
        (map_shape_value from J (fst ends), map_shape_value from J (snd ends))) _).
    intros J K f e. rewrite map_shape_restrict.
    destruct (map_shape_value (matching_path_ends paths) K e). cbn.
    now rewrite !map_shape_restrict.
  Defined.

  Local Definition transport_matching_paths : ShapeMatchingPaths p.
  Proof.
    refine {| matching_path_space := matching_path_space paths;
      matching_path_ends := translate_path_ends |}.
    - intros J edge. unfold shape_endpoints_same_fiber. cbn [translate_path_ends map_shape_value fst snd].
      rewrite !over. f_equal. exact (matching_path_same_fiber paths J edge).
    - intros J start boundary source.
      assert (source' : forall K f face lower,
        fst (map_shape_value (matching_path_ends paths) K (boundary_value boundary K f face lower)) =
        shape_restrict Q' f (map_shape_value to J start)).
      { intros K f face lower. pose proof (f_equal (map_shape_value to K) (source K f face lower)) as same.
        cbn [translate_path_ends map_shape_value fst snd] in same.
        now rewrite to_from, map_shape_restrict in same. }
      destruct (lift_matching_path paths J (map_shape_value to J start) boundary source')
        as [edge [starts restricts]].
      exists edge. split; [| exact restricts].
      cbn [translate_path_ends map_shape_value fst snd]. now rewrite starts, from_to.
  Defined.
End TransportPaths.

Section EndpointPushout.
  Context {C : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).

  Context {A R : Ob} (I₀ : MappingInterval A) (I : MappingInterval R).
  Context (i : Hom A R) (i_interval : Hom (interval_object A I₀) (interval_object R I)).
  Context (i_start : interval_start R I ∘ i = i_interval ∘ interval_start A I₀)
    (i_end : interval_end R I ∘ i = i_interval ∘ interval_end A I₀).

  (* (A ⊗ Δ¹) ⨿_{A ⨿ A} (R ⨿ R). *)
  Record EndpointPushout := {
    endpoint_object : Ob;
    endpoint_prescribed : Hom (interval_object A I₀) endpoint_object;
    endpoint_start : Hom R endpoint_object;
    endpoint_end : Hom R endpoint_object;
    endpoint_overlap_start : endpoint_start ∘ i = endpoint_prescribed ∘ interval_start A I₀;
    endpoint_overlap_end : endpoint_end ∘ i = endpoint_prescribed ∘ interval_end A I₀;
    endpoint_assemble : forall X (a : Hom (interval_object A I₀) X) (s t : Hom R X),
      s ∘ i = a ∘ interval_start A I₀ -> t ∘ i = a ∘ interval_end A I₀ -> Hom endpoint_object X;
    endpoint_assemble_prescribed : forall X a s t hs ht,
      endpoint_assemble X a s t hs ht ∘ endpoint_prescribed = a;
    endpoint_assemble_start : forall X a s t hs ht,
      endpoint_assemble X a s t hs ht ∘ endpoint_start = s;
    endpoint_assemble_end : forall X a s t hs ht,
      endpoint_assemble X a s t hs ht ∘ endpoint_end = t;
    endpoint_ext : forall X (a b : Hom endpoint_object X),
      a ∘ endpoint_prescribed = b ∘ endpoint_prescribed ->
      a ∘ endpoint_start = b ∘ endpoint_start ->
      a ∘ endpoint_end = b ∘ endpoint_end -> a = b;
  }.

  Context (H : EndpointPushout).
  Local Arguments endpoint_assemble _ {_} _ _ _ _ _.
  Local Arguments endpoint_ext _ {_} _ _ _ _ _.

  Definition endpoint_pushout_product : Hom (endpoint_object H) (interval_object R I) :=
    endpoint_assemble H i_interval (interval_start R I) (interval_end R I) i_start i_end.

  Local Lemma endpoint_product_prescribed :
    endpoint_pushout_product ∘ endpoint_prescribed H = i_interval.
  Proof. apply endpoint_assemble_prescribed. Qed.

  Local Lemma endpoint_product_start :
    endpoint_pushout_product ∘ endpoint_start H = interval_start R I.
  Proof. apply endpoint_assemble_start. Qed.

  Local Lemma endpoint_product_end :
    endpoint_pushout_product ∘ endpoint_end H = interval_end R I.
  Proof. apply endpoint_assemble_end. Qed.

  Context (Z : @ShapeModelDiagram C) {D : ShapePresheaf}
    (d : ShapePresheafMap D (maps_into_diagram Z A))
    (vertex_sets : ShapeValuesAreSets (maps_into_diagram Z A))
    (edge_sets : ShapeValuesAreSets (maps_into_diagram Z (interval_object A I₀)))
    (datum_sets : ShapeValuesAreSets D).

  Local Abbreviation q := (diagram_mapping_projection Z I₀ I i i_interval i_start i_end).
  Local Abbreviation Vertices := (fixed_datum_vertices q d vertex_sets).
  Local Abbreviation Edges := (fixed_datum_edges q d edge_sets).
  Local Abbreviation Pairs := (fixed_datum_endpoint_pairs q d vertex_sets datum_sets).
  Local Abbreviation endpoints := (fixed_datum_endpoints q d vertex_sets edge_sets datum_sets).

  Local Definition prescribed_path J (x : shape_value D J) : Hom (interval_object A I₀) (model_at Z J) :=
    map_shape_value d J x ∘ interval_collapse A I₀.

  Local Definition endpoint_map J (p : shape_value Pairs J) : Hom (endpoint_object H) (model_at Z J).
  Proof.
    refine (endpoint_assemble H (prescribed_path J (pullback_datum (pullback_datum p)))
      (pullback_value (pullback_datum p)) (pullback_value (pullback_value p)) _ _).
    - pose proof (pullback_over (pullback_datum p)) as primal.
      change (pullback_value (pullback_datum p) ∘ i = map_shape_value d J (pullback_datum (pullback_datum p))) in primal.
      unfold prescribed_path. rewrite <- mapping_comp_assoc, interval_collapse_start, mapping_comp_id_right.
      exact primal.
    - pose proof (pullback_over (pullback_value p)) as primal.
      pose proof (pullback_over p) as same.
      change (pullback_datum (pullback_value p) = pullback_datum (pullback_datum p)) in same.
      change (pullback_value (pullback_value p) ∘ i = map_shape_value d J (pullback_datum (pullback_value p))) in primal.
      unfold prescribed_path. rewrite <- mapping_comp_assoc, interval_collapse_end, mapping_comp_id_right.
      now rewrite <- same.
  Defined.

  Definition endpoint_datum : ShapePresheafMap Pairs (maps_into_diagram Z (endpoint_object H)).
  Proof.
    refine (Build_ShapePresheafMap Pairs (maps_into_diagram Z (endpoint_object H)) endpoint_map _).
    intros J K f p. apply (endpoint_ext H).
    - change (endpoint_map J (shape_restrict Pairs f p) ∘ endpoint_prescribed H =
        (model_restrict Z J K f ∘ endpoint_map K p) ∘ endpoint_prescribed H).
      rewrite <- mapping_comp_assoc. unfold endpoint_map.
      rewrite !endpoint_assemble_prescribed. unfold prescribed_path.
      change (map_shape_value d J (shape_restrict D f (pullback_datum (pullback_datum p))) ∘ interval_collapse A I₀ =
        model_restrict Z J K f ∘ (map_shape_value d K (pullback_datum (pullback_datum p)) ∘ interval_collapse A I₀)).
      rewrite mapping_comp_assoc, map_shape_restrict. reflexivity.
    - change (endpoint_map J (shape_restrict Pairs f p) ∘ endpoint_start H =
        (model_restrict Z J K f ∘ endpoint_map K p) ∘ endpoint_start H).
      rewrite <- mapping_comp_assoc. unfold endpoint_map.
      now rewrite !endpoint_assemble_start.
    - change (endpoint_map J (shape_restrict Pairs f p) ∘ endpoint_end H =
        (model_restrict Z J K f ∘ endpoint_map K p) ∘ endpoint_end H).
      rewrite <- mapping_comp_assoc. unfold endpoint_map.
      now rewrite !endpoint_assemble_end.
  Defined.

  Definition endpoint_test_map :=
    precompose_diagram_maps Z endpoint_pushout_product.

  Context (endpoint_sets : ShapeValuesAreSets (maps_into_diagram Z (endpoint_object H))).
  Local Abbreviation EndpointFiber := (shape_pullback endpoint_datum endpoint_test_map endpoint_sets).

  Local Definition realize_endpoints J (e : shape_value Edges J) : shape_value EndpointFiber J.
  Proof.
    refine {| pullback_datum := map_shape_value endpoints J e; pullback_value := pullback_value e |}.
    change (pullback_value e ∘ endpoint_pushout_product =
      endpoint_map J (map_shape_value endpoints J e)).
    apply (endpoint_ext H); rewrite <- mapping_comp_assoc; unfold endpoint_map.
    - rewrite endpoint_product_prescribed, endpoint_assemble_prescribed.
      exact (pullback_over e).
    - rewrite endpoint_product_start, endpoint_assemble_start. reflexivity.
    - rewrite endpoint_product_end, endpoint_assemble_end. reflexivity.
  Defined.

  Definition realize_endpoint_fiber : ShapePresheafMap Edges EndpointFiber.
  Proof.
    refine (Build_ShapePresheafMap Edges EndpointFiber realize_endpoints _).
    intros. apply (shape_pullback_ext _ _ endpoint_sets).
    - apply (map_shape_restrict _ _ endpoints).
    - reflexivity.
  Defined.

  Local Lemma on_piece {X} (u v : Hom (endpoint_object H) X) (h : u = v) {S}
    (piece : Hom S (endpoint_object H)) : u ∘ piece = v ∘ piece.
  Proof. now rewrite h. Qed.

  Local Definition forget_endpoints J (e : shape_value EndpointFiber J) : shape_value Edges J.
  Proof.
    pose (p := pullback_datum e).
    refine {| pullback_datum := pullback_datum (pullback_datum p); pullback_value := pullback_value e |}.
    pose proof (pullback_over e) as over.
    change (pullback_value e ∘ endpoint_pushout_product = endpoint_map J p) in over.
    pose proof (on_piece _ _ over (endpoint_prescribed H)) as prescribed.
    rewrite <- mapping_comp_assoc, endpoint_product_prescribed in prescribed.
    unfold endpoint_map in prescribed. rewrite endpoint_assemble_prescribed in prescribed.
    exact prescribed.
  Defined.

  Local Lemma forget_realize_endpoints J e : forget_endpoints J (realize_endpoints J e) = e.
  Proof. apply (shape_pullback_ext _ _ edge_sets); reflexivity. Qed.

  Local Lemma realize_forget_endpoints J e : realize_endpoints J (forget_endpoints J e) = e.
  Proof.
    apply (shape_pullback_ext _ _ endpoint_sets); [| reflexivity].
    change (map_shape_value endpoints J (forget_endpoints J e) = pullback_datum e).
    apply (shape_pullback_ext _ _ datum_sets); apply (shape_pullback_ext _ _ vertex_sets).
    - reflexivity.
    - pose proof (pullback_over e) as over.
      change (pullback_value e ∘ endpoint_pushout_product = endpoint_map J (pullback_datum e)) in over.
      pose proof (on_piece _ _ over (endpoint_start H)) as start.
      rewrite <- mapping_comp_assoc, endpoint_product_start in start.
      unfold endpoint_map in start. rewrite endpoint_assemble_start in start.
      exact start.
    - exact (eq_sym (pullback_over (pullback_datum e))).
    - pose proof (pullback_over e) as over.
      change (pullback_value e ∘ endpoint_pushout_product = endpoint_map J (pullback_datum e)) in over.
      pose proof (on_piece _ _ over (endpoint_end H)) as finish.
      rewrite <- mapping_comp_assoc, endpoint_product_end in finish.
      unfold endpoint_map in finish. rewrite endpoint_assemble_end in finish.
      exact finish.
  Qed.

  Definition forget_endpoint_fiber : ShapePresheafMap EndpointFiber Edges.
  Proof.
    refine (Build_ShapePresheafMap EndpointFiber Edges forget_endpoints _).
    intros J K f e.
    pose proof (map_shape_restrict _ _ realize_endpoint_fiber J K f (forget_endpoints K e)) as natural.
    change (realize_endpoints J (shape_restrict Edges f (forget_endpoints K e)) =
      shape_restrict EndpointFiber f (realize_endpoints K (forget_endpoints K e))) in natural.
    rewrite realize_forget_endpoints in natural.
    apply (f_equal (forget_endpoints J)) in natural.
    rewrite forget_realize_endpoints in natural.
    exact (eq_sym natural).
  Defined.

  Theorem endpoint_fiber_paths_identified :
    (forall J e, map_shape_value forget_endpoint_fiber J (map_shape_value realize_endpoint_fiber J e) = e) /\
    (forall J e, map_shape_value realize_endpoint_fiber J (map_shape_value forget_endpoint_fiber J e) = e) /\
    (forall J e,
      pullback_datum (map_shape_value realize_endpoint_fiber J e) = map_shape_value endpoints J e).
  Proof.
    split; [exact forget_realize_endpoints | split; [exact realize_forget_endpoints | reflexivity]].
  Qed.
  Local Definition forget_fiber_pair : ShapePresheafMap Pairs (shape_endpoint_pairs Vertices) :=
    Build_ShapePresheafMap Pairs (shape_endpoint_pairs Vertices)
      (fun _ p => (pullback_datum p, pullback_value p)) (fun _ _ _ _ => eq_refl).

  (* The next relative start horn can use the same model fibration and
     start-horn proof with the endpoint pushout product in place of i. *)
  Theorem advance_mapping_path_layer
    (horn : RelativeMatchingStartHorn q)
    (next : ShapeMatchingPaths (pullback_datum_map endpoint_datum endpoint_test_map endpoint_sets)) :
    ShapeMatchingPaths (matching_path_ends
      (shape_matching_paths_from_relative_start_horn q d vertex_sets edge_sets datum_sets horn)).
  Proof.
    refine (transport_matching_paths _ _ realize_endpoint_fiber forget_endpoint_fiber forget_fiber_pair
      forget_realize_endpoints realize_forget_endpoints _ next).
    intros J e. cbn [pullback_datum_map map_shape_value].
    change (map_shape_value forget_fiber_pair J (map_shape_value endpoints J (forget_endpoints J e)) =
      map_shape_value forget_fiber_pair J (pullback_datum e)).
    f_equal.
    exact (f_equal (@pullback_datum _ _ _ endpoint_datum endpoint_test_map J) (realize_forget_endpoints J e)).
  Defined.

  Section NextHorn.
    Context (I₀' : MappingInterval (endpoint_object H))
      (I' : MappingInterval (interval_object R I)).
    Context (i' : Hom (interval_object (endpoint_object H) I₀')
      (interval_object (interval_object R I) I')).
    Context (i'_start : interval_start (interval_object R I) I' ∘ endpoint_pushout_product =
        i' ∘ interval_start (endpoint_object H) I₀')
      (i'_end : interval_end (interval_object R I) I' ∘ endpoint_pushout_product =
        i' ∘ interval_end (endpoint_object H) I₀').
    Context (H' : StartHornPushout I₀' endpoint_pushout_product)
      (M : forall J, ShapeModelMatchingObject Z J).
    Local Abbreviation k' := (start_horn_pushout_product I₀' I' endpoint_pushout_product i' i'_start H').

    Corollary higher_mapping_paths_from_matching_fibration
      (horn : RelativeMatchingStartHorn q)
      (matching_lifts : forall J, MappingRightLiftingProperty k' (model_matching_map Z J (M J)))
      (choose_edge : forall J (P : Hom (interval_object (interval_object R I) I') (model_at Z J) -> Prop),
        (exists e, P e) -> { e | P e })
      (next_edge_sets : ShapeValuesAreSets (maps_into_diagram Z (interval_object (endpoint_object H) I₀')))
      (pair_sets : ShapeValuesAreSets Pairs) :
      ShapeMatchingPaths (matching_path_ends
        (shape_matching_paths_from_relative_start_horn q d vertex_sets edge_sets datum_sets horn)).
    Proof.
      apply (advance_mapping_path_layer horn).
      exact (shape_matching_paths_from_matching_fibration Z I₀' I' endpoint_pushout_product i'
        i'_start i'_end H' M choose_edge matching_lifts endpoint_datum endpoint_sets next_edge_sets pair_sets).
    Defined.
  End NextHorn.
End EndpointPushout.
