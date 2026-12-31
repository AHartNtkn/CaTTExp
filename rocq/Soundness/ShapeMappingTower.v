(* Assemble the matching-path tower by repeating the endpoint pushout. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeMatchingPaths
  ShapeRelativeMatching ShapeMappingHorn ShapeMappingEndpoints ShapeSelectedPaths.

Local Infix "∘" := mapping_comp (at level 40, left associativity).

Local Definition identity_shape_map (Q : ShapePresheaf) : ShapePresheafMap Q Q :=
  Build_ShapePresheafMap Q Q (fun _ x => x) (fun _ _ _ _ => eq_refl).

Local Definition map_endpoint_pairs {Q Q'} (f : ShapePresheafMap Q Q') :
  ShapePresheafMap (shape_endpoint_pairs Q) (shape_endpoint_pairs Q').
Proof.
  refine (Build_ShapePresheafMap (shape_endpoint_pairs Q) (shape_endpoint_pairs Q') (fun J e =>
    (map_shape_value f J (fst e), map_shape_value f J (snd e))) _).
  intros J K g [x y]. cbn. now rewrite !map_shape_restrict.
Defined.

(* A change of presentation may represent the valid part of the base
   by a smaller presheaf. On vertices it is an isomorphism. *)
Record ShapeFiberTransport {P P' Q Q'} (p : ShapePresheafMap Q P) (p' : ShapePresheafMap Q' P')
  (valid : forall J, shape_value P J -> Prop) (valid' : forall J, shape_value P' J -> Prop) := {
  fiber_to : ShapePresheafMap Q Q';
  fiber_from : ShapePresheafMap Q' Q;
  fiber_from_to : forall J x, map_shape_value fiber_from J (map_shape_value fiber_to J x) = x;
  fiber_to_from : forall J x, map_shape_value fiber_to J (map_shape_value fiber_from J x) = x;
  fiber_base : ShapePresheafMap P' P;
  fiber_base_injective : forall J x y, map_shape_value fiber_base J x = map_shape_value fiber_base J y -> x = y;
  fiber_base_covers : forall J x, valid J x -> { y : shape_value P' J |
    valid' J y /\ map_shape_value fiber_base J y = x };
  fiber_commutes : forall J x, map_shape_value p J (map_shape_value fiber_from J x) =
    map_shape_value fiber_base J (map_shape_value p' J x);
}.

Local Arguments fiber_to {_ _ _ _ _ _ _ _} _.
Local Arguments fiber_from {_ _ _ _ _ _ _ _} _.
Local Arguments fiber_from_to {_ _ _ _ _ _ _ _} _ _ _.
Local Arguments fiber_to_from {_ _ _ _ _ _ _ _} _ _ _.
Local Arguments fiber_base {_ _ _ _ _ _ _ _} _.
Local Arguments fiber_base_injective {_ _ _ _ _ _ _ _} _ _ _ _ _.
Local Arguments fiber_base_covers {_ _ _ _ _ _ _ _} _ _ _ _.
Local Arguments fiber_commutes {_ _ _ _ _ _ _ _} _ _ _.

Section Transport.
  Context {P P' Q Q'} {p : ShapePresheafMap Q P} {p' : ShapePresheafMap Q' P'}
    {valid : forall J, shape_value P J -> Prop} {valid' : forall J, shape_value P' J -> Prop}
    (t : ShapeFiberTransport p p' valid valid').

  Local Definition transport_path_layer (paths : ShapeMatchingPaths p') : ShapeMatchingPaths p :=
    transport_matching_paths p p' (fiber_to t) (fiber_from t) (fiber_base t)
      (fiber_from_to t) (fiber_to_from t) (fiber_commutes t) paths.

  Local Definition transport_next_layer (paths : ShapeMatchingPaths p') :
    ShapeFiberTransport (matching_path_ends (transport_path_layer paths)) (matching_path_ends paths)
      (shape_endpoints_same_fiber p) (shape_endpoints_same_fiber p').
  Proof.
    refine {| fiber_to := identity_shape_map (matching_path_space paths);
      fiber_from := identity_shape_map (matching_path_space paths);
      fiber_base := map_endpoint_pairs (fiber_from t) |}.
    - reflexivity.
    - reflexivity.
    - intros J [x y] [x' y'] same.
      apply injective_projections.
      + pose proof (f_equal fst same) as first. cbn in first.
        apply (f_equal (map_shape_value (fiber_to t) J)) in first. now rewrite !fiber_to_from in first.
      + pose proof (f_equal snd same) as second. cbn in second.
        apply (f_equal (map_shape_value (fiber_to t) J)) in second. now rewrite !fiber_to_from in second.
    - intros J [x y] same.
      exists (map_shape_value (fiber_to t) J x, map_shape_value (fiber_to t) J y).
      split.
      + unfold shape_endpoints_same_fiber in *. cbn in *.
        apply (fiber_base_injective t). rewrite <- !fiber_commutes, !fiber_from_to. exact same.
      + cbn. now rewrite !fiber_from_to.
    - reflexivity.
  Defined.
End Transport.

Local Theorem transport_shape_fiber_tower n :
  forall {P P' Q Q'} {p : ShapePresheafMap Q P} {p' : ShapePresheafMap Q' P'}
    {valid : forall J, shape_value P J -> Prop} {valid' : forall J, shape_value P' J -> Prop},
    ShapeFiberTransport p p' valid valid' -> ShapeFiberPathTower n p' valid' -> ShapeFiberPathTower n p valid.
Proof.
  induction n as [|n rec]; intros P P' Q Q' p p' valid valid' t [centers higher]; split.
  - intros J x good. destruct (fiber_base_covers t J x good) as [y [valid_y over_y]].
    destruct (centers J y valid_y) as [e over_e].
    exists (map_shape_value (fiber_from t) J e).
    now rewrite fiber_commutes, over_e.
  - exact tt.
  - intros J x good. destruct (fiber_base_covers t J x good) as [y [valid_y over_y]].
    destruct (centers J y valid_y) as [e over_e].
    exists (map_shape_value (fiber_from t) J e).
    now rewrite fiber_commutes, over_e.
  - destruct higher as [paths higher].
    exists (transport_path_layer t paths).
    exact (rec _ _ _ _ _ _ _ _ (transport_next_layer t paths) higher).
Defined.

Local Definition map_fiber_pairs {P Q Q'} (p : ShapePresheafMap Q P) (p' : ShapePresheafMap Q' P)
  (f : ShapePresheafMap Q Q') (over : forall J x, map_shape_value p' J (map_shape_value f J x) = map_shape_value p J x)
  (sets : ShapeValuesAreSets P) :
  ShapePresheafMap (shape_pullback p p sets) (shape_pullback p' p' sets).
Proof.
  refine (Build_ShapePresheafMap (shape_pullback p p sets) (shape_pullback p' p' sets) (fun J x =>
    Build_ShapePullbackValue p' p' J (map_shape_value f J (pullback_datum x))
      (map_shape_value f J (pullback_value x))
      (eq_trans (over J _) (eq_trans (pullback_over x) (eq_sym (over J _))))) _).
  intros J K g e. apply (shape_pullback_ext p' p' sets); apply (map_shape_restrict _ _ f).
Defined.

Local Definition factor_path_ends {P Q} (p : ShapePresheafMap Q P) (paths : ShapeMatchingPaths p)
  (sets : ShapeValuesAreSets P) : ShapePresheafMap (matching_path_space paths) (shape_pullback p p sets).
Proof.
  refine (Build_ShapePresheafMap (matching_path_space paths) (shape_pullback p p sets) (fun J e =>
    let pair := map_shape_value (matching_path_ends paths) J e in
    Build_ShapePullbackValue p p J (fst pair) (snd pair) (eq_sym (matching_path_same_fiber paths J e))) _).
  intros J K f e. apply (shape_pullback_ext p p sets).
  - exact (f_equal fst (map_shape_restrict _ _ (matching_path_ends paths) J K f e)).
  - exact (f_equal snd (map_shape_restrict _ _ (matching_path_ends paths) J K f e)).
Defined.

Section ForgetSelectedEnds.
  Context {P Q} (p : ShapePresheafMap Q P) (paths : ShapeMatchingPaths p).
  Context (member : forall J, shape_value Q J -> Prop)
    (stable : forall J K (f : ShapeMap J K) x, member K x -> member J (shape_restrict Q f x))
    (irrelevant : forall J x (m m' : member J x), m = m')
    (saturated : forall J e, member J (fst (map_shape_value (matching_path_ends paths) J e)) ->
      member J (snd (map_shape_value (matching_path_ends paths) J e))).
  Context (sets : ShapeValuesAreSets P).
  Local Abbreviation S := (selected_shape_values member stable irrelevant).
  Local Abbreviation s := (selected_shape_projection p member stable irrelevant).
  Local Abbreviation sp := (matching_paths_on_selected_components p paths member stable irrelevant saturated).

  Local Definition forget_selected_vertices : ShapePresheafMap S Q :=
    Build_ShapePresheafMap S Q (fun _ x => proj1_sig x) (fun _ _ _ _ => eq_refl).

  Local Definition forget_selected_pairs :=
    map_fiber_pairs s p forget_selected_vertices (fun _ _ => eq_refl) sets.

  Local Lemma forget_selected_ends J (e : shape_value (matching_path_space sp) J) :
    map_shape_value forget_selected_pairs J (map_shape_value (factor_path_ends s sp sets) J e) =
      map_shape_value (factor_path_ends p paths sets) J (proj1_sig e).
  Proof. apply (shape_pullback_ext p p sets); reflexivity. Qed.
End ForgetSelectedEnds.

Local Lemma factor_fixed_datum_ends {E B} (q : ShapeEdgeProjection E B) {D}
  (d : ShapePresheafMap D (edge_vertices B)) vertex_sets edge_sets datum_sets
  (horn : RelativeMatchingStartHorn q) J e :
  map_shape_value (factor_path_ends (fixed_datum_base q d vertex_sets)
    (shape_matching_paths_from_relative_start_horn q d vertex_sets edge_sets datum_sets horn)
    datum_sets) J e = map_shape_value (fixed_datum_endpoints q d vertex_sets edge_sets datum_sets) J e.
Proof. apply (shape_pullback_ext _ _ datum_sets); reflexivity. Qed.

Section ChangePullbackDatum.
  Context {P P' E B Q : ShapePresheaf} (r : ShapePresheafMap P' P)
    (d : ShapePresheafMap P B) (p : ShapePresheafMap E B) (sets : ShapeValuesAreSets B).
  Local Abbreviation Raw := (shape_pullback d p sets).
  Local Abbreviation Small := (shape_pullback (compose_shape_presheaf_maps d r) p sets).

  Local Definition forget_changed_datum J (x : shape_value Small J) : shape_value Raw J :=
    Build_ShapePullbackValue d p J (map_shape_value r J (pullback_datum x)) (pullback_value x) (pullback_over x).

  Context (chosen : ShapePresheafMap Q P') (raw : ShapePresheafMap Q Raw)
    (agree : forall J e, map_shape_value r J (map_shape_value chosen J e) = pullback_datum (map_shape_value raw J e)).

  Local Definition copy_changed_datum_at J (e : shape_value Q J) : shape_value Small J :=
    Build_ShapePullbackValue (compose_shape_presheaf_maps d r) p J (map_shape_value chosen J e)
      (pullback_value (map_shape_value raw J e))
      (eq_trans (pullback_over (map_shape_value raw J e)) (f_equal (map_shape_value d J) (eq_sym (agree J e)))).

  Local Definition copy_changed_datum : ShapePresheafMap Q Small.
  Proof.
    refine (Build_ShapePresheafMap Q Small copy_changed_datum_at _).
    intros J K f e. apply (shape_pullback_ext _ _ sets).
    - apply (map_shape_restrict _ _ chosen).
    - change (pullback_value (map_shape_value raw J (shape_restrict Q f e)) =
        pullback_value (shape_restrict Raw f (map_shape_value raw K e))).
      now rewrite map_shape_restrict.
  Defined.

  Local Lemma forget_copy_changed_datum J e :
    forget_changed_datum J (map_shape_value copy_changed_datum J e) = map_shape_value raw J e.
  Proof. apply (shape_pullback_ext _ _ sets); [apply agree | reflexivity]. Qed.
End ChangePullbackDatum.

Section RestrictEndpointFiber.
  Context {P Q : ShapePresheaf} (projection : ShapePresheafMap Q P)
    (paths : ShapeMatchingPaths projection).
  Context (member : forall J, shape_value Q J -> Prop).
  Context (stable : forall J K (f : ShapeMap J K) x, member K x -> member J (shape_restrict Q f x)).
  Context (irrelevant : forall J x (m m' : member J x), m = m').
  Context (saturated : forall J e,
    member J (fst (map_shape_value (matching_path_ends paths) J e)) ->
    member J (snd (map_shape_value (matching_path_ends paths) J e))).
  Context (datum_sets : ShapeValuesAreSets P).

  Local Abbreviation selected_projection := (selected_shape_projection projection member stable irrelevant).
  Local Abbreviation selected_paths :=
    (matching_paths_on_selected_components projection paths member stable irrelevant saturated).
  Local Abbreviation ChosenVertices := (selected_shape_values member stable irrelevant).
  Local Abbreviation ChosenEdges := (matching_path_space selected_paths).
  Local Abbreviation ChosenPairs := (shape_pullback selected_projection selected_projection datum_sets).
  Local Abbreviation RawPairs := (shape_pullback projection projection datum_sets).
  Local Abbreviation forget_chosen_pair := (forget_selected_pairs projection member stable irrelevant datum_sets).
  Local Abbreviation chosen_endpoint_pairs := (factor_path_ends selected_projection selected_paths datum_sets).
  Context {B E : ShapePresheaf} (raw_datum : ShapePresheafMap RawPairs B) (test_map : ShapePresheafMap E B)
    (endpoint_sets : ShapeValuesAreSets B).
  Local Abbreviation chosen_datum := (compose_shape_presheaf_maps raw_datum forget_chosen_pair).
  Local Abbreviation RawFiber := (shape_pullback raw_datum test_map endpoint_sets).
  Local Abbreviation NewFiber := (shape_pullback chosen_datum test_map endpoint_sets).
  Local Abbreviation forget_chosen_fiber :=
    (forget_changed_datum forget_chosen_pair raw_datum test_map endpoint_sets).

  Context (raw_to : ShapePresheafMap (matching_path_space paths) RawFiber)
    (raw_from : ShapePresheafMap RawFiber (matching_path_space paths)).
  Context (raw_from_to : forall J x, map_shape_value raw_from J (map_shape_value raw_to J x) = x)
    (raw_to_from : forall J x, map_shape_value raw_to J (map_shape_value raw_from J x) = x)
    (raw_to_ends : forall J e,
      pullback_datum (map_shape_value raw_to J e) = map_shape_value (factor_path_ends projection paths datum_sets) J e).

  Local Lemma chosen_vertex_ext J (x y : shape_value ChosenVertices J) :
    proj1_sig x = proj1_sig y -> x = y.
  Proof. destruct x, y. cbn. intros ->. f_equal. apply irrelevant. Qed.

  Local Lemma chosen_pair_ext J (x y : shape_value ChosenPairs J) :
    map_shape_value forget_chosen_pair J x = map_shape_value forget_chosen_pair J y -> x = y.
  Proof.
    intros equal. apply (shape_pullback_ext selected_projection selected_projection datum_sets).
    - apply chosen_vertex_ext. exact (f_equal (@pullback_datum _ _ _ projection projection J) equal).
    - apply chosen_vertex_ext. exact (f_equal (@pullback_value _ _ _ projection projection J) equal).
  Qed.

  Local Lemma drop_chosen_ends J (e : shape_value ChosenEdges J) :
    map_shape_value forget_chosen_pair J (map_shape_value chosen_endpoint_pairs J e) =
    pullback_datum (map_shape_value raw_to J (proj1_sig e)).
  Proof.
    rewrite raw_to_ends. exact (forget_selected_ends projection paths member stable irrelevant saturated datum_sets J e).
  Qed.

  Local Definition raw_of_chosen : ShapePresheafMap ChosenEdges RawFiber :=
    compose_shape_presheaf_maps raw_to
      (Build_ShapePresheafMap ChosenEdges (matching_path_space paths) (fun _ x => proj1_sig x) (fun _ _ _ _ => eq_refl)).

  Local Definition chosen_to : ShapePresheafMap ChosenEdges NewFiber :=
    copy_changed_datum forget_chosen_pair raw_datum test_map endpoint_sets
      chosen_endpoint_pairs raw_of_chosen drop_chosen_ends.

  Local Abbreviation chosen_to_value := (map_shape_value chosen_to).

  Local Definition chosen_from_value J (x : shape_value NewFiber J) : shape_value ChosenEdges J.
  Proof.
    pose (edge := map_shape_value raw_from J (forget_chosen_fiber J x)).
    unshelve refine (exist _ edge _).
    change (member J (fst (map_shape_value (matching_path_ends paths) J edge))).
    change (member J (pullback_datum (map_shape_value (factor_path_ends projection paths datum_sets) J edge))).
    rewrite <- raw_to_ends. unfold edge. rewrite raw_to_from.
    exact (proj2_sig (pullback_datum (pullback_datum x))).
  Defined.

  Local Lemma forget_chosen_to J e :
    forget_chosen_fiber J (chosen_to_value J e) = map_shape_value raw_to J (proj1_sig e).
  Proof.
    exact (forget_copy_changed_datum forget_chosen_pair raw_datum test_map endpoint_sets
      chosen_endpoint_pairs raw_of_chosen drop_chosen_ends J e).
  Qed.

  Local Lemma chosen_from_to J e : chosen_from_value J (chosen_to_value J e) = e.
  Proof.
    pose proof (f_equal (map_shape_value raw_from J) (forget_chosen_to J e)) as same.
    rewrite raw_from_to in same.
    change (proj1_sig (chosen_from_value J (chosen_to_value J e)) = proj1_sig e) in same.
    destruct (chosen_from_value J (chosen_to_value J e)), e. cbn in same. subst. f_equal. apply irrelevant.
  Qed.

  Local Lemma chosen_to_from J x : chosen_to_value J (chosen_from_value J x) = x.
  Proof.
    apply (shape_pullback_ext chosen_datum
      test_map endpoint_sets).
    - apply chosen_pair_ext.
      pose proof (f_equal (@pullback_datum _ _ _ raw_datum
        test_map J) (forget_chosen_to J (chosen_from_value J x))) as same.
      change (map_shape_value forget_chosen_pair J
          (map_shape_value chosen_endpoint_pairs J (chosen_from_value J x)) =
        pullback_datum (map_shape_value raw_to J
          (map_shape_value raw_from J (forget_chosen_fiber J x)))) in same.
      rewrite raw_to_from in same. exact same.
    - change (pullback_value (map_shape_value raw_to J
        (map_shape_value raw_from J (forget_chosen_fiber J x))) = pullback_value x).
      now rewrite raw_to_from.
  Qed.

  Local Definition chosen_from : ShapePresheafMap NewFiber ChosenEdges.
  Proof.
    refine (Build_ShapePresheafMap NewFiber ChosenEdges chosen_from_value _).
    intros J K f x.
    pose proof (map_shape_restrict _ _ chosen_to J K f (chosen_from_value K x)) as same.
    change (chosen_to_value J (shape_restrict ChosenEdges f (chosen_from_value K x)) =
      shape_restrict NewFiber f (chosen_to_value K (chosen_from_value K x))) in same.
    rewrite chosen_to_from in same. apply (f_equal (chosen_from_value J)) in same.
    now rewrite chosen_from_to in same.
  Defined.

  Local Definition chosen_base : ShapePresheafMap ChosenPairs (shape_endpoint_pairs ChosenVertices) :=
    Build_ShapePresheafMap ChosenPairs (shape_endpoint_pairs ChosenVertices)
      (fun _ x => (pullback_datum x, pullback_value x)) (fun _ _ _ _ => eq_refl).

  Local Definition selected_endpoint_transport :
    ShapeFiberTransport (matching_path_ends selected_paths)
      (pullback_datum_map chosen_datum test_map endpoint_sets)
      (shape_endpoints_same_fiber selected_projection) (fun _ _ => True).
  Proof.
    refine (Build_ShapeFiberTransport _ _ _ _ _ _ _ _ chosen_to chosen_from
      chosen_from_to chosen_to_from chosen_base _ _ _).
    - intros J x y same. apply (shape_pullback_ext selected_projection selected_projection datum_sets).
      + exact (f_equal fst same).
      + exact (f_equal snd same).
    - intros J [x y] same.
      exists (Build_ShapePullbackValue selected_projection selected_projection J x y (eq_sym same)).
      split; [constructor | reflexivity].
    - intros J x.
      pose proof (f_equal (@pullback_datum _ _ _ chosen_datum
        test_map J) (chosen_to_from J x)) as same.
      change (map_shape_value chosen_endpoint_pairs J (chosen_from_value J x) = pullback_datum x) in same.
      exact (f_equal (map_shape_value chosen_base J) same).
  Defined.

End RestrictEndpointFiber.

(* An equality is determined by its projections when the projections
   detect equality and their codomains have unique identity proofs. *)
Local Lemma identity_proofs_unique_of_projections {A B C : Type} (f : A -> B) (g : A -> C)
  (detect : forall x y, f x = f y -> g x = g y -> x = y)
  (set_B : forall (x y : B) (p q : x = y), p = q)
  (set_C : forall (x y : C) (p q : x = y), p = q) :
  forall (x y : A) (p q : x = y), p = q.
Proof.
  intros x y p q.
  assert (recover : forall z (e : x = z),
    eq_trans (eq_sym (detect x x eq_refl eq_refl)) (detect x z (f_equal f e) (f_equal g e)) = e).
  { intros z e. destruct e. apply eq_trans_sym_inv_l. }
  rewrite <- (recover y p), <- (recover y q).
  now rewrite (set_B _ _ (f_equal f p) (f_equal f q)), (set_C _ _ (f_equal g p) (f_equal g q)).
Qed.

Local Lemma shape_pullback_values_are_sets {D B E} (d : ShapePresheafMap D B) (p : ShapePresheafMap E B)
  (base_sets : ShapeValuesAreSets B) (datum_sets : ShapeValuesAreSets D) (value_sets : ShapeValuesAreSets E) :
  ShapeValuesAreSets (shape_pullback d p base_sets).
Proof.
  intro J. exact (identity_proofs_unique_of_projections
    (@pullback_datum _ _ _ d p J) (@pullback_value _ _ _ d p J)
    (shape_pullback_ext d p base_sets J) (datum_sets J) (value_sets J)).
Qed.

Local Lemma selected_values_are_sets {Q : ShapePresheaf} (member : forall J, shape_value Q J -> Prop)
  (stable : forall J K (f : ShapeMap J K) x, member K x -> member J (shape_restrict Q f x))
  (irrelevant : forall J x (m m' : member J x), m = m')
  (sets : ShapeValuesAreSets Q) :
  ShapeValuesAreSets (selected_shape_values member stable irrelevant).
Proof.
  intro J.
  assert (detect : forall (x y : shape_value (selected_shape_values member stable irrelevant) J),
    proj1_sig x = proj1_sig y -> proj1_sig x = proj1_sig y -> x = y).
  { intros [x m] [y m']. cbn. intros -> _. f_equal. apply irrelevant. }
  exact (identity_proofs_unique_of_projections (@proj1_sig _ (member J)) (@proj1_sig _ (member J))
    detect (sets J) (sets J)).
Qed.

Section MappingTower.
  Context {C : MappingCategory} (Z : @ShapeModelDiagram C).
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).

  Context (tensor_interval : forall X : Ob, MappingInterval X).
  Context (tensor_map : forall A R : Ob, Hom A R ->
    Hom (interval_object A (tensor_interval A)) (interval_object R (tensor_interval R))).
  Context (tensor_start : forall A R (i : Hom A R),
      interval_start R (tensor_interval R) ∘ i = tensor_map A R i ∘ interval_start A (tensor_interval A))
    (tensor_end : forall A R (i : Hom A R),
      interval_end R (tensor_interval R) ∘ i = tensor_map A R i ∘ interval_end A (tensor_interval A)).
  Context (start_pushout : forall A R (i : Hom A R), StartHornPushout (tensor_interval A) i)
    (endpoint_pushout : forall A R (i : Hom A R), EndpointPushout (tensor_interval A) i).

  Context (cofibration : forall A R : Ob, Hom A R -> Prop).
  Local Definition next_inclusion A R (i : Hom A R) :=
    endpoint_pushout_product (tensor_interval A) (tensor_interval R) i (tensor_map A R i)
      (tensor_start A R i) (tensor_end A R i) (endpoint_pushout A R i).

  (* The two applications of the simplicial pushout-product axiom.
     Endpoint inclusion preserves cofibrations. Start inclusion gives
     a trivial cofibration, so the model matching fibration lifts. *)
  Context (endpoint_cofibration : forall A R (i : Hom A R),
    cofibration A R i -> cofibration _ _ (next_inclusion A R i)).
  Context (M : forall J, ShapeModelMatchingObject Z J).
  Context (matching_lifts : forall A R (i : Hom A R), cofibration A R i ->
    forall J, MappingRightLiftingProperty
      (start_horn_pushout_product (tensor_interval A) (tensor_interval R) i
        (tensor_map A R i) (tensor_start A R i) (start_pushout A R i))
      (model_matching_map Z J (M J))).
  Context (map_sets : forall X, ShapeValuesAreSets (maps_into_diagram Z X)).
  Context (choose_map : forall X J (F : Hom X (model_at Z J) -> Prop),
    (exists x, F x) -> { x | F x }).

  Record MappingPackage := {
    package_prescribed : Ob;
    package_whole : Ob;
    package_inclusion : Hom package_prescribed package_whole;
    package_cofibration : cofibration _ _ package_inclusion;
    package_data : ShapePresheaf;
    package_data_sets : ShapeValuesAreSets package_data;
    package_datum : ShapePresheafMap package_data (maps_into_diagram Z package_prescribed);
  }.

  Definition mapping_package_projection (h : MappingPackage) :=
    pullback_datum_map (package_datum h) (precompose_diagram_maps Z (package_inclusion h))
      (map_sets (package_prescribed h)).

  Local Definition package_vertices_are_sets (h : MappingPackage) :
    ShapeValuesAreSets (shape_pullback (package_datum h)
      (precompose_diagram_maps Z (package_inclusion h)) (map_sets (package_prescribed h))) :=
    shape_pullback_values_are_sets (package_datum h) (precompose_diagram_maps Z (package_inclusion h))
      (map_sets (package_prescribed h)) (package_data_sets h) (map_sets (package_whole h)).

  Section Package.
    Context (h : MappingPackage).
    Local Abbreviation A := (package_prescribed h).
    Local Abbreviation R := (package_whole h).
    Local Abbreviation i := (package_inclusion h).
    Local Abbreviation I₀ := (tensor_interval A).
    Local Abbreviation I := (tensor_interval R).
    Local Abbreviation H := (endpoint_pushout A R i).
    Local Abbreviation i₁ := (tensor_map A R i).
    Local Abbreviation D := (package_data h).
    Local Abbreviation d := (package_datum h).
    Local Abbreviation q := (diagram_mapping_projection Z I₀ I i i₁
      (tensor_start A R i) (tensor_end A R i)).
    Local Abbreviation vertex_sets := (map_sets A).
    Local Abbreviation edge_sets := (map_sets (interval_object A I₀)).
    Local Abbreviation datum_sets := (package_data_sets h).
    Local Abbreviation Vertices := (fixed_datum_vertices q d vertex_sets).
    Local Abbreviation Edges := (fixed_datum_edges q d edge_sets).
    Local Abbreviation Pairs := (fixed_datum_endpoint_pairs q d vertex_sets datum_sets).

    Local Definition package_matching_paths : ShapeMatchingPaths (mapping_package_projection h) :=
      shape_matching_paths_from_matching_fibration Z I₀ I i i₁ (tensor_start A R i) (tensor_end A R i)
        (start_pushout A R i) M (choose_map (interval_object R I))
        (matching_lifts A R i (package_cofibration h)) d vertex_sets edge_sets datum_sets.

    Definition next_mapping_package : MappingPackage :=
      {| package_prescribed := endpoint_object I₀ i H;
        package_whole := interval_object R I;
        package_inclusion := next_inclusion A R i;
        package_cofibration := endpoint_cofibration A R i (package_cofibration h);
        package_data := Pairs;
        package_data_sets := shape_pullback_values_are_sets (mapping_package_projection h)
          (mapping_package_projection h) datum_sets (package_vertices_are_sets h) (package_vertices_are_sets h);
        package_datum := endpoint_datum I₀ I i i₁ (tensor_start A R i) (tensor_end A R i)
          H Z d vertex_sets datum_sets |}.

    Local Definition forget_fixed_pair : ShapePresheafMap Pairs (shape_endpoint_pairs Vertices) :=
      Build_ShapePresheafMap Pairs (shape_endpoint_pairs Vertices)
        (fun _ p => (pullback_datum p, pullback_value p)) (fun _ _ _ _ => eq_refl).

    Local Definition next_package_transport :
      ShapeFiberTransport (matching_path_ends package_matching_paths)
        (mapping_package_projection next_mapping_package)
        (shape_endpoints_same_fiber (mapping_package_projection h)) (fun _ _ => True).
    Proof.
      pose (endpoint_sets := map_sets (endpoint_object I₀ i H)).
      pose (to := realize_endpoint_fiber I₀ I i i₁ (tensor_start A R i) (tensor_end A R i)
        H Z d vertex_sets edge_sets datum_sets endpoint_sets).
      pose (from := forget_endpoint_fiber I₀ I i i₁ (tensor_start A R i) (tensor_end A R i)
        H Z d vertex_sets edge_sets datum_sets endpoint_sets).
      destruct (endpoint_fiber_paths_identified I₀ I i i₁ (tensor_start A R i) (tensor_end A R i)
        H Z d vertex_sets edge_sets datum_sets endpoint_sets) as [from_to [to_from commutes]].
      refine (Build_ShapeFiberTransport _ _ _ _ _ _ _ _ to from from_to to_from forget_fixed_pair _ _ _).
      - intros J x y same. apply (shape_pullback_ext _ _ datum_sets).
        + exact (f_equal fst same).
        + exact (f_equal snd same).
      - intros J [x y] same.
        exists (Build_ShapePullbackValue (mapping_package_projection h) (mapping_package_projection h) J x y (eq_sym same)).
        split; [constructor | reflexivity].
      - intros J x.
        change (map_shape_value forget_fixed_pair J
          (map_shape_value (fixed_datum_endpoints q d vertex_sets edge_sets datum_sets) J
            (map_shape_value from J x)) = map_shape_value forget_fixed_pair J (pullback_datum x)).
        rewrite <- commutes, to_from. reflexivity.
    Defined.
  End Package.

  Fixpoint mapping_package_after (n : nat) (h : MappingPackage) : MappingPackage :=
    match n with
    | 0 => h
    | S k => mapping_package_after k (next_mapping_package h)
    end.

  (* A contractible Kan fiber fills every cubical boundary. The data at
     depth n specify a boundary of that fiber by the iterated endpoint
     pushout. The condition is pointwise in J. *)
  Definition MappingPackageBoundaryExtensions (h : MappingPackage) : Prop :=
    forall n J (x : shape_value (package_data (mapping_package_after n h)) J),
    let h' := mapping_package_after n h in
    exists e : Hom (package_whole h') (model_at Z J),
      e ∘ package_inclusion h' = map_shape_value (package_datum h') J x.

  Theorem mapping_package_fiber_path_tower n :
    forall h, MappingPackageBoundaryExtensions h ->
    ShapeFiberPathTower n (mapping_package_projection h) (fun _ _ => True).
  Proof.
    induction n as [|n rec]; intros h extend; split.
    - intros J x _. destruct (choose_map (package_whole h) J _ (extend 0 J x)) as [e over].
      exists (Build_ShapePullbackValue (package_datum h)
        (precompose_diagram_maps Z (package_inclusion h)) J x e over). reflexivity.
    - exact tt.
    - intros J x _. destruct (choose_map (package_whole h) J _ (extend 0 J x)) as [e over].
      exists (Build_ShapePullbackValue (package_datum h)
        (precompose_diagram_maps Z (package_inclusion h)) J x e over). reflexivity.
    - exists (package_matching_paths h).
      apply (transport_shape_fiber_tower n (next_package_transport h)).
      apply rec. intros k J x. exact (extend (S k) J x).
  Defined.

  Corollary extend_mapping_package_section h
    (extend : MappingPackageBoundaryExtensions h)
    (roots : forall J (x : shape_value (package_data h) J), DegeneracyRoot (package_data h) x)
    (prescription : ShapeSectionPrescription (mapping_package_projection h))
    (decide : DecidePrescription prescription) :
    { s : StrictShapeSection (mapping_package_projection h) | ExtendsShapePrescription prescription s }.
  Proof.
    exact (extend_strict_shape_section_from_contractible_fibers (mapping_package_projection h) roots
      (fun n => mapping_package_fiber_path_tower n h extend) prescription decide).
  Defined.

  Section SelectedPackage.
    Context (h : MappingPackage).
    Local Abbreviation projection := (mapping_package_projection h).
    Local Abbreviation Vertices := (shape_pullback (package_datum h)
      (precompose_diagram_maps Z (package_inclusion h)) (map_sets (package_prescribed h))).
    Local Abbreviation paths := (package_matching_paths h).
    Context (member : forall J, shape_value Vertices J -> Prop).
    Context (stable : forall J K (f : ShapeMap J K) x,
      member K x -> member J (shape_restrict Vertices f x)).
    Context (irrelevant : forall J x (m m' : member J x), m = m').
    Context (saturated : forall J e,
      member J (fst (map_shape_value (matching_path_ends paths) J e)) ->
      member J (snd (map_shape_value (matching_path_ends paths) J e))).

    Local Abbreviation selected_projection := (selected_shape_projection projection member stable irrelevant).
    Local Abbreviation selected_paths :=
      (matching_paths_on_selected_components projection paths member stable irrelevant saturated).
    Local Abbreviation ChosenVertices := (selected_shape_values member stable irrelevant).
    Local Abbreviation ChosenPairs := (shape_pullback selected_projection selected_projection (package_data_sets h)).
    Local Abbreviation next := (next_mapping_package h).
    Local Abbreviation A := (package_prescribed h).
    Local Abbreviation R := (package_whole h).
    Local Abbreviation i := (package_inclusion h).
    Local Abbreviation I₀ := (tensor_interval A).
    Local Abbreviation I := (tensor_interval R).
    Local Abbreviation H := (endpoint_pushout A R i).
    Local Abbreviation i₁ := (tensor_map A R i).
    Local Abbreviation D := (package_data h).
    Local Abbreviation d := (package_datum h).
    Local Abbreviation q := (diagram_mapping_projection Z I₀ I i i₁
      (tensor_start A R i) (tensor_end A R i)).
    Local Abbreviation vertex_sets := (map_sets A).
    Local Abbreviation edge_sets := (map_sets (interval_object A I₀)).
    Local Abbreviation datum_sets := (package_data_sets h).
    Local Abbreviation RawPairs := (shape_pullback projection projection datum_sets).
    Local Definition forget_chosen_pair : ShapePresheafMap ChosenPairs RawPairs :=
      forget_selected_pairs projection member stable irrelevant datum_sets.

    Local Definition selected_vertices_are_sets : ShapeValuesAreSets ChosenVertices :=
      selected_values_are_sets member stable irrelevant (package_vertices_are_sets h).

    Definition next_selected_mapping_package : MappingPackage :=
      {| package_prescribed := package_prescribed next;
        package_whole := package_whole next;
        package_inclusion := package_inclusion next;
        package_cofibration := package_cofibration next;
        package_data := ChosenPairs;
        package_data_sets := shape_pullback_values_are_sets selected_projection selected_projection
          datum_sets selected_vertices_are_sets selected_vertices_are_sets;
        package_datum := compose_shape_presheaf_maps (package_datum next) forget_chosen_pair |}.

    Local Abbreviation test_map := (precompose_diagram_maps Z (package_inclusion next)).
    Local Abbreviation endpoint_sets := (map_sets (package_prescribed next)).
    Local Abbreviation RawFiber := (shape_pullback (package_datum next) test_map endpoint_sets).

    Local Definition raw_to : ShapePresheafMap (matching_path_space paths) RawFiber :=
      realize_endpoint_fiber I₀ I i i₁ (tensor_start A R i) (tensor_end A R i)
        H Z d vertex_sets edge_sets datum_sets endpoint_sets.
    Local Definition raw_from : ShapePresheafMap RawFiber (matching_path_space paths) :=
      forget_endpoint_fiber I₀ I i i₁ (tensor_start A R i) (tensor_end A R i)
        H Z d vertex_sets edge_sets datum_sets endpoint_sets.
    Local Lemma raw_inverse :
      (forall J x, map_shape_value raw_from J (map_shape_value raw_to J x) = x) /\
      (forall J x, map_shape_value raw_to J (map_shape_value raw_from J x) = x).
    Proof.
      destruct (endpoint_fiber_paths_identified I₀ I i i₁ (tensor_start A R i) (tensor_end A R i)
        H Z d vertex_sets edge_sets datum_sets endpoint_sets) as [f [g _]].
      exact (conj f g).
    Qed.

    Local Lemma raw_to_ends J e :
      pullback_datum (map_shape_value raw_to J e) = map_shape_value (factor_path_ends projection paths datum_sets) J e.
    Proof.
      symmetry.
      exact (factor_fixed_datum_ends q d vertex_sets edge_sets datum_sets
        (relative_matching_start_horn_from_matching_fibration Z I₀ I i i₁ (tensor_start A R i)
          (tensor_end A R i) (start_pushout A R i) M (choose_map (interval_object R I))
          (matching_lifts A R i (package_cofibration h))) J e).
    Qed.

    Local Definition chosen_endpoint_presentation :=
      @selected_endpoint_transport D Vertices projection paths member stable irrelevant saturated datum_sets
        (maps_into_diagram Z (endpoint_object I₀ i H)) (maps_into_diagram Z (interval_object R I))
        (package_datum next) test_map endpoint_sets raw_to raw_from.

    Local Definition chosen_next_transport :
      ShapeFiberTransport (matching_path_ends selected_paths)
        (mapping_package_projection next_selected_mapping_package)
        (shape_endpoints_same_fiber selected_projection) (fun _ _ => True).
    Proof.
      exact (chosen_endpoint_presentation (proj1 raw_inverse) (proj2 raw_inverse) raw_to_ends).
    Defined.

    Theorem selected_mapping_package_fiber_path_tower n
      (centers : forall J (x : shape_value (package_data h) J),
        exists v : shape_value Vertices J, map_shape_value projection J v = x /\ member J v)
      (extend : MappingPackageBoundaryExtensions next_selected_mapping_package) :
      ShapeFiberPathTower n selected_projection (fun _ _ => True).
    Proof.
      assert (choose_center : forall J (x : shape_value (package_data h) J),
        { v : shape_value ChosenVertices J | map_shape_value selected_projection J v = x }).
      { intros J x.
        assert (exists e : Hom R (model_at Z J), exists over : e ∘ i = map_shape_value d J x,
          member J (Build_ShapePullbackValue d (precompose_diagram_maps Z i) J x e over)) as exists_member.
        { destruct (centers J x) as [v [over_x selected]].
          change (pullback_datum v = x) in over_x. subst x.
          destruct v as [datum value over]. now exists value, over. }
        destruct (choose_map R J _ exists_member) as [e selected].
        assert (e ∘ i = map_shape_value d J x) as over by (destruct selected as [over _]; exact over).
        assert (member J (Build_ShapePullbackValue d (precompose_diagram_maps Z i) J x e over)) as belongs.
        { destruct selected as [over' selected].
          assert (same : over = over') by apply (map_sets A).
          now rewrite same. }
        exists (exist (member J) (Build_ShapePullbackValue d (precompose_diagram_maps Z i) J x e over) belongs).
        reflexivity. }
      destruct n as [|n]; split; try (intros; apply choose_center).
      - exact tt.
      - exists selected_paths.
        exact (transport_shape_fiber_tower n chosen_next_transport
          (mapping_package_fiber_path_tower n next_selected_mapping_package extend)).
    Defined.
    Corollary extend_selected_mapping_package_section
      (centers : forall J (x : shape_value (package_data h) J),
        exists v : shape_value Vertices J, map_shape_value projection J v = x /\ member J v)
      (extend : MappingPackageBoundaryExtensions next_selected_mapping_package)
      (roots : forall J (x : shape_value (package_data h) J), DegeneracyRoot (package_data h) x)
      (prescription : ShapeSectionPrescription selected_projection) (decide : DecidePrescription prescription) :
      { s : StrictShapeSection selected_projection | ExtendsShapePrescription prescription s }.
    Proof.
      exact (extend_strict_shape_section_from_contractible_fibers selected_projection roots
        (fun n => selected_mapping_package_fiber_path_tower n centers extend) prescription decide).
    Defined.
  End SelectedPackage.
End MappingTower.
