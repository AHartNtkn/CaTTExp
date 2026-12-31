(* Boundary extension relative to a simplicial model interface.
   The intended probes are simplicial sets with their cartesian interval. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeRelativeMatching
  ShapeMappingHorn ShapeMappingEndpoints ShapeMappingTower ShapeSectionChoices.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.
Local Arguments interval_start {_ _} _.
Local Arguments interval_end {_ _} _.
Local Arguments interval_collapse {_ _} _.
Local Arguments endpoint_object {_ _ _ _ _} _.
Local Arguments endpoint_prescribed {_ _ _ _ _} _.
Local Arguments endpoint_start {_ _ _ _ _} _.
Local Arguments endpoint_end {_ _ _ _ _} _.

Section ProbeCategory.
  Context {S : MappingCategory}.
  Local Abbreviation Test := (mapping_object S).
  Local Abbreviation TestMap := (mapping_hom S).

  Record MappingBoundaryProbes := {
    probe_point : Test;
    probe_terminal : forall K, TestMap K probe_point;
    probe_terminal_unique : forall K (f : TestMap K probe_point), f = probe_terminal K;
    probe_empty : Test;
    probe_initial : forall K, TestMap probe_empty K;
    probe_initial_unique : forall K (f : TestMap probe_empty K), f = probe_initial K;
    probe_interval : forall K : Test, MappingInterval K;
    probe_interval_map : forall K L : Test, TestMap K L ->
      TestMap (interval_object (probe_interval K)) (interval_object (probe_interval L));
    probe_interval_start : forall K L (j : TestMap K L),
      interval_start (probe_interval L) ∘ j = probe_interval_map K L j ∘ interval_start (probe_interval K);
    probe_interval_end : forall K L (j : TestMap K L),
      interval_end (probe_interval L) ∘ j = probe_interval_map K L j ∘ interval_end (probe_interval K);
    probe_endpoint_pushout : forall K L (j : TestMap K L), EndpointPushout (probe_interval K) j;
    probe_cofibration : forall K L, TestMap K L -> Prop;
    probe_empty_cofibration : probe_cofibration _ _ (probe_initial probe_point);
    probe_endpoint_cofibration : forall K L (j : TestMap K L), probe_cofibration K L j ->
      probe_cofibration _ _ (endpoint_pushout_product (probe_interval K) (probe_interval L) j
        (probe_interval_map K L j) (probe_interval_start K L j) (probe_interval_end K L j)
        (probe_endpoint_pushout K L j));
  }.

  Context (probes : MappingBoundaryProbes).

  (* Products and pushouts of simplicial sets are computed at each
     degree. These are their readouts on vertices. *)
  Record MappingBoundaryProbeVertices := {
    probe_interval_vertices : forall K (v : TestMap (probe_point probes)
      (interval_object (probe_interval probes K))),
      (exists x : TestMap (probe_point probes) K, v = interval_start (probe_interval probes K) ∘ x) \/
      (exists x : TestMap (probe_point probes) K, v = interval_end (probe_interval probes K) ∘ x);
    probe_endpoint_vertices : forall K L (j : TestMap K L),
      let P := probe_endpoint_pushout probes K L j in
      forall v : TestMap (probe_point probes) (endpoint_object P),
      (exists x : TestMap (probe_point probes) (interval_object (probe_interval probes K)),
        v = endpoint_prescribed P ∘ x) \/
      (exists x : TestMap (probe_point probes) L, v = endpoint_start P ∘ x) \/
      (exists x : TestMap (probe_point probes) L, v = endpoint_end P ∘ x);
  }.

  (* The input is right lifting against probe cofibrations. In the
     simplicial model the trivial fibration criterion supplies this
     property for a contractible Kan complex over the point. *)
  Definition MappingBoundaryAcyclic (F : Test) : Prop :=
    forall K L (j : TestMap K L), probe_cofibration probes K L j ->
      MappingRightLiftingProperty j (probe_terminal probes F).

  Local Lemma terminal_precompose {K L} (j : TestMap K L) :
    probe_terminal probes L ∘ j = probe_terminal probes K.
  Proof. apply probe_terminal_unique. Qed.
End ProbeCategory.

Section Complexes.
  Context {C S : MappingCategory} (probes : @MappingBoundaryProbes S).
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).
  Local Abbreviation Test := (mapping_object S).
  Local Abbreviation TestMap := (mapping_hom S).
  Local Abbreviation point := (probe_point probes).
  Local Abbreviation I := (probe_interval probes).
  Local Abbreviation I_map := (probe_interval_map probes).

  Context (tensor_interval : forall X : Ob, MappingInterval X).
  Context (tensor_map : forall A R : Ob, Hom A R ->
    Hom (interval_object (tensor_interval A)) (interval_object (tensor_interval R))).

  Section Structure.
    Context (X : Ob).

    (* At target X the enrichment represents ordinary maps at the point
       and maps out of an interval tensor at a product with the interval.
       Mapping out of a pushout is determined by its three pieces. *)
    Record MappingBoundaryComplexes := {
      boundary_complex : Ob -> Test;
      complex_precompose : forall {A R : Ob}, Hom A R ->
        TestMap (boundary_complex R) (boundary_complex A);
      complex_precompose_comp : forall {A R T : Ob} (i : Hom A R) (k : Hom R T),
        complex_precompose (k ∘ i) = complex_precompose i ∘ complex_precompose k;
      complex_vertex : forall {A}, Hom A X -> TestMap point (boundary_complex A);
      vertex_map : forall {A}, TestMap point (boundary_complex A) -> Hom A X;
      complex_vertex_to_from : forall A (v : TestMap point (boundary_complex A)),
        complex_vertex (vertex_map v) = v;
      complex_vertex_from_to : forall A (v : Hom A X), vertex_map (complex_vertex v) = v;
      complex_vertex_precompose : forall A R (i : Hom A R) (v : Hom R X),
        complex_precompose i ∘ complex_vertex v = complex_vertex (v ∘ i);
      interval_read : forall {A : Ob} {K : Test},
        TestMap K (boundary_complex (interval_object (tensor_interval A))) ->
        TestMap (interval_object (I K)) (boundary_complex A);
      interval_write : forall {A : Ob} {K : Test},
        TestMap (interval_object (I K)) (boundary_complex A) ->
        TestMap K (boundary_complex (interval_object (tensor_interval A)));
      interval_read_write : forall A K (f : TestMap (interval_object (I K)) (boundary_complex A)),
        interval_read (interval_write f) = f;
      interval_write_read : forall A K
        (f : TestMap K (boundary_complex (interval_object (tensor_interval A)))),
        interval_write (interval_read f) = f;
      interval_read_probe : forall A K L (j : TestMap K L)
        (f : TestMap L (boundary_complex (interval_object (tensor_interval A)))),
        interval_read (f ∘ j) = interval_read f ∘ I_map K L j;
      interval_read_precompose : forall A R K (i : Hom A R)
        (f : TestMap K (boundary_complex (interval_object (tensor_interval R)))),
        interval_read (complex_precompose (tensor_map A R i) ∘ f) =
          complex_precompose i ∘ interval_read f;
      interval_read_start : forall A K
        (f : TestMap K (boundary_complex (interval_object (tensor_interval A)))),
        interval_read f ∘ interval_start (I K) = complex_precompose (interval_start (tensor_interval A)) ∘ f;
      interval_read_end : forall A K
        (f : TestMap K (boundary_complex (interval_object (tensor_interval A)))),
        interval_read f ∘ interval_end (I K) = complex_precompose (interval_end (tensor_interval A)) ∘ f;
      interval_read_constant : forall A K (d : Hom A X),
        interval_read (complex_vertex (d ∘ interval_collapse (tensor_interval A)) ∘ probe_terminal probes K) =
          complex_vertex d ∘ probe_terminal probes (interval_object (I K));
      complex_endpoint_ext : forall A R (i : Hom A R) (P : EndpointPushout (tensor_interval A) i)
        K (f g : TestMap K (boundary_complex (endpoint_object P))),
        complex_precompose (endpoint_prescribed P) ∘ f = complex_precompose (endpoint_prescribed P) ∘ g ->
        complex_precompose (endpoint_start P) ∘ f = complex_precompose (endpoint_start P) ∘ g ->
        complex_precompose (endpoint_end P) ∘ f = complex_precompose (endpoint_end P) ∘ g ->
        f = g;
    }.
  End Structure.
  Local Arguments boundary_complex {_} _ _.
  Local Arguments complex_precompose {_} _ {_ _} _.
  Local Arguments complex_vertex {_} _ {_} _.
  Local Arguments vertex_map {_} _ {_} _.
  Local Arguments interval_read {_} _ {_ _} _.
  Local Arguments interval_write {_} _ {_ _} _.
  Local Arguments complex_precompose_comp {_} _ {_ _ _} _ _.
  Local Arguments complex_vertex_to_from {_} _ _ _.
  Local Arguments complex_vertex_from_to {_} _ _ _.
  Local Arguments complex_vertex_precompose {_} _ {_ _} _ _.
  Local Arguments interval_read_write {_} _ {_ _} _.
  Local Arguments interval_write_read {_} _ {_ _} _.
  Local Arguments interval_read_probe {_} _ {_ _ _} _ _.
  Local Arguments interval_read_precompose {_} _ {_ _ _} _ _.
  Local Arguments interval_read_start {_} _ {_ _} _.
  Local Arguments interval_read_end {_} _ {_ _} _.
  Local Arguments interval_read_constant {_} _ {_ _} _.
  Local Arguments complex_endpoint_ext {_} _ {_ _ _} _ {_} _ _ _ _ _.

  Context {X : Ob} (E : MappingBoundaryComplexes X).

  Local Definition constant_map {A} (d : Hom A X) (K : Test) : TestMap K (boundary_complex E A) :=
    complex_vertex E d ∘ probe_terminal probes K.

  Local Lemma constant_precompose {A K L} (d : Hom A X) (j : TestMap K L) :
    constant_map d L ∘ j = constant_map d K.
  Proof. unfold constant_map. now rewrite <- mapping_comp_assoc, terminal_precompose. Qed.

  Local Lemma constant_restrict {A R} (i : Hom A R) (d : Hom R X) K :
    complex_precompose E i ∘ constant_map d K = constant_map (d ∘ i) K.
  Proof. unfold constant_map. now rewrite mapping_comp_assoc, complex_vertex_precompose. Qed.

  (* A strict fiber with a factorization of every probe over the datum.
     Only existence of the factorization is needed. *)
  Record MappingComplexFiber {A R} (i : Hom A R) (d : Hom A X) := {
    fiber_complex : Test;
    fiber_inclusion : TestMap fiber_complex (boundary_complex E R);
    fiber_over_datum : complex_precompose E i ∘ fiber_inclusion = constant_map d fiber_complex;
    fiber_factor : forall K (f : TestMap K (boundary_complex E R)),
      complex_precompose E i ∘ f = constant_map d K ->
      { g : TestMap K fiber_complex | fiber_inclusion ∘ g = f };
  }.

  Local Definition selected_test_vertices {R K} (member : Hom R X -> Prop)
    (v : TestMap K (boundary_complex E R)) : Prop :=
    forall x : TestMap point K, member (vertex_map E (v ∘ x)).

  Local Lemma selected_constant {R} (member : Hom R X -> Prop) (s : Hom R X) K :
    member s -> selected_test_vertices member (constant_map s K).
  Proof.
    intros selected x. unfold constant_map.
    rewrite <- mapping_comp_assoc, terminal_precompose.
    assert (unique : probe_terminal probes point = mapping_id S point).
    { symmetry. apply probe_terminal_unique. }
    now rewrite unique, mapping_comp_id_right, complex_vertex_from_to.
  Qed.

  Record SelectedMappingComplexFiber {A R} (i : Hom A R) (d : Hom A X)
    (member : Hom R X -> Prop) := {
    selected_fiber_complex : Test;
    selected_fiber_inclusion : TestMap selected_fiber_complex (boundary_complex E R);
    selected_fiber_over_datum : complex_precompose E i ∘ selected_fiber_inclusion =
      constant_map d selected_fiber_complex;
    selected_fiber_vertices : selected_test_vertices member selected_fiber_inclusion;
    selected_fiber_factor : forall K (f : TestMap K (boundary_complex E R)),
      complex_precompose E i ∘ f = constant_map d K -> selected_test_vertices member f ->
      { g : TestMap K selected_fiber_complex | selected_fiber_inclusion ∘ g = f };
  }.

  Definition SelectedMappingComplexLifts {A R} (i : Hom A R) (d : Hom A X) (member : Hom R X -> Prop) : Prop :=
    forall K L (j : TestMap K L), probe_cofibration probes K L j ->
      forall v : TestMap K (boundary_complex E R), complex_precompose E i ∘ v = constant_map d K ->
      selected_test_vertices member v ->
      exists w : TestMap L (boundary_complex E R), w ∘ j = v /\ complex_precompose E i ∘ w = constant_map d L.

  Definition MappingComplexLifts {A R} (i : Hom A R) (d : Hom A X) : Prop :=
    SelectedMappingComplexLifts i d (fun _ => True).

  Theorem mapping_complex_lifts_from_trivial_fibration {A R} (i : Hom A R) (d : Hom A X)
    (F : MappingComplexFiber i d)
    (lifts : MappingBoundaryAcyclic probes (fiber_complex i d F)) :
    MappingComplexLifts i d.
  Proof.
    intros K L j is_cof v over _.
    destruct (fiber_factor i d F K v over) as [top restricts].
    assert (square : probe_terminal probes (fiber_complex i d F) ∘ top =
      probe_terminal probes L ∘ j).
    { now rewrite !terminal_precompose. }
    destruct (lifts K L j is_cof top (probe_terminal probes L) square) as [f [extends _]].
    exists (fiber_inclusion i d F ∘ f). split.
    - now rewrite <- mapping_comp_assoc, extends.
    - now rewrite mapping_comp_assoc, fiber_over_datum, constant_precompose.
  Qed.

  Theorem selected_mapping_complex_lifts_from_trivial_fibration {A R}
    (i : Hom A R) (d : Hom A X) (member : Hom R X -> Prop)
    (F : SelectedMappingComplexFiber i d member)
    (lifts : MappingBoundaryAcyclic probes (selected_fiber_complex i d member F)) :
    SelectedMappingComplexLifts i d member.
  Proof.
    intros K L j is_cof v over selected.
    destruct (selected_fiber_factor i d member F K v over selected) as [top restricts].
    assert (square : probe_terminal probes (selected_fiber_complex i d member F) ∘ top =
      probe_terminal probes L ∘ j).
    { now rewrite !terminal_precompose. }
    destruct (lifts K L j is_cof top (probe_terminal probes L) square) as [f [extends _]].
    exists (selected_fiber_inclusion i d member F ∘ f). split.
    - now rewrite <- mapping_comp_assoc, extends.
    - now rewrite mapping_comp_assoc, selected_fiber_over_datum, constant_precompose.
  Qed.

  Theorem selected_mapping_complex_vertex_exists {A R} (i : Hom A R) (d : Hom A X)
    (member : Hom R X -> Prop) (F : SelectedMappingComplexFiber i d member)
    (lifts : MappingBoundaryAcyclic probes (selected_fiber_complex i d member F)) :
    exists e : Hom R X, e ∘ i = d /\ member e.
  Proof.
    pose (top := probe_initial probes (selected_fiber_complex i d member F)).
    pose (j := probe_initial probes point).
    assert (square : probe_terminal probes (selected_fiber_complex i d member F) ∘ top =
      probe_terminal probes point ∘ j).
    { now rewrite !terminal_precompose. }
    destruct (lifts _ _ j (probe_empty_cofibration probes) top (probe_terminal probes point) square) as [f _].
    exists (vertex_map E (selected_fiber_inclusion i d member F ∘ f)). split.
    - pose proof (selected_fiber_over_datum i d member F) as over.
      apply (f_equal (fun g => g ∘ f)) in over.
      pose proof (complex_vertex_to_from E R (selected_fiber_inclusion i d member F ∘ f)) as vertex.
      rewrite <- mapping_comp_assoc, <- vertex, complex_vertex_precompose, constant_precompose in over.
      assert (unique : probe_terminal probes point = mapping_id S point).
      { symmetry. apply probe_terminal_unique. }
      unfold constant_map in over. rewrite unique, mapping_comp_id_right in over.
      apply (f_equal (vertex_map E)) in over. now rewrite !complex_vertex_from_to in over.
    - exact (selected_fiber_vertices i d member F f).
  Qed.

  Theorem mapping_complex_vertex_exists {A R} (i : Hom A R) (d : Hom A X) :
    MappingComplexLifts i d -> exists e : Hom R X, e ∘ i = d.
  Proof.
    intros lifts.
    pose (start := probe_initial probes (boundary_complex E R)).
    assert (over : complex_precompose E i ∘ start = constant_map d (probe_empty probes)).
    { transitivity (probe_initial probes (boundary_complex E A));
        [apply probe_initial_unique | symmetry; apply probe_initial_unique]. }
    destruct (lifts _ _ (probe_initial probes point) (probe_empty_cofibration probes) start over (fun _ => Logic.I))
      as [f [_ extends]].
    exists (vertex_map E f).
    unfold constant_map in extends.
    rewrite <- (complex_vertex_to_from E R f), complex_vertex_precompose in extends.
    assert (unique : probe_terminal probes point = mapping_id S point).
    { symmetry. apply probe_terminal_unique. }
    rewrite unique, mapping_comp_id_right in extends.
    apply (f_equal (vertex_map E)) in extends.
    now rewrite !complex_vertex_from_to in extends.
  Qed.

  Local Lemma interval_read_injective {A K}
    (f g : TestMap K (boundary_complex E (interval_object (tensor_interval A)))) :
    interval_read E f = interval_read E g -> f = g.
  Proof.
    intros equal. apply (f_equal (interval_write E)) in equal.
    now rewrite !interval_write_read in equal.
  Qed.

  Local Lemma complex_restrict_piece {A R B K} (i : Hom A R) (piece : Hom B A)
    (v : TestMap K (boundary_complex E R)) (d : Hom A X) :
    complex_precompose E i ∘ v = constant_map d K ->
    complex_precompose E (i ∘ piece) ∘ v = constant_map (d ∘ piece) K.
  Proof.
    intros over. rewrite complex_precompose_comp, <- mapping_comp_assoc, over.
    apply constant_restrict.
  Qed.

  Section EndpointStep.
    Context {A R} (i : Hom A R).
    Local Abbreviation A_interval := (tensor_interval A).
    Local Abbreviation R_interval := (tensor_interval R).
    Context (start : interval_start R_interval ∘ i = tensor_map A R i ∘ interval_start A_interval)
      (finish : interval_end R_interval ∘ i = tensor_map A R i ∘ interval_end A_interval).
    Context (P : EndpointPushout A_interval i).
    Local Abbreviation product := (endpoint_pushout_product A_interval R_interval i
      (tensor_map A R i) start finish P).

    Context (d : Hom A X) (s t : Hom R X) (h : Hom (endpoint_object P) X).
    Context (prescribed : h ∘ endpoint_prescribed P = d ∘ interval_collapse A_interval)
      (source : h ∘ endpoint_start P = s)
      (target : h ∘ endpoint_end P = t).

    Local Theorem endpoint_mapping_complex_lifts_with_selection
      (member : Hom R X -> Prop)
      (assemble_selected : forall K L (j : TestMap K L)
        (V : TestMap (interval_object (I K)) (boundary_complex E R)) hs ht,
        V ∘ interval_start (I K) = constant_map s K -> V ∘ interval_end (I K) = constant_map t K ->
        selected_test_vertices member
          (endpoint_assemble _ _ (probe_endpoint_pushout probes K L j) _
            V (constant_map s L) (constant_map t L) hs ht)) :
      SelectedMappingComplexLifts i d member -> MappingComplexLifts product h.
    Proof.
      intros lift K L j cof v over _.
      pose (V := interval_read E v).
      set (W := probe_endpoint_pushout probes K L j).
      pose (q := endpoint_pushout_product (I K) (I L) j (I_map K L j)
        (probe_interval_start probes K L j) (probe_interval_end probes K L j) W).
      (* Transpose the top of the new square. Its three pieces assemble
         on the pushout product of the probe cofibration with the
         endpoint inclusion. *)
      assert (base : complex_precompose E i ∘ V = constant_map d (interval_object (I K))).
      { pose proof (complex_restrict_piece product (endpoint_prescribed P) v h over) as same.
        unfold endpoint_pushout_product in same.
        rewrite endpoint_assemble_prescribed, prescribed in same.
        apply (f_equal (interval_read E)) in same.
        unfold constant_map in same.
        rewrite interval_read_precompose, interval_read_constant in same.
        exact same. }
      assert (vertex_start : V ∘ interval_start (I K) = constant_map s K).
      { unfold V. rewrite interval_read_start.
        pose proof (complex_restrict_piece product (endpoint_start P) v h over) as same.
        unfold endpoint_pushout_product in same.
        now rewrite endpoint_assemble_start, source in same. }
      assert (vertex_end : V ∘ interval_end (I K) = constant_map t K).
      { unfold V. rewrite interval_read_end.
        pose proof (complex_restrict_piece product (endpoint_end P) v h over) as same.
        unfold endpoint_pushout_product in same.
        now rewrite endpoint_assemble_end, target in same. }
      assert (over_start : s ∘ i = d).
      { rewrite <- source, <- mapping_comp_assoc, endpoint_overlap_start, mapping_comp_assoc, prescribed.
        now rewrite <- mapping_comp_assoc, interval_collapse_start, mapping_comp_id_right. }
      assert (over_end : t ∘ i = d).
      { rewrite <- target, <- mapping_comp_assoc, endpoint_overlap_end, mapping_comp_assoc, prescribed.
        now rewrite <- mapping_comp_assoc, interval_collapse_end, mapping_comp_id_right. }
      assert (match_start : constant_map s L ∘ j = V ∘ interval_start (I K)).
      { now rewrite constant_precompose, vertex_start. }
      assert (match_end : constant_map t L ∘ j = V ∘ interval_end (I K)).
      { now rewrite constant_precompose, vertex_end. }
      pose (top := endpoint_assemble _ _ W _ V (constant_map s L) (constant_map t L) match_start match_end).
      assert (top_over : complex_precompose E i ∘ top = constant_map d (endpoint_object W)).
      { apply (endpoint_ext _ _ W); rewrite <- !mapping_comp_assoc; unfold top.
        - now rewrite endpoint_assemble_prescribed, base, constant_precompose.
        - now rewrite endpoint_assemble_start, constant_restrict, over_start, constant_precompose.
        - now rewrite endpoint_assemble_end, constant_restrict, over_end, constant_precompose. }
      destruct (lift _ _ q (probe_endpoint_cofibration probes K L j cof) top top_over
        (assemble_selected K L j V match_start match_end vertex_start vertex_end))
        as [w [extends w_over]].
      exists (interval_write E w).
      assert (prescribed_part : w ∘ I_map K L j = V).
      { pose proof (f_equal (fun f => f ∘ endpoint_prescribed W) extends) as part.
        unfold q, endpoint_pushout_product, top in part.
        now rewrite <- mapping_comp_assoc, !endpoint_assemble_prescribed in part. }
      assert (start_part : w ∘ interval_start (I L) = constant_map s L).
      { pose proof (f_equal (fun f => f ∘ endpoint_start W) extends) as part.
        unfold q, endpoint_pushout_product, top in part.
        now rewrite <- mapping_comp_assoc, !endpoint_assemble_start in part. }
      assert (end_part : w ∘ interval_end (I L) = constant_map t L).
      { pose proof (f_equal (fun f => f ∘ endpoint_end W) extends) as part.
        unfold q, endpoint_pushout_product, top in part.
        now rewrite <- mapping_comp_assoc, !endpoint_assemble_end in part. }
      split.
      - apply interval_read_injective.
        now rewrite interval_read_probe, interval_read_write.
      - apply (complex_endpoint_ext E P); rewrite !mapping_comp_assoc, constant_restrict;
          rewrite <- complex_precompose_comp; unfold endpoint_pushout_product.
        + rewrite endpoint_assemble_prescribed, prescribed.
          apply interval_read_injective.
          unfold constant_map in w_over |- *.
          now rewrite interval_read_precompose, interval_read_constant, interval_read_write.
        + rewrite endpoint_assemble_start, source.
          now rewrite <- interval_read_start, interval_read_write.
        + rewrite endpoint_assemble_end, target.
          now rewrite <- interval_read_end, interval_read_write.
    Qed.

    Theorem endpoint_mapping_complex_lifts :
      MappingComplexLifts i d -> MappingComplexLifts product h.
    Proof. apply (endpoint_mapping_complex_lifts_with_selection (fun _ => True)); unfold selected_test_vertices; intros; exact Logic.I. Qed.

    Theorem endpoint_mapping_complex_lifts_from_selected
      (vertices : MappingBoundaryProbeVertices probes) (member : Hom R X -> Prop) :
      member s -> member t ->
      SelectedMappingComplexLifts i d member -> MappingComplexLifts product h.
    Proof.
      intros selected_s selected_t. apply (endpoint_mapping_complex_lifts_with_selection member).
      intros K L j V hs ht at_start at_end x.
      destruct (probe_endpoint_vertices probes vertices K L j x) as [[v on_side] | [[v on_start] | [v on_end]]].
      - rewrite on_side, mapping_comp_assoc, endpoint_assemble_prescribed.
        destruct (probe_interval_vertices probes vertices K v) as [[y from_start] | [y from_end]].
        + rewrite from_start, mapping_comp_assoc, at_start. now apply selected_constant.
        + rewrite from_end, mapping_comp_assoc, at_end. now apply selected_constant.
      - rewrite on_start, mapping_comp_assoc, endpoint_assemble_start. now apply selected_constant.
      - rewrite on_end, mapping_comp_assoc, endpoint_assemble_end. now apply selected_constant.
    Qed.
  End EndpointStep.
End Complexes.

Section PackageBoundaries.
  Context {C S : MappingCategory} (probes : @MappingBoundaryProbes S)
    (Z : @ShapeModelDiagram C).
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
    cofibration _ _ (endpoint_pushout_product (tensor_interval A) (tensor_interval R) i (tensor_map A R i)
      (tensor_start A R i) (tensor_end A R i) (endpoint_pushout A R i))).
  Context (map_sets : forall X, ShapeValuesAreSets (maps_into_diagram Z X)).
  Context (complexes : forall J : Shape, MappingBoundaryComplexes probes tensor_interval tensor_map (model_at Z J)).

  Local Arguments package_prescribed {_ _ _} _.
  Local Arguments package_whole {_ _ _} _.
  Local Arguments package_inclusion {_ _ _} _.
  Local Arguments package_data {_ _ _} _.
  Local Arguments package_datum {_ _ _} _.

  Local Abbreviation next := (next_mapping_package Z tensor_interval tensor_map tensor_start tensor_end
    endpoint_pushout cofibration endpoint_cofibration map_sets).
  Local Abbreviation after := (mapping_package_after Z tensor_interval tensor_map tensor_start tensor_end
    endpoint_pushout cofibration endpoint_cofibration map_sets).
  Local Abbreviation Extensions := (MappingPackageBoundaryExtensions Z tensor_interval tensor_map tensor_start
    tensor_end endpoint_pushout cofibration endpoint_cofibration map_sets).

  Local Definition package_lifts (h : MappingPackage Z cofibration) : Prop :=
    forall J (x : shape_value (package_data h) J),
      MappingComplexLifts probes tensor_interval tensor_map (complexes J) (package_inclusion h)
        (map_shape_value (package_datum h) J x).

  Local Lemma next_package_lifts (h : MappingPackage Z cofibration) :
    package_lifts h -> package_lifts (next h).
  Proof.
    intros lift J x.
    pose (A := package_prescribed h).
    pose (R := package_whole h).
    pose (i := package_inclusion h).
    pose (P := endpoint_pushout A R i).
    pose (d := pullback_datum (pullback_datum x)).
    pose (s := pullback_value (pullback_datum x)).
    pose (t := pullback_value (pullback_value x)).
    pose (datum := map_shape_value (package_datum (next h)) J x).
    refine (endpoint_mapping_complex_lifts probes tensor_interval tensor_map (complexes J) i
      (tensor_start A R i) (tensor_end A R i) P (map_shape_value (package_datum h) J d) s t datum _ _ _
      (lift J d)).
    - unfold datum. cbn [next_mapping_package package_datum endpoint_datum map_shape_value].
      unfold ShapeMappingEndpoints.endpoint_map. apply endpoint_assemble_prescribed.
    - unfold datum. cbn [next_mapping_package package_datum endpoint_datum map_shape_value].
      unfold ShapeMappingEndpoints.endpoint_map. apply endpoint_assemble_start.
    - unfold datum. cbn [next_mapping_package package_datum endpoint_datum map_shape_value].
      unfold ShapeMappingEndpoints.endpoint_map. apply endpoint_assemble_end.
  Qed.

  (* Starting with the empty boundary of the 0-cube, each descent
     through the package raises the probe dimension by one. *)
  Local Lemma mapping_package_lifts_after n :
    forall h : MappingPackage Z cofibration, package_lifts h -> package_lifts (after n h).
  Proof.
    induction n as [|n rec]; intros h lift.
    - exact lift.
    - apply rec. now apply next_package_lifts.
  Qed.

  Theorem mapping_package_boundary_extensions_from_trivial_fibers (h : MappingPackage Z cofibration)
    (F : forall J (x : shape_value (package_data h) J),
      MappingComplexFiber probes tensor_interval tensor_map (complexes J) (package_inclusion h)
        (map_shape_value (package_datum h) J x))
    (trivial : forall J x, MappingBoundaryAcyclic probes (fiber_complex probes tensor_interval tensor_map
        (complexes J) (package_inclusion h) (map_shape_value (package_datum h) J x) (F J x))) :
    Extensions h.
  Proof.
    intros n J x. apply (mapping_complex_vertex_exists probes tensor_interval tensor_map (complexes J)).
    apply (mapping_package_lifts_after n h).
    intros K d. exact (mapping_complex_lifts_from_trivial_fibration probes tensor_interval tensor_map
      (complexes K) (package_inclusion h) (map_shape_value (package_datum h) K d) (F K d) (trivial K d)).
  Qed.

  Definition extend_mapping_package_section_from_trivial_fibers :=
    fun excluded_middle describe_bool start_pushout M matching_lifts choose_map h F trivial prescription =>
      extend_mapping_package_section_by_classical_choice excluded_middle describe_bool Z
        tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout
        cofibration endpoint_cofibration M matching_lifts map_sets choose_map h
        (mapping_package_boundary_extensions_from_trivial_fibers h F trivial) prescription.

  Section SelectedPackageBoundaries.
    Context (vertices : MappingBoundaryProbeVertices probes) (h : MappingPackage Z cofibration).
    Local Abbreviation projection := (mapping_package_projection Z cofibration map_sets h).
    Local Abbreviation D := (package_data h).
    Local Abbreviation A := (package_prescribed h).
    Local Abbreviation R := (package_whole h).
    Local Abbreviation i := (package_inclusion h).
    Local Abbreviation d := (package_datum h).
    Local Abbreviation Vertices := (shape_pullback d (precompose_diagram_maps Z i) (map_sets A)).

    Context (member : forall J, shape_value Vertices J -> Prop).
    Context (stable : forall J K (f : ShapeMap J K) x, member K x -> member J (shape_restrict Vertices f x)).
    Context (irrelevant : forall J x (m m' : member J x), m = m').

    Definition mapping_package_member J (x : shape_value D J) (e : Hom R (model_at Z J)) : Prop :=
      exists over : e ∘ i = map_shape_value d J x,
        member J (Build_ShapePullbackValue d (precompose_diagram_maps Z i) J x e over).

    Local Abbreviation chosen_next := (next_selected_mapping_package Z tensor_interval tensor_map tensor_start
      tensor_end endpoint_pushout cofibration endpoint_cofibration map_sets h member stable irrelevant).

    Context (F : forall J (x : shape_value D J),
      SelectedMappingComplexFiber probes tensor_interval tensor_map (complexes J) i
        (map_shape_value d J x) (mapping_package_member J x)).
    Context (trivial : forall J x, MappingBoundaryAcyclic probes
      (selected_fiber_complex probes tensor_interval tensor_map (complexes J)
        i (map_shape_value d J x) (mapping_package_member J x) (F J x))).

    Theorem selected_mapping_package_centers_from_trivial_fibers :
      forall J (x : shape_value D J),
        exists v : shape_value Vertices J, map_shape_value projection J v = x /\ member J v.
    Proof.
      intros J x.
      destruct (selected_mapping_complex_vertex_exists probes tensor_interval tensor_map (complexes J)
        i (map_shape_value d J x) (mapping_package_member J x) (F J x) (trivial J x))
        as [e [_ [over chosen]]].
      exists (Build_ShapePullbackValue d (precompose_diagram_maps Z i) J x e over).
      split; [reflexivity | exact chosen].
    Qed.

    Theorem selected_mapping_package_boundary_extensions_from_trivial_fibers :
      Extensions chosen_next.
    Proof.
      intros n J x.
      apply (mapping_complex_vertex_exists probes tensor_interval tensor_map (complexes J)).
      apply (mapping_package_lifts_after n chosen_next).
      intros K y.
      pose (v := proj1_sig (pullback_datum y)).
      pose (w := proj1_sig (pullback_value y)).
      pose (base := pullback_datum v).
      pose (s := pullback_value v).
      pose (t := pullback_value w).
      pose (datum := map_shape_value (package_datum chosen_next) K y).
      refine (endpoint_mapping_complex_lifts_from_selected probes tensor_interval tensor_map (complexes K) i
        (tensor_start A R i) (tensor_end A R i) (endpoint_pushout A R i) (map_shape_value d K base)
        s t datum _ _ _ vertices (mapping_package_member K base) _ _ _).
      - unfold datum.
        cbn [next_selected_mapping_package next_mapping_package package_datum endpoint_datum
          compose_shape_presheaf_maps map_shape_value].
        unfold ShapeMappingEndpoints.endpoint_map. apply endpoint_assemble_prescribed.
      - unfold datum.
        cbn [next_selected_mapping_package next_mapping_package package_datum endpoint_datum
          compose_shape_presheaf_maps map_shape_value].
        unfold ShapeMappingEndpoints.endpoint_map. apply endpoint_assemble_start.
      - unfold datum.
        cbn [next_selected_mapping_package next_mapping_package package_datum endpoint_datum
          compose_shape_presheaf_maps map_shape_value].
        unfold ShapeMappingEndpoints.endpoint_map. apply endpoint_assemble_end.
      - unfold base, s.
        pose proof (proj2_sig (pullback_datum y)) as chosen.
        change (member K v) in chosen.
        destruct v as [value map over]. now exists over.
      - pose proof (pullback_over y) as equal.
        change (pullback_datum w = base) in equal.
        rewrite <- equal. unfold t.
        pose proof (proj2_sig (pullback_value y)) as chosen.
        change (member K w) in chosen.
        destruct w as [value map over]. now exists over.
      - exact (selected_mapping_complex_lifts_from_trivial_fibration probes tensor_interval tensor_map
          (complexes K) i (map_shape_value d K base) (mapping_package_member K base) (F K base) (trivial K base)).
    Qed.
    Definition extend_selected_mapping_package_section_from_trivial_fibers :=
      fun excluded_middle describe_bool start_pushout M matching_lifts choose_map saturated prescription =>
        extend_selected_mapping_package_section_by_classical_choice excluded_middle describe_bool Z
          tensor_interval tensor_map tensor_start tensor_end start_pushout endpoint_pushout
          cofibration endpoint_cofibration M matching_lifts map_sets choose_map h member stable irrelevant
          saturated selected_mapping_package_centers_from_trivial_fibers
          selected_mapping_package_boundary_extensions_from_trivial_fibers prescription.
  End SelectedPackageBoundaries.
End PackageBoundaries.
