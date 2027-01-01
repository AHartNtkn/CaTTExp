(* The pointwise Kan lifting argument from Corollary 3 of
   multimap-presentation.md, with arbitrary simplicial probes. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingBoundary.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.
Local Arguments interval_end {_ _} _.
Local Arguments interval_start {_ _} _.

Section Tensor.
  Context {C S : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).
  Local Abbreviation Test := (mapping_object S).
  Local Abbreviation TestMap := (mapping_hom S).

  Context (probes : @MappingBoundaryProbes S)
    (interval : forall A : Ob, @MappingInterval C A)
    (interval_map : forall A R : Ob, Hom A R ->
      Hom (interval_object (interval A)) (interval_object (interval R)))
    (X : Ob) (complexes : MappingBoundaryComplexes probes interval interval_map X).
  Local Abbreviation Map := (boundary_complex probes interval interval_map X complexes).
  Local Abbreviation restrict := (complex_precompose probes interval interval_map X complexes).

  (* Only separately natural transposition is needed. The interval
     instance is the adjunction used in ShapeMappingBoundary. *)
  Record MappingProbeTensor := {
    probe_tensor_object : Ob -> Test -> Ob;
    tensor_domain_map : forall {A R K}, Hom A R ->
      Hom (probe_tensor_object A K) (probe_tensor_object R K);
    tensor_probe_map : forall {A K L}, TestMap K L ->
      Hom (probe_tensor_object A K) (probe_tensor_object A L);
    tensor_transpose : forall {A K}, Hom (probe_tensor_object A K) X -> TestMap K (Map A);
    tensor_untranspose : forall {A K}, TestMap K (Map A) -> Hom (probe_tensor_object A K) X;
    tensor_transpose_to_from : forall A K (f : TestMap K (Map A)),
      tensor_transpose (tensor_untranspose f) = f;
    tensor_transpose_from_to : forall A K (f : Hom (probe_tensor_object A K) X),
      tensor_untranspose (tensor_transpose f) = f;
    tensor_transpose_domain : forall A R K (i : Hom A R)
      (f : Hom (probe_tensor_object R K) X),
      tensor_transpose (f ∘ tensor_domain_map i) = restrict i ∘ tensor_transpose f;
    tensor_transpose_probe : forall A K L (j : TestMap K L)
      (f : Hom (probe_tensor_object A L) X),
      tensor_transpose (f ∘ tensor_probe_map j) = tensor_transpose f ∘ j;
  }.

  Context (T : MappingProbeTensor).
  Local Arguments tensor_domain_map _ {_ _ _} _.
  Local Arguments tensor_probe_map _ {_ _ _} _.
  Local Arguments tensor_transpose _ {_ _} _.
  Local Arguments tensor_untranspose _ {_ _} _.
  Local Abbreviation tensor := (probe_tensor_object T).
  Local Abbreviation transpose := (tensor_transpose T).
  Local Abbreviation untranspose := (tensor_untranspose T).

  Section PushoutProduct.
    Context {A R : Ob} {K L : Test} (i : Hom A R) (j : TestMap K L).

    Record MappingProbePushout := {
      probe_pushout_object : Ob;
      probe_pushout_domain : Hom (tensor A L) probe_pushout_object;
      probe_pushout_codomain : Hom (tensor R K) probe_pushout_object;
      probe_pushout_overlap : probe_pushout_domain ∘ tensor_probe_map T j =
        probe_pushout_codomain ∘ tensor_domain_map T i;
      probe_pushout_assemble : forall Y (u : Hom (tensor A L) Y) (v : Hom (tensor R K) Y),
        u ∘ tensor_probe_map T j = v ∘ tensor_domain_map T i -> Hom probe_pushout_object Y;
      probe_pushout_assemble_domain : forall Y u v same,
        probe_pushout_assemble Y u v same ∘ probe_pushout_domain = u;
      probe_pushout_assemble_codomain : forall Y u v same,
        probe_pushout_assemble Y u v same ∘ probe_pushout_codomain = v;
    }.

    Context (P : MappingProbePushout)
      (commute : tensor_domain_map T i ∘ tensor_probe_map T j =
        tensor_probe_map T j ∘ tensor_domain_map T i).

    Definition mapping_probe_pushout_product : Hom (probe_pushout_object P) (tensor R L) :=
      probe_pushout_assemble P _ (tensor_domain_map T i) (tensor_probe_map T j) commute.

    (* For a fibrant X and an acyclic cofibration j, SM7 says that the
       pushout product on the left is an acyclic cofibration. *)
    Theorem mapping_precompose_lifts_against_probe
      (terminal : Ob) (to_terminal : forall Y, Hom Y terminal)
      (terminal_unique : forall Y (f : Hom Y terminal), f = to_terminal Y) :
      MappingRightLiftingProperty mapping_probe_pushout_product (to_terminal X) ->
      MappingRightLiftingProperty j (restrict i).
    Proof.
      intros lift v u square.
      assert (agree : untranspose u ∘ tensor_probe_map T j =
        untranspose v ∘ tensor_domain_map T i).
      { assert (same : transpose (untranspose u ∘ tensor_probe_map T j) =
          transpose (untranspose v ∘ tensor_domain_map T i)).
        { rewrite tensor_transpose_probe, tensor_transpose_domain, !tensor_transpose_to_from.
          symmetry. exact square. }
        apply (f_equal untranspose) in same.
        now rewrite !tensor_transpose_from_to in same. }
      pose (top := probe_pushout_assemble P X (untranspose u) (untranspose v) agree).
      assert (over : to_terminal X ∘ top = to_terminal (tensor R L) ∘ mapping_probe_pushout_product).
      { now rewrite (terminal_unique _ (to_terminal X ∘ top)),
          (terminal_unique _ (to_terminal (tensor R L) ∘ mapping_probe_pushout_product)). }
      destruct (lift top (to_terminal (tensor R L)) over) as [w [extends _]].
      exists (transpose w). split.
      - rewrite <- tensor_transpose_probe.
        pose proof (f_equal (fun f => f ∘ probe_pushout_codomain P) extends) as same.
        unfold mapping_probe_pushout_product in same.
        rewrite <- mapping_comp_assoc, !probe_pushout_assemble_codomain in same.
        rewrite same. unfold top. now rewrite probe_pushout_assemble_codomain, tensor_transpose_to_from.
      - rewrite <- tensor_transpose_domain.
        pose proof (f_equal (fun f => f ∘ probe_pushout_domain P) extends) as same.
        unfold mapping_probe_pushout_product in same.
        rewrite <- mapping_comp_assoc, !probe_pushout_assemble_domain in same.
        rewrite same. unfold top. now rewrite probe_pushout_assemble_domain, tensor_transpose_to_from.
    Qed.
  End PushoutProduct.
End Tensor.

Section ProbeLifting.
  Context {S : MappingCategory} (probes : @MappingBoundaryProbes S).
  Local Abbreviation Test := (mapping_object S).
  Local Abbreviation TestMap := (mapping_hom S).

  Local Lemma lift_probe_over_vertex {B E F K L : Test} (j : TestMap K L)
    (restrict : TestMap E B) (include_fiber : TestMap F E)
    (datum : TestMap (probe_point probes) B)
    (over : restrict ∘ include_fiber = datum ∘ probe_terminal probes F)
    (lift : MappingRightLiftingProperty j restrict) (v : TestMap K F) :
    exists w : TestMap L E, w ∘ j = include_fiber ∘ v /\
      restrict ∘ w = datum ∘ probe_terminal probes L.
  Proof.
    apply (lift (include_fiber ∘ v) (datum ∘ probe_terminal probes L)).
    rewrite mapping_comp_assoc, over, <- !mapping_comp_assoc.
    f_equal. now rewrite (probe_terminal_unique probes _ (probe_terminal probes F ∘ v)),
      (probe_terminal_unique probes _ (probe_terminal probes L ∘ j)).
  Qed.
End ProbeLifting.

Section FiberLifting.
  Context {C S : MappingCategory} (probes : @MappingBoundaryProbes S)
    (interval : forall A : mapping_object C, MappingInterval A)
    (interval_map : forall A R, mapping_hom C A R ->
      mapping_hom C (interval_object (interval A)) (interval_object (interval R)))
    {X : mapping_object C} (complexes : MappingBoundaryComplexes probes interval interval_map X)
    {A R : mapping_object C} (i : mapping_hom C A R) (d : mapping_hom C A X).

  Local Abbreviation restrict := (complex_precompose probes interval interval_map X complexes i).
  Local Abbreviation datum := (complex_vertex probes interval interval_map X complexes d).
  Local Abbreviation point := (probe_point probes).
  Local Abbreviation Test := (mapping_object S).
  Local Abbreviation TestMap := (mapping_hom S).
  Local Abbreviation complex := (boundary_complex probes interval interval_map X complexes R).

  Section WholeFiber.
    Context (F : MappingComplexFiber probes interval interval_map complexes i d).
    Local Abbreviation fiber := (fiber_complex probes interval interval_map complexes i d F).
    Local Abbreviation include_fiber := (fiber_inclusion probes interval interval_map complexes i d F).

    (* The fiber's inclusion is monic by the pullback universal
       property. Factorization alone does not determine a pullback. *)
    Theorem mapping_fiber_lifts_against_probe {K L : Test} (j : TestMap K L)
      (fiber_monic : forall B (u v : TestMap B fiber),
        include_fiber ∘ u = include_fiber ∘ v -> u = v) :
      MappingRightLiftingProperty j restrict ->
      MappingRightLiftingProperty j (probe_terminal probes fiber).
    Proof.
      intros lift v bottom _.
      destruct (lift_probe_over_vertex probes j restrict include_fiber datum
        (fiber_over_datum probes interval interval_map complexes i d F) lift v) as [w [extends same]].
      destruct (fiber_factor probes interval interval_map complexes i d F L w same)
        as [u factors].
      exists u. split.
      - apply fiber_monic. now rewrite mapping_comp_assoc, factors, extends.
      - now rewrite (probe_terminal_unique probes _ (probe_terminal probes fiber ∘ u)),
          (probe_terminal_unique probes _ bottom).
    Qed.
  End WholeFiber.

  Section SelectedFiber.
    Context (member : mapping_hom C R X -> Prop)
      (F : SelectedMappingComplexFiber probes interval interval_map complexes i d member).
    Local Abbreviation fiber :=
      (selected_fiber_complex probes interval interval_map complexes i d member F).
    Local Abbreviation include_fiber :=
      (selected_fiber_inclusion probes interval interval_map complexes i d member F).
    Local Abbreviation value := (vertex_map probes interval interval_map X complexes (A := R)).
    Local Abbreviation I := (probe_interval probes point).
    Local Abbreviation interval_test := (interval_object I).
    Local Abbreviation start := (interval_start I).
    Local Abbreviation finish := (interval_end I).

    (* In a horn of dimension at least two every vertex is present.
       In dimension one the single edge connects the two vertices. *)
    Definition MappingProbeVerticesReachable {K L : Test} (j : TestMap K L) : Prop :=
      forall y : TestMap point L,
        (exists x : TestMap point K, y = j ∘ x) \/
        (exists (x : TestMap point K) (e : TestMap interval_test L),
          (e ∘ start = j ∘ x /\ e ∘ finish = y) \/
          (e ∘ finish = j ∘ x /\ e ∘ start = y)).

    Theorem selected_mapping_fiber_lifts_against_probe {K L : Test} (j : TestMap K L)
      (reach : MappingProbeVerticesReachable j)
      (stable : forall e : TestMap interval_test complex,
        restrict ∘ e = datum ∘ probe_terminal probes interval_test ->
        (member (value (e ∘ start)) <-> member (value (e ∘ finish))))
      (fiber_monic : forall B (u v : TestMap B fiber),
        include_fiber ∘ u = include_fiber ∘ v -> u = v) :
      MappingRightLiftingProperty j restrict ->
      MappingRightLiftingProperty j (probe_terminal probes fiber).
    Proof.
      intros lift v bottom _.
      destruct (lift_probe_over_vertex probes j restrict include_fiber datum
        (selected_fiber_over_datum probes interval interval_map complexes i d member F) lift v)
        as [w [extends same]].
      assert (at_image : forall x : TestMap point K, member (value (w ∘ (j ∘ x)))).
      { intros x. rewrite !mapping_comp_assoc, extends, <- mapping_comp_assoc.
        apply selected_fiber_vertices. }
      assert (all : forall y : TestMap point L, member (value (w ∘ y))).
      { intros y. destruct (reach y) as [[x ->] | [x [e ends]]].
        - apply at_image.
        - assert (over : restrict ∘ (w ∘ e) = datum ∘ probe_terminal probes interval_test).
          { rewrite mapping_comp_assoc, same, <- mapping_comp_assoc.
            now rewrite (probe_terminal_unique probes _ (probe_terminal probes L ∘ e)). }
          specialize (stable (w ∘ e) over).
          rewrite <- !mapping_comp_assoc in stable.
          destruct ends as [[at_start at_end] | [at_end at_start]];
            rewrite at_start, at_end in stable.
          + apply stable. apply at_image.
          + apply stable. apply at_image. }
      destruct (selected_fiber_factor probes interval interval_map complexes i d member F L w same all)
        as [u factors].
      exists u. split.
      - apply fiber_monic. now rewrite mapping_comp_assoc, factors, extends.
      - now rewrite (probe_terminal_unique probes _ (probe_terminal probes fiber ∘ u)),
          (probe_terminal_unique probes _ bottom).
    Qed.
  End SelectedFiber.
End FiberLifting.
