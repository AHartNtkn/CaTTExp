(* Vertices of a simplicial horn, using the vertex readout of a
   representable simplex and the face readout of its horn. *)
From Stdlib Require Import Lia.
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingBoundary ShapeMappingFiberKan.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.
Local Arguments interval_start {_ _} _.
Local Arguments interval_end {_ _} _.

Section HornVertices.
  Context {S : MappingCategory} (probes : @MappingBoundaryProbes S).
  Local Abbreviation Test := (mapping_object S).
  Local Abbreviation TestMap := (mapping_hom S).
  Local Abbreviation point := (probe_point probes).
  Local Abbreviation I := (probe_interval probes point).

  Lemma simplex_horn_has_face_containing_vertex n i v :
    2 <= n -> exists k, k <= n /\ k <> i /\ k <> v.
  Proof.
    intros large.
    destruct i as [|[|i]], v as [|[|v]].
    all: first [exists 0; lia | exists 1; lia | exists 2; lia].
  Qed.

  Context {H D : Test} (j : TestMap H D).

  Theorem higher_simplicial_horn_vertices_reachable n i
    (large : 2 <= n)
    (vertex_index : TestMap point D -> nat)
    (face_contains : forall (v : TestMap point D) k,
      k <= n -> k <> i -> k <> vertex_index v -> exists u : TestMap point H, v = j ∘ u) :
    MappingProbeVerticesReachable probes j.
  Proof.
    intros v. left.
    destruct (simplex_horn_has_face_containing_vertex n i (vertex_index v) large)
      as [k [bound [not_missing contains]]].
    now apply (face_contains v k).
  Qed.

  Theorem one_simplicial_horn_vertices_reachable
    (edge : TestMap (interval_object I) D)
    (all_vertices : forall v : TestMap point D, v = edge ∘ interval_start I \/ v = edge ∘ interval_end I)
    (included_vertex : TestMap point H)
    (included_end : j ∘ included_vertex = edge ∘ interval_start I \/
      j ∘ included_vertex = edge ∘ interval_end I) :
    MappingProbeVerticesReachable probes j.
  Proof.
    intros v. destruct (all_vertices v) as [-> | ->]; destruct included_end as [start | finish].
    - left. now exists included_vertex.
    - right. exists included_vertex, edge. right. now split.
    - right. exists included_vertex, edge. left. now split.
    - left. now exists included_vertex.
  Qed.
End HornVertices.
