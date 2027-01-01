(* The horn Λⁱ[n] as the union of the faces other than face i. A
   simplex lies in that union when its monotone map omits a vertex
   other than i. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp.Soundness Require Import SimplicialSets SimplicialSubsets ShapeMappingHornVertices.

Lemma simplex_vertex_map_at n (v : SimplexMap 0 n) :
  simplex_vertex_map n (simplex_at v simplex_zero) = v.
Proof.
  apply simplex_map_ext. intros x.
  replace x with simplex_zero by (apply simplex_vertex_ext; destruct x; cbn; lia).
  reflexivity.
Qed.

Section Horn.
  Context {n : nat} (i : SimplexVertex n).

  Definition horn_contains m (a : SimplexMap m n) : Prop :=
    exists k : SimplexVertex n, k <> i /\ forall x, simplex_at a x <> k.

  Lemma horn_contains_restrict l m (f : SimplexMap l m) a :
    horn_contains m a -> horn_contains l (simplex_comp a f).
  Proof. intros [k [different omitted]]. exists k. split; [exact different|]. intros x. apply omitted. Qed.

  Definition standard_horn := @simplicial_subset (standard_simplex n) horn_contains horn_contains_restrict.
  Definition standard_horn_inclusion := @simplicial_subset_inclusion (standard_simplex n) horn_contains horn_contains_restrict.

  Lemma standard_horn_vertex_included (v : SimplicialMap (standard_simplex 0) (standard_simplex n))
    (k : SimplexVertex n) :
    k <> i -> k <> simplex_at (map_to_simplex _ _ v) simplex_zero ->
    exists u, v = simplicial_comp standard_horn_inclusion u.
  Proof.
    intros different omitted.
    assert (in_horn : horn_contains 0 (map_to_simplex _ _ v)).
    { exists k. split; [exact different|].
      intros x. replace x with simplex_zero by (apply simplex_vertex_ext; destruct x; cbn; lia).
      congruence. }
    exists (simplex_to_map standard_horn 0 (exist _ _ in_horn)).
    transitivity (simplex_to_map (standard_simplex n) 0 (map_to_simplex _ _ v)).
    - symmetry. apply map_to_simplex_to_map.
    - apply simplicial_map_ext. reflexivity.
  Qed.

  Theorem higher_standard_horn_all_vertices (large : 2 <= n)
    (v : SimplicialMap (standard_simplex 0) (standard_simplex n)) :
    exists u, v = simplicial_comp standard_horn_inclusion u.
  Proof.
    destruct (simplex_horn_has_face_containing_vertex n (proj1_sig i)
      (proj1_sig (simplex_at (map_to_simplex _ _ v) simplex_zero)) large)
      as [k [bound [different omitted]]].
    apply (standard_horn_vertex_included v (exist _ k bound)); intros equal.
    - apply different. exact (f_equal (@proj1_sig nat _) equal).
    - apply omitted. exact (f_equal (@proj1_sig nat _) equal).
  Qed.
End Horn.

Definition simplex_first : SimplexVertex 1 := exist _ 0 (Nat.le_0_l 1).
Definition simplex_last : SimplexVertex 1 := exist _ 1 (Nat.le_refl 1).
Definition standard_interval_start := simplex_to_map (standard_simplex 1) 0 (simplex_vertex_map 1 simplex_first).
Definition standard_interval_end := simplex_to_map (standard_simplex 1) 0 (simplex_vertex_map 1 simplex_last).

Lemma standard_interval_vertices (v : SimplicialMap (standard_simplex 0) (standard_simplex 1)) :
  v = standard_interval_start \/ v = standard_interval_end.
Proof.
  assert (read : v = simplex_to_map (standard_simplex 1) 0
    (simplex_vertex_map 1 (simplex_at (map_to_simplex _ _ v) simplex_zero))).
  { rewrite simplex_vertex_map_at. symmetry. apply map_to_simplex_to_map. }
  destruct (simplex_at (map_to_simplex _ _ v) simplex_zero) as [[|k] bound] in read.
  - left. rewrite read. unfold standard_interval_start. f_equal. f_equal. apply simplex_vertex_ext. reflexivity.
  - right. rewrite read. unfold standard_interval_end. f_equal. f_equal. apply simplex_vertex_ext. cbn. lia.
Qed.

Lemma one_standard_horn_includes_endpoint (i : SimplexVertex 1) :
  exists u, simplicial_comp (standard_horn_inclusion i) u = standard_interval_start \/
    simplicial_comp (standard_horn_inclusion i) u = standard_interval_end.
Proof.
  assert (i = simplex_first \/ i = simplex_last) as end_at.
  { destruct i as [[|k] bound].
    - left. apply simplex_vertex_ext. reflexivity.
    - right. apply simplex_vertex_ext. cbn in *. lia. }
  destruct end_at as [-> | ->].
  - destruct (standard_horn_vertex_included simplex_first standard_interval_start simplex_last)
      as [u equal].
    + discriminate.
    + unfold standard_interval_start. rewrite simplex_to_map_to_simplex. discriminate.
    + exists u. left. symmetry. exact equal.
  - destruct (standard_horn_vertex_included simplex_last standard_interval_end simplex_first)
      as [u equal].
    + discriminate.
    + unfold standard_interval_end. rewrite simplex_to_map_to_simplex. discriminate.
    + exists u. right. symmetry. exact equal.
Qed.

Theorem standard_horn_vertices_reachable n (i : SimplexVertex (S n))
  (v : SimplicialMap (standard_simplex 0) (standard_simplex (S n))) :
  (exists u, v = simplicial_comp (standard_horn_inclusion i) u) \/
  (exists u (edge : SimplicialMap (standard_simplex 1) (standard_simplex (S n))),
    (simplicial_comp edge standard_interval_start = simplicial_comp (standard_horn_inclusion i) u /\
      simplicial_comp edge standard_interval_end = v) \/
    (simplicial_comp edge standard_interval_end = simplicial_comp (standard_horn_inclusion i) u /\
      simplicial_comp edge standard_interval_start = v)).
Proof.
  destruct n as [|n].
  - assert (identity_start : simplicial_comp (simplicial_id (standard_simplex 1)) standard_interval_start =
      standard_interval_start) by (apply simplicial_map_ext; reflexivity).
    assert (identity_end : simplicial_comp (simplicial_id (standard_simplex 1)) standard_interval_end =
      standard_interval_end) by (apply simplicial_map_ext; reflexivity).
    destruct (one_standard_horn_includes_endpoint i) as [u included].
    destruct (standard_interval_vertices v) as [-> | ->]; destruct included as [start | finish].
    + left. now exists u.
    + right. exists u, (simplicial_id (standard_simplex 1)). right. rewrite identity_end, identity_start. now split.
    + right. exists u, (simplicial_id (standard_simplex 1)). left. rewrite identity_start, identity_end. now split.
    + left. now exists u.
  - left. apply higher_standard_horn_all_vertices. lia.
Qed.
