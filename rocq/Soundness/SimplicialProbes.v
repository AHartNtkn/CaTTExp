(* The concrete probes used by ShapeMappingBoundary: the simplicial
   point, the empty simplicial set, and the cartesian interval. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn ShapeMappingBoundary
  ShapeMappingFiberKan SimplicialSets SimplicialSubsets SimplicialHorns SimplicialProducts SimplicialEndpointPushouts.

Definition simplicial_empty : SimplicialSet.
Proof.
  refine (Build_SimplicialSet (fun _ => Empty_set) (fun _ _ _ e => match e with end) _ _);
    intros; contradiction.
Defined.

Definition simplicial_initial X : SimplicialMap simplicial_empty X.
Proof.
  refine (Build_SimplicialMap simplicial_empty X (fun n e => match e with end) _).
  intros m n f e. destruct e.
Defined.

Lemma simplicial_initial_unique X (f : SimplicialMap simplicial_empty X) :
  f = simplicial_initial X.
Proof. apply simplicial_map_ext. intros n []. Qed.

Definition simplicial_cofibration {K L} (j : SimplicialMap K L) : Prop :=
  forall n (u v : simplices K n), simplicial_at j n u = simplicial_at j n v -> u = v.

Definition simplicial_probes : @MappingBoundaryProbes simplicial_category.
Proof.
  refine (@Build_MappingBoundaryProbes simplicial_category
    (standard_simplex 0) simplicial_terminal simplicial_terminal_unique
    simplicial_empty simplicial_initial simplicial_initial_unique simplicial_interval
    (fun _ _ j => simplicial_interval_map j)
    (fun _ _ j => simplicial_interval_end_natural j false)
    (fun _ _ j => simplicial_interval_end_natural j true)
    (fun _ _ j => simplicial_endpoint_pushout j)
    (fun _ _ j => simplicial_cofibration j) _ _).
  - intros n [].
  - intros K L j cof. rewrite simplicial_endpoint_pushout_map_comparison.
    exact (simplicial_endpoint_pushout_levelwise_injective j cof).
Defined.

Definition simplicial_probe_vertices : MappingBoundaryProbeVertices simplicial_probes.
Proof.
  constructor.
  - intros K v. destruct (simplicial_interval_vertex K v) as [[|] [x equal]].
    + right. now exists x.
    + left. now exists x.
  - intros K L j P v. destruct (simplicial_endpoint_pushout_vertex j v) as [[|] [x equal]].
    + right. right. now exists x.
    + right. left. now exists x.
Defined.

Theorem simplicial_horn_probe_vertices_reachable n (i : SimplexVertex (S n)) :
  MappingProbeVerticesReachable simplicial_probes (standard_horn_inclusion i).
Proof.
  intros v. destruct (standard_horn_vertices_reachable n i v) as [included | [u [e ends]]].
  - left. exact included.
  - right. exists u, (simplicial_comp e (simplicial_second (standard_simplex 0) (standard_simplex 1))).
    change ((simplicial_comp (simplicial_comp e (simplicial_second (standard_simplex 0) (standard_simplex 1))) (simplicial_interval_end_map (standard_simplex 0) false) =
      simplicial_comp (standard_horn_inclusion i) u /\
      simplicial_comp (simplicial_comp e (simplicial_second (standard_simplex 0) (standard_simplex 1))) (simplicial_interval_end_map (standard_simplex 0) true) = v) \/
      (simplicial_comp (simplicial_comp e (simplicial_second (standard_simplex 0) (standard_simplex 1))) (simplicial_interval_end_map (standard_simplex 0) true) =
      simplicial_comp (standard_horn_inclusion i) u /\
      simplicial_comp (simplicial_comp e (simplicial_second (standard_simplex 0) (standard_simplex 1))) (simplicial_interval_end_map (standard_simplex 0) false) = v)).
    assert (first : forall b, simplicial_comp
      (simplicial_comp e (simplicial_second (standard_simplex 0) (standard_simplex 1)))
      (simplicial_interval_end_map (standard_simplex 0) b) =
      simplicial_comp e (if b then standard_interval_end else standard_interval_start)).
    { intros b. apply simplicial_map_ext. intros m x.
      assert (identity : simplicial_at (simplicial_terminal (standard_simplex 0)) m x = x).
      { pose proof (simplicial_terminal_unique (standard_simplex 0) (simplicial_id (standard_simplex 0))) as unique.
        symmetry. exact (f_equal (fun u => simplicial_at u m x) unique). }
      cbn. change (simplicial_at e m (simplicial_at (if b then standard_interval_end else standard_interval_start)
        m (simplicial_at (simplicial_terminal (standard_simplex 0)) m x)) =
        simplicial_at e m (simplicial_at (if b then standard_interval_end else standard_interval_start) m x)).
      now rewrite identity. }
    now rewrite !first.
Qed.

Theorem simplicial_standard_horn_cofibration n (i : SimplexVertex (S n)) :
  simplicial_cofibration (standard_horn_inclusion i).
Proof.
  intros m x y equal. apply simplicial_subset_element_ext. exact equal.
Qed.
