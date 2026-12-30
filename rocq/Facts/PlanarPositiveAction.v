(* Decode the image of each basis generator in a fixed target component. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation ZArith.BinInt.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarMaps PlanarPieces PlanarComplexOrder
  PositiveTransport.
From CaTTExp.Facts Require Import GeneratorGapUniqueness KernelChainBridge PieceFillers PlanarImageRows
  ImageBoundary ImageNodeBoundary PlanarCellImage CellImageBoundary PlanarMapSubstitution
  MapPreservingImageAssignment PlanarSemanticAction.
Import ListNotations.
Local Close Scope Z_scope.

Section ComponentMap.
Context (D E : look) (T U S V : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (assignment : planar_assignment D E xs ys rho v).
Context (g : nat).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation typed' := (proj1 (connected_subtree_properties E U V cut') target).
Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation L := (piece_complex E V typed' g).
Context (component : piece_components D S typed g) (component' : piece_components E V typed' g).
Local Definition reads a := piece_basis_generator D S typed g component a.
Local Definition related a G := generator_realizes_piece E V typed' g G component' a.
Local Definition source_related a G := generator_realizes_piece D S typed g G component a.
Local Abbreviation maps := (planar_assignment_maps D E xs ys rho v assignment).
Local Abbreviation generators := (map_preserving_generators D xs E ys rho v maps).

Context (localized : forall a : dc_basis K, exists bs, Forall2 related bs (image v (reads a))).

Definition planar_positive_basis_action (a : dc_basis K) : list (dc_basis L) :=
  decode_piece_row E V typed' g component' (image v (reads a)).

Local Lemma cut_distinct : NoDup (tree_vars S).
Proof. exact (connected_subtree_survivors_nodup S T xs cut names distinct). Qed.
Local Lemma cut_distinct' : NoDup (tree_vars V).
Proof. exact (connected_subtree_survivors_nodup V U ys cut' names' distinct'). Qed.

Lemma planar_positive_basis_action_reads a :
  Forall2 related (planar_positive_basis_action a) (image v (reads a)).
Proof. apply decode_piece_row_realizes; [exact cut_distinct'|apply localized]. Qed.

Local Lemma read_spec a : source_related a (reads a).
Proof. apply piece_basis_generator_spec, cut_distinct. Qed.

Local Lemma read_piece a : piece D xs (reads a) (tree_inputs S) (root S) /\ stands D g 0 (reads a).
Proof.
  eapply (proj2 (connected_piece_generator_realization D xs T S ambient typed g _ names distinct cut)).
  exists component, a. exact (read_spec a).
Qed.

Local Lemma source_related_reads a G : source_related a G -> reads a = G.
Proof.
  intro named. eapply generator_realization_unique_generator; [apply read_spec|exact named].
Qed.

Local Lemma planar_positive_basis_action_chain bs z :
  Forall2 source_related bs z ->
  Forall2 related (flat_map planar_positive_basis_action bs) (flat_map (image v) z).
Proof.
  induction 1 as [|a G bs z same tail IH]; [constructor|].
  cbn [flat_map]. rewrite <- (source_related_reads a G same).
  now apply Forall2_app; [apply planar_positive_basis_action_reads|].
Qed.

Local Lemma image_basis_degree a :
  Forall (fun G => degree E G = dc_degree a) (image v (reads a)).
Proof.
  pose proof (read_piece a) as [formed gap].
  pose proof (image_generator_formed D E xs ys rho v generators g 0 _ _ _ formed gap) as images.
  eapply Forall_impl; [|exact images]. intros G [_ [degree _]].
  rewrite degree. symmetry.
  exact (proj2 (proj2 (generator_realization_facts D S typed g (reads a) component a (read_spec a)))).
Qed.

Local Lemma image_basis_aug a : positive_test planar_positive_basis_action dc_augmentation a = dc_augmentation a.
Proof.
  destruct (Nat.eq_dec (dc_degree a) 0) as [zero|positive].
  - assert (source : is_map D xs (tree_inputs S) (root S) [reads a]).
    { exists (reads a). split; [reflexivity|]. split; [apply read_piece|].
      rewrite <- zero.
      symmetry. exact (proj2 (proj2 (generator_realization_facts D S typed g (reads a)
        component a (read_spec a)))). }
    pose proof (map_image_preserves D E xs ys rho v (map_preserving_maps D xs E ys rho v maps)
      _ _ _ source) as formed.
    destruct formed as (G & singleton & _ & grade). cbn [flat_map] in singleton.
    rewrite app_nil_r in singleton.
    pose proof (planar_positive_basis_action_reads a) as read. rewrite singleton in read.
    inversion read as [|b ? bs ? represented tail]; subst.
    inversion tail; subst.
    assert (degree_b : dc_degree b = 0).
    { rewrite <- grade. exact (proj2 (proj2 (generator_realization_facts E V typed' g G component'
        b represented))). }
    unfold positive_test. rewrite <- H, evaluate_positive_cons. cbn. rewrite BinInt.Z.add_0_r.
    now rewrite (piece_zero_augmentation E V typed' g b degree_b), (piece_zero_augmentation D S typed g a zero).
  - rewrite dc_augmentation_degree by exact positive.
    pose proof (planar_positive_basis_action_reads a) as read.
    pose proof (image_basis_degree a) as grade.
    unfold positive_test.
    induction read as [|b G bs z represented tail IH]; [reflexivity|].
    inversion grade as [|? ? right rest]; subst.
    rewrite evaluate_positive_cons, IH by exact rest.
    rewrite dc_augmentation_degree; [reflexivity|].
    rewrite (proj2 (proj2 (generator_realization_facts E V typed' g G component' b represented))), right.
    exact positive.
Qed.

Theorem planar_positive_basis_action_is_chain_map :
  positive_chain_map K L planar_positive_basis_action.
Proof.
  constructor; [|exact image_basis_aug|].
  - intros a.
    pose proof (planar_positive_basis_action_reads a) as read.
    pose proof (image_basis_degree a) as grade.
    induction read as [|b G bs z represented tail IH]; [constructor|].
    inversion grade as [|? ? degree rest]; subst.
    constructor; [|now apply IH].
    now rewrite (proj2 (proj2 (generator_realization_facts E V typed' g G component' b represented))).
  - intros a test.
    destruct (PieceFillers.component_boundary D T S ambient cut xs names distinct
      g component a (reads a) (read_spec a)) as (ps & ns & pos & neg & delta).
    pose proof (planar_positive_basis_action_chain ps _ pos) as target_pos.
    pose proof (planar_positive_basis_action_chain ns _ neg) as target_neg.
    pose proof (planar_positive_basis_action_reads a) as target_row.
    assert (boundary_L : forall b G, related b G -> generator_boundary_matches E L related b G).
    { intros. eapply PieceFillers.component_boundary; eassumption. }
    assert (basis_eq : forall b b' G, related b G -> related b' G -> b = b').
    { intros b b' G r s. exact (proj2 (generator_realization_unique_pair E V typed' g G
        component' b component' b' r s)). }
    assert (generator_eq : forall b G G', related b G -> related b G' -> G = G').
    { intros. eapply generator_realization_unique_generator; eassumption. }
    assert (balance : Permutation
      (part E false (image v (reads a)) ++ flat_map (image v) (part D true [reads a]))
      (part E true (image v (reads a)) ++ flat_map (image v) (part D false [reads a]))).
    { assert (boundary : image_generator_boundary D E v (reads a)).
      { destruct (read_piece a) as [formed gap].
        eapply (image_piece_boundary D E xs ys rho v generators
          (planar_assignment_boundary D E xs ys rho v assignment)); eassumption. }
      pose proof (image_boundary_balance D E v [reads a] (part D true [reads a])
        (part D false [reads a])) as perm.
      specialize (perm ltac:(now repeat constructor) ltac:(apply Permutation_app_comm)).
      replace (flat_map (image v) [reads a]) with (image v (reads a)) in perm
        by (cbn [flat_map]; now rewrite app_nil_r). exact perm. }
    pose proof (proj2 (related_boundary_equation E L related boundary_L
      (piece_basis_eq_dec E V typed' g) basis_eq generator_eq _ _ _ _ _ _
      target_row target_neg target_pos) balance test) as target_delta.
    unfold positive_test at 1. rewrite target_delta, delta, !positive_test_flat_map. reflexivity.
Qed.
End ComponentMap.

Section RowAction.
Context (D E : look) (T U S V : tree) (ambient : planar D T) (target : planar E U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U).
Context (ys : list nat) (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys).
Context (v : nat -> list gcell) (g : nat).
Local Abbreviation typed := (proj1 (connected_subtree_properties D T S cut) ambient).
Local Abbreviation typed' := (proj1 (connected_subtree_properties E U V cut') target).
Local Abbreviation K := (piece_complex D S typed g).
Local Abbreviation L := (piece_complex E V typed' g).
Context (component : piece_components D S typed g) (component' : piece_components E V typed' g).
Local Abbreviation f := (planar_positive_basis_action D E T U S V ambient target cut cut' v g component component').
Context (localized : forall a : dc_basis K, exists bs,
  Forall2 (fun b G => generator_realizes_piece E V typed' g G component' b)
    bs (image v (piece_basis_generator D S typed g component a))).

Theorem planar_positive_basis_action_kernel_rows bs :
  piece_basis_chain E V typed' g component' (flat_map f bs) =
  flat_map (image v) (piece_basis_chain D S typed g component bs).
Proof.
  induction bs as [|a bs IH]; [reflexivity|].
  unfold piece_basis_chain in *. cbn [map flat_map]. rewrite map_app, IH. f_equal.
  pose proof (planar_positive_basis_action_reads D E T U S V ambient target cut cut' ys names'
    distinct' v g component component' localized a) as images.
  pose proof (connected_subtree_survivors_nodup V U ys cut' names' distinct') as distinct_V.
  assert (read_chain : forall bs' z, Forall2 (fun b G =>
    generator_realizes_piece E V typed' g G component' b) bs' z ->
    map (piece_basis_generator E V typed' g component') bs' = z).
  { intros bs' z related. induction related as [|b G rest tail represented _ same]; [reflexivity|].
    cbn [map]. f_equal; [|exact same].
    eapply generator_realization_unique_generator.
    - now apply piece_basis_generator_spec.
    - exact represented. }
  now apply read_chain.
Qed.
End RowAction.

Theorem planar_positive_transport_rows D E T U S V (ambient : planar D T) (target : planar E U)
    (cut : connected_subtree S T) (cut' : connected_subtree V U) ys
    (names' : Permutation (tree_vars U) ys) (distinct' : NoDup ys)
    v g bound bound' component component'
    (localized : forall a : dc_basis (piece_complex D S
      (proj1 (connected_subtree_properties D T S cut) ambient) g), exists bs,
      Forall2 (fun b G => generator_realizes_piece E V
        (proj1 (connected_subtree_properties E U V cut') target) g G component' b)
        bs (image v (piece_basis_generator D S (proj1 (connected_subtree_properties D T S cut) ambient)
          g component a)))
    (preserves : positive_chain_map _ _
      (planar_positive_basis_action D E T U S V ambient target cut cut' v g component component')) n
    (x : nu (piece_complex D S (proj1 (connected_subtree_properties D T S cut) ambient) g) n) :
  forall i side, semantic_piece_row E U V target cut' g bound' n
      (component', positive_transport_nu _ _ _ preserves n x) i side =
    image_piece_row D T S ambient cut g bound v n (component, x) i side.
Proof.
  intros i side. unfold semantic_piece_row, image_piece_row.
  cbn [positive_transport_nu positive_map_table fst snd proj1_sig].
  apply (planar_positive_basis_action_kernel_rows D E T U S V ambient target cut cut'
    ys names' distinct' v g component component' localized).
Qed.
