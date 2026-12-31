(* Certified diagrams extend to intrinsic maps of free planar structures. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarMaps NuStrictMaps.
From CaTTExp.Facts Require Import PlanarStructureMapFacts.
From CaTTExp.Facts Require Import PlanarCellImage MapPreservingImageAssignment PlanarMapValues
  PlanarImageFunctor PlanarSemanticAction PlanarUniformAction PlanarSemanticDiagram PlanarDeclarationRows
  PlanarStructureMaps IntrinsicPositiveMaps CertifiedStructureSlotLaws.
Import ListNotations.

Local Lemma map_equal_reads D T ins out xs
    (names : Permutation (tree_vars T) xs) (distinct : NoDup xs) (f h : planar_map D T ins out) :
  planar_map_equal D T ins out f h ->
  planar_map_chain D T ins out f = planar_map_chain D T ins out h.
Proof.
  intro same. pose proof (proj1 (planar_map_chain_equal D T xs names distinct ins out f h) same) as read.
  unfold planar_map_chain in *. symmetry. now apply Permutation_length_1_inv in read.
Qed.

Section Certified.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U).
Context (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys).
Context (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').

Definition certified_planar_structure_map : planar_structure_map D E T U ambient target en rho.
Proof.
  refine {| structure_map_maps := planar_map_action D E T U rho v;
    structure_map_pieces := certified_piece_family D E T U ambient target v |}.
  - intros X occurs object.
    pose proof (Permutation_in X names occurs) as declared.
    destruct (generator_object_image D xs E ys rho v
      (map_preserving_generators D xs E ys rho v (planar_assignment_maps D E xs ys rho v certified))
      X declared object) as (known & object' & _).
    split; [exact (Permutation_in (rho X) (Permutation_sym names') known)|exact object'].
  - intros ins out f.
    destruct (certified_map_action_functional D E T U ambient target xs ys names names' distinct'
      rho v certified ins out f) as (h & read & _). now exists h.
  - intros ins out f h k first second.
    unfold planar_map_action in *.
    apply (planar_map_chain_equal E U ys names' distinct'). now rewrite first, second.
  - intros ins out f h f' h' same_source same_target acts.
    unfold planar_map_action in *.
    rewrite <- (map_equal_reads D T ins out xs names distinct f h same_source).
    now rewrite <- (map_equal_reads E U _ _ ys names' distinct' f' h' same_target).
  - intros X cut cut'.
    apply (certified_map_action_edge D E T U xs ys rho v certified).
    + apply (Permutation_in X names), (proj2 (connected_subtree_properties D T (Edge X) cut)).
      now left.
    + apply (planar_root D (Edge X)), (proj1 (connected_subtree_properties D T (Edge X) cut)), ambient.
  - intros S cut.
    destruct (certified_cut_image_total D E T U ambient target xs ys names names' distinct distinct'
      rho v certified S cut) as (V & exists_cut & _). now exists V.
  - intros S V cut cut' inputs output g bound bound'.
    pose proof (semantic_positive_relation_strict D E T U S V ambient target cut cut'
      xs ys names names' distinct distinct' rho v certified inputs output g g bound bound' eq_refl) as strict.
    pose proof (semantic_positive_relation_iff D E T U S V ambient target cut cut'
      xs ys names names' distinct distinct' rho v certified inputs output g g bound bound' eq_refl) as equivalent.
    constructor.
    + intros n x. destruct (rel_total strict n x) as (y & acts).
      exists y. now apply equivalent.
    + intros n x y z left right.
      eapply (rel_single_valued strict); apply equivalent; eassumption.
    + intros n x x' y y' same_x same_y acts.
      apply equivalent. eapply (rel_respects strict); try eassumption. now apply equivalent.
    + intros n k s x y below acts.
      apply equivalent. eapply (rel_faces _ strict); try eassumption. now apply equivalent.
    + intros n x y acts.
      apply equivalent. eapply (rel_identities strict). now apply equivalent.
    + intros n k below a x y meeting u w left right.
      destruct (rel_composition strict n k below a x y meeting u w
        (proj2 (equivalent _ _ _) left) (proj2 (equivalent _ _ _) right)) as (matching & fixed & acts).
      exists matching. split; [exact fixed|now apply equivalent].
  - intros S V cut cut' inputs output g bound bound' p q f h read acts points.
    unfold map_represents_piece_point, planar_map_action in *.
    rewrite map_to_piece_profile_chain.
    pose proof (points 0 false) as perm.
    change (Permutation (piece_point_chain E U V target cut' g bound' q)
      (flat_map (image v) (piece_point_chain D T S ambient cut g bound p))) in perm.
    rewrite <- read, <- acts in perm. unfold planar_map_chain in perm |- *.
    symmetry in perm. now apply Permutation_length_1_inv in perm.
  - intros insert old new insert' old' new' ic oc nc ic' oc' nc' ii oi ni ir orr nr
      slot slot' index od id nd.
    exact (certified_preserves_slot D E T U ambient target xs ys names names' distinct distinct'
      rho v certified insert old new insert' old' new' ic oc nc ic' oc' nc' ii oi ir orr
      slot slot' index (eq_sym (eq_trans (f_equal (@length nat) ii) (length_map rho (tree_inputs insert)))) od id nd).
Defined.
End Certified.
