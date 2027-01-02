(* Identify the open kernel head with its certified planar shape. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From Stdlib Require Import Arith.PeanoNat.
From CaTTExp.Kernel Require Import Named Coherence.
From CaTTExp.Facts Require Import PlanarRenamingAssignment InterchangerRefusal PlanarAssignments PlanarMapValues.
From CaTTExp.Soundness Require Import UnaryCompositionHead UnaryCompositionPlanarHead PlanarUnaryMaps
  CertifiedPlanarAssignments CertifiedPlanarSite CertifiedUnaryChainObjects
  CertifiedUnaryChainMaps CertifiedUnaryChainFunctor UnaryChainSite CertifiedUnarySpine
  SimplicialSets SimplicialPresheaves SimplicialPresheafRepresentables.
Import ListNotations.

Local Abbreviation decls := (tyat (tel_ctx unary_composition_head_context)).
Local Abbreviation rho := unary_composition_edge_names.

Definition certified_unary_kernel_head : CertifiedPlanarObject.
Proof.
  refine {| planar_object_tree := unary_composition_planar_tree;
    planar_object_lookup := decls; planar_object_formed := unary_composition_planar_type |}.
  change (NoDup [3;0;4;1;2]). repeat constructor; simpl; intuition discriminate.
Defined.

Definition certified_unary_head_rename :
  CertifiedPlanarAssignment (certified_unary_chain 2) certified_unary_kernel_head.
Proof.
  refine (Build_CertifiedPlanarAssignment _ _ rho
    (planar_renaming_values planar_unary_lookup rho) _).
  apply planar_renaming_assignment.
  - exact (planar_object_pasting (certified_unary_chain 2)).
  - exact (planar_object_names_distinct (certified_unary_chain 2)).
  - intros c known. change (In c [4;3;2;1;0]) in known.
    cbn [In] in known. intuition (subst; reflexivity).
  - reflexivity.
Defined.

Definition certified_unary_kernel_composite := thenm (var 2) (var 4) (var 3) (var 1) (var 0).

Theorem certified_unary_kernel_composite_value :
  fixed_value decls (planar_object_names certified_unary_kernel_head)
    certified_unary_kernel_composite [GN 0 [GN 1 [GE 2]]].
Proof.
  apply InterchangerRefusal.thenm_value; apply InterchangerRefusal.fixed_variable.
  1-3: apply value_ob; [vm_compute; tauto | reflexivity].
  - apply value_var with (Xs := [2]) (Y := 4).
    all: try reflexivity; try (vm_compute; tauto).
    constructor; [change (In 2 [3;0;4;1;2]); simpl; tauto|constructor].
  - apply value_var with (Xs := [4]) (Y := 3).
    all: try reflexivity; try (vm_compute; tauto).
    constructor; [change (In 4 [3;0;4;1;2]); simpl; tauto|constructor].
Qed.

Local Definition long_assignment := certified_ordinal_assignment unary_chain_long_edge.
Local Abbreviation T := (certified_unary_chain 2).
Local Abbreviation long_generator := (GN 3 [GN 1 [GE 0]]).

Local Lemma concrete_long_piece : piece planar_unary_lookup (planar_object_names T) long_generator [0] 4.
Proof.
  eapply piece_vertex with (Xs := [2]).
  5: { change (pieces planar_unary_lookup (planar_object_names T) [GN 1 [GE 0]] ([0] ++ []) [2]).
       constructor; [|constructor].
       eapply piece_vertex with (Xs := [0]).
       5: { change (pieces planar_unary_lookup (planar_object_names T) [GE 0] ([0] ++ []) [0]).
            constructor; [constructor|constructor]; vm_compute; tauto. }
       all: vm_compute; tauto. }
  all: vm_compute; tauto.
Qed.

Local Lemma long_assignment_value : assignment_value long_assignment 1 = [long_generator].
Proof.
  assert (known : In 1 (planar_object_names (certified_unary_chain 1))) by (vm_compute; tauto).
  pose proof (generator_map_image _ _ _ _ _ _
    (planar_assignment_maps _ _ _ _ _ _ (assignment_certificate long_assignment))
    1 [0] 2 known (eq_refl (maps [var 0] (var 2)))) as image.
  change (is_map planar_unary_lookup (planar_object_names T)
    [assignment_edge long_assignment 0] (assignment_edge long_assignment 2)
    (assignment_value long_assignment 1)) in image.
  pose proof (certified_ordinal_assignment_edges unary_chain_long_edge (exist _ 0 (Nat.le_0_l 1))) as first.
  pose proof (certified_ordinal_assignment_edges unary_chain_long_edge (exist _ 1 (Nat.le_refl 1))) as last.
  change (assignment_edge long_assignment 0 = 0) in first.
  change (assignment_edge long_assignment 2 = 4) in last.
  rewrite first, last in image.
  assert (expected : is_map planar_unary_lookup (planar_object_names T) [0] 4 [long_generator]).
  { exists long_generator. repeat split; exact concrete_long_piece. }
  pose proof (planar_map_chain_complete _ _ (planar_object_formed T) (planar_object_names T)
    (Permutation_refl _) (planar_object_names_distinct T) [0] 4) as complete.
  pose proof (planar_map_chain_equal (planar_object_lookup T) (planar_object_tree T)
    (planar_object_names T) (Permutation_refl _) (planar_object_names_distinct T) [0] 4) as compare.
  destruct (complete _ image) as [u same_u].
  destruct (complete _ expected) as [v same_v].
  pose proof (proj1 (compare u v) (planar_unary_map_between_unique 2 0 2 u v)) as same.
  rewrite same_u, same_v in same.
  apply Permutation_length_1_inv. now symmetry.
Qed.

Definition certified_unary_kernel_long :=
  certified_planar_assignment_comp certified_unary_head_rename long_assignment.

Theorem certified_unary_kernel_long_interprets_head :
  fixed_value decls (planar_object_names certified_unary_kernel_head)
    certified_unary_kernel_composite (assignment_value certified_unary_kernel_long 1).
Proof.
  change (fixed_value decls (planar_object_names certified_unary_kernel_head)
    certified_unary_kernel_composite
    (compose_image_assignment (assignment_value certified_unary_head_rename) (assignment_value long_assignment) 1)).
  unfold compose_image_assignment. rewrite long_assignment_value.
  change (fixed_value decls (planar_object_names certified_unary_kernel_head)
    certified_unary_kernel_composite [GN 0 [GN 1 [GE 2]]]).
  exact certified_unary_kernel_composite_value.
Qed.

Local Definition head_inverse_name x :=
  match x with 0 => 3 | 1 => 1 | 2 => 0 | 3 => 4 | 4 => 2 | _ => x end.

Definition certified_unary_head_unrename :
  CertifiedPlanarAssignment certified_unary_kernel_head T.
Proof.
  refine (Build_CertifiedPlanarAssignment _ _ head_inverse_name
    (planar_renaming_values decls head_inverse_name) _).
  apply planar_renaming_assignment.
  - exact (planar_object_pasting certified_unary_kernel_head).
  - exact (planar_object_names_distinct certified_unary_kernel_head).
  - intros c known. change (In c [3;0;4;1;2]) in known.
    cbn [In] in known. intuition (subst; reflexivity).
  - reflexivity.
Defined.

Theorem certified_unary_head_rename_inverse :
  certified_planar_map_comp (certified_planar_map_class certified_unary_head_unrename)
    (certified_planar_map_class certified_unary_head_rename) = certified_planar_map_id T /\
  certified_planar_map_comp (certified_planar_map_class certified_unary_head_rename)
    (certified_planar_map_class certified_unary_head_unrename) = certified_planar_map_id certified_unary_kernel_head.
Proof.
  unfold certified_planar_map_id. rewrite !certified_planar_map_comp_class.
  split; apply certified_planar_map_class_eq; split;
    intros c known; change (In c [4;3;2;1;0]) in known || change (In c [3;0;4;1;2]) in known;
    cbn [In] in known; intuition (subst; try reflexivity).
Qed.

Local Abbreviation Site := certified_planar_site.

Local Definition certified_yoneda_map {A B : CertifiedPlanarObject} (f : CertifiedPlanarMap A B) :
  SimplicialPresheafMap Site (@representable_presheaf Site A) (@representable_presheaf Site B).
Proof.
  refine (Build_SimplicialPresheafMap Site (@representable_presheaf Site A) (@representable_presheaf Site B)
    (fun T => discrete_simplicial_map (fun g : CertifiedPlanarMap T A => certified_planar_map_comp f g)) _).
  intros X Y a. apply simplicial_map_ext. intros d b. apply (site_compose_assoc Site).
Defined.

Definition certified_kernel_head_disk := @representable_presheaf Site certified_unary_kernel_head.
Definition certified_kernel_rename_disk := certified_yoneda_map (certified_planar_map_class certified_unary_head_rename).
Definition certified_kernel_long_disk := certified_yoneda_map (certified_planar_map_class certified_unary_kernel_long).

Theorem certified_kernel_long_disk_transport :
  certified_kernel_long_disk =
  presheaf_map_comp certified_kernel_rename_disk (certified_unary_disk_map unary_chain_long_edge).
Proof.
  apply presheaf_map_ext. intros A. apply simplicial_map_ext. intros n f.
  change (certified_planar_map_comp (certified_planar_map_class certified_unary_kernel_long) f =
    certified_planar_map_comp (certified_planar_map_class certified_unary_head_rename)
      (certified_planar_map_comp (certified_ordinal_map unary_chain_long_edge) f)).
  rewrite (site_compose_assoc Site).
  unfold certified_ordinal_map, certified_unary_kernel_long, long_assignment.
  now rewrite certified_planar_map_comp_class.
Qed.
