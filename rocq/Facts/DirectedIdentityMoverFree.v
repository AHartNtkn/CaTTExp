(* The recursive identity-mover arguments lie in the operation-free fragment. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import DirectedIdentityMover DirectedMoverCoherence DirectedMoverDisk
  DirectedMoverSyntax SimultaneousWhiskDisk SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax
  SimultaneousWhiskDiskTyping.
Import ListNotations.
Local Abbreviation disk := DirectedMoverDisk.mover_disk.
Local Abbreviation unit_hom := DirectedIdentityMover.unit_mover_hom.
Local Abbreviation unit_image := DirectedIdentityMover.unit_mover_image.
Local Abbreviation unit_annot := DirectedIdentityMover.unit_mover_annotation.
Local Abbreviation unit_eq := DirectedIdentityMover.unit_mover_comparison_at.

Local Lemma identity_raw_disk_free g depth :
  Forall operation_free_ty (disk g depth).
Proof.
  exact (whisk_disk_context_free [var 0] (var 1) g (repeat (To,var 0,var 0) depth) []).
Qed.

Local Lemma identity_raw_disk_top_free g depth : operation_free_ty (tyat (disk g depth) 0).
Proof.
  change (operation_free_ty (wk_ty 1 (DirectedMoverDisk.mover_disk_top g depth))).
  unfold wk_ty. apply operation_free_type_renaming.
  exact (Forall_inv (identity_raw_disk_free g depth)).
Qed.

Local Lemma identity_obj_free W : operation_free W -> operation_free (id_ob W).
Proof.
  intro free. change (operation_free (coh [star] (maps [var 0] (var 0)) [W])).
  apply free_coh; [repeat constructor|repeat constructor|now constructor].
Qed.

Local Lemma identity_free_disk_arguments W X gap fs :
  operation_free W -> operation_free X ->
  Forall operation_free (face_args (Hom (Some ([W],X)) gap fs)) ->
  Forall operation_free (whisk_disk_arguments [] (Hom (Some ([W],X)) gap fs)).
Proof.
  intros Wfree Xfree faces_free. unfold whisk_disk_arguments.
  apply Forall_rev. cbn [inputs output base_of plug_ob_args plug_map_args flat_map app].
  constructor; [exact Wfree|]. now constructor.
Qed.

Theorem identity_mover_image_free W X g fs z :
  operation_free W -> operation_free X -> operation_free z ->
  Forall operation_free (face_args (Hom (Some ([W],X)) g fs)) ->
  operation_free (unit_image (Hom (Some ([W],X)) g fs) z).
Proof.
  intros Wfree Xfree zfree faces_free.
  set (H := Hom (Some ([W],X)) g fs).
  set (ps := [Some ([W],id_ob W)]).
  assert (active : trivial ps None = false) by reflexivity.
  unfold DirectedIdentityMover.unit_mover_image,pre.
  change (operation_free (term (whisk ps None (Cel H z)))).
  pose proof (whisk_disk_exact [W] X g fs ps z active) as exact_term.
  cbv zeta in exact_term. fold H in exact_term. rewrite exact_term. cbn [term].
  apply free_coh.
  - unfold H. apply whisk_disk_context_free.
  - unfold H. apply whisk_disk_result_free; [exact (le_n 1)|exact active].
  - constructor; [exact zfree|].
    unfold whisk_disk_arguments,ps,H. apply Forall_rev.
    cbn [inputs output base_of plug_ob_args plug_map_args flat_map app].
    constructor; [exact Wfree|]. constructor; [exact Xfree|].
    constructor; [exact Wfree|]. constructor; [now apply identity_obj_free|exact faces_free].
Qed.

Local Lemma identity_move_apply_free g depth s t :
  Forall operation_free s -> operation_free t ->
  operation_free (DirectedIdentityMover.mover_apply g depth s t).
Proof.
  intros args input.
  destruct (directed_mover_frame_free g depth) as [ctx [source target]].
  cbv zeta in ctx,source,target. unfold DirectedIdentityMover.mover_apply.
  apply free_coh.
  - now constructor.
  - unfold wk_ty. now apply operation_free_type_renaming.
  - now constructor.
Qed.

Local Lemma identity_mover_faces_free_snoc W X g fs a b :
  Forall operation_free (face_args (with_face (Hom (Some ([W],X)) g fs) To a b)) ->
  Forall operation_free (face_args (Hom (Some ([W],X)) g fs)) /\ operation_free a /\ operation_free b.
Proof.
  unfold face_args,with_face. cbn [base_of faces]. rewrite flat_map_app,Forall_app.
  intros [prefix last]. split; [exact prefix|].
  inversion last as [|? ? afree rest]; subst.
  inversion rest; now split.
Qed.

Local Lemma identity_mover_canonical_is_free g depth args :
  Forall operation_free (args (unit_hom g depth)) ->
  operation_free_ty (unit_annot g depth args).
Proof.
  intro free. unfold DirectedIdentityMover.unit_mover_annotation.
  apply free_cell.
  - apply identity_raw_disk_top_free.
  - apply identity_move_apply_free; [exact free|].
    destruct (DirectedIdentityMover.unit_mover_hom_profile g depth) as (fs & profile & _ & _ & faces).
    cbv zeta in profile,faces. rewrite profile in faces |- *.
    apply identity_mover_image_free; try constructor. exact faces.
  - constructor.
Qed.

Theorem identity_mover_arguments_free g depth W X fs :
  length fs = depth ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs ->
  operation_free W -> operation_free X ->
  Forall operation_free (face_args (Hom (Some ([W],X)) g fs)) ->
  Forall operation_free (identity_mover_arguments g depth (Hom (Some ([W],X)) g fs)).
Proof.
  revert W X fs. induction depth as [|depth IH]; intros W X fs width directed Wfree Xfree faces.
  - cbn [identity_mover_arguments inputs output base_of hd]. now repeat constructor.
  - destruct fs as [|[[k a] b] fs _] using rev_ind; [discriminate|].
    rewrite length_app in width. cbn [length] in width.
    assert (short : length fs = depth) by lia.
    apply Forall_app in directed as [lower last].
    pose proof (Forall_inv last) as kind. cbn in kind. subst k.
    set (H := Hom (Some ([W],X)) g fs).
    change (Forall operation_free (face_args (with_face H To a b))) in faces.
    destruct (identity_mover_faces_free_snoc W X g fs a b faces) as [inner [afree bfree]].
    pose proof (IH W X fs short lower Wfree Xfree inner) as prior.
    destruct (DirectedIdentityMover.unit_mover_hom_profile g depth) as (cs & generic & sizes & kinds & cfree).
    cbv zeta in generic,sizes,kinds,cfree. rewrite generic in cfree.
    assert (canon_args : Forall operation_free (identity_mover_arguments g depth (unit_hom g depth))).
    { rewrite generic. apply IH; try constructor; assumption. }
    assert (canon : operation_free_ty (unit_annot g depth (identity_mover_arguments g depth))) by
      now apply identity_mover_canonical_is_free.
    assert (witness : forall t, operation_free t ->
      operation_free (identity_mover_roundtrip g depth H t)).
    { intros t tfree. unfold identity_mover_roundtrip,DirectedIdentityMover.unit_mover_comparison_at.
      apply free_coh; [apply identity_raw_disk_free|exact canon|].
      constructor; [exact tfree|now apply identity_free_disk_arguments]. }
    pose proof (DirectedIdentityMover.identity_mover_arguments_snoc W X g fs a b) as args.
    cbv zeta in args. fold H in args. rewrite short in args.
    change (Forall operation_free (identity_mover_arguments g (S depth) (with_face H To a b))).
    rewrite args. apply Forall_app. split; [|exact prior].
    constructor; [now apply witness|]. constructor; [now apply witness|].
    constructor; [exact bfree|]. constructor; [exact afree|].
    constructor; [now apply identity_mover_image_free|].
    constructor; [now apply identity_mover_image_free|constructor].
Qed.

Local Lemma identity_mover_generic_args_free g depth :
  Forall operation_free (identity_mover_arguments g depth (unit_hom g depth)).
Proof.
  destruct (DirectedIdentityMover.unit_mover_hom_profile g depth) as (cs & generic & sizes & kinds & cfree).
  cbv zeta in generic,sizes,kinds,cfree. rewrite generic in cfree |- *.
  apply identity_mover_arguments_free; try constructor; assumption.
Qed.

Theorem identity_mover_roundtrip_annotation_free g depth :
  operation_free_ty (unit_annot g depth (identity_mover_arguments g depth)).
Proof.
  apply identity_mover_canonical_is_free,identity_mover_generic_args_free.
Qed.

Theorem identity_mover_roundtrip_expression_free g depth :
  let H := unit_hom g depth in
  operation_free (identity_mover g depth H (unit_image H (var 0))).
Proof.
  intro H. unfold identity_mover. apply identity_move_apply_free.
  - exact (identity_mover_generic_args_free g depth).
  - destruct (DirectedIdentityMover.unit_mover_hom_profile g depth) as (cs & generic & sizes & kinds & cfree).
    cbv zeta in generic,sizes,kinds,cfree. fold H in generic,cfree.
    rewrite generic in cfree |- *. apply identity_mover_image_free; try constructor. exact cfree.
Qed.
