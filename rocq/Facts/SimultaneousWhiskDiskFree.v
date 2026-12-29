(* Operation-free arguments and annotations of the generic whisk disk. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationFreeTyping SimultaneousWhiskArguments SimultaneousWhiskCoherence SimultaneousWhiskDisk
  SimultaneousWhiskDiskResultShape SimultaneousWhiskDiskSyntax SimultaneousWhiskTemplate.
Import ListNotations.

Local Lemma operation_free_term_renaming f t : operation_free t -> operation_free (ren f t).
Proof.
  revert t. fix rec 1. intros t free.
  destruct t as [x|Θ A args| | | | | | | |]; inversion free; subst.
  - constructor.
  - apply free_coh; try assumption.
    match goal with H : Forall operation_free args |- _ => rename H into checked end.
    change (Forall operation_free (map (ren f) args)).
    clear free. induction args as [|t args IH]; [constructor|].
    constructor; [apply rec, (Forall_inv checked)|apply IH, (Forall_inv_tail checked)].
Qed.

Local Lemma operation_free_type_renaming f A : operation_free_ty A -> operation_free_ty (ren_ty f A).
Proof.
  induction A as [|Xs Z|k g A IH t u]; intros free; inversion free; subst.
  - constructor.
  - apply free_maps; [|now apply operation_free_term_renaming].
    change (Forall operation_free (map (ren f) Xs)).
    rewrite Forall_map. eapply Forall_impl; [|eassumption].
    intros t typed. now apply operation_free_term_renaming.
  - apply free_cell; [now apply IH|now apply operation_free_term_renaming|now apply operation_free_term_renaming].
Qed.

Lemma whisk_disk_context_free Xs Z g fs ps :
  Forall operation_free_ty (whisk_disk_context ps (Hom (Some (Xs,Z)) g fs)).
Proof.
  induction fs as [|[[k t] u] fs IH] using rev_ind.
  - rewrite whisk_disk_context_base.
    pose proof (SimultaneousWhiskCoherence.whisk_map_context_shapes (length Xs) ps) as shapes.
    eapply Forall_impl; [|exact shapes]. intros A [->|(Ns & W & ->)].
    + constructor.
    + apply SimultaneousWhiskCoherence.map_levels_free.
  - change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with
      (with_face (Hom (Some (Xs,Z)) g fs) k t u).
    rewrite whisk_disk_context_snoc.
    pose proof (Forall_inv IH) as inner.
    change (operation_free_ty (whisk_disk_type ps (Hom (Some (Xs,Z)) g fs))) in inner.
    constructor; [|constructor; [|exact IH]].
    + constructor; [now apply operation_free_type_renaming|constructor|constructor].
    + now apply operation_free_type_renaming.
Qed.

Lemma whisk_disk_result_free Xs Z g fs ps : length ps <= length Xs ->
  trivial ps None = false ->
  operation_free_ty (whisk_disk_result ps (Hom (Some (Xs,Z)) g fs)).
Proof.
  intros width active. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - rewrite whisk_disk_result_base. unfold whisk_map_result.
    change (operation_free_ty (lower_ty
      (length (whisk_map_levels (length Xs) ps))
      (maps (flat_ins (vs 0 (length Xs))
        (numbered_plugs (S (length Xs)) (S (length Xs)+plug_object_count ps) ps)) (var (length Xs))))).
    assert (generic_inputs : Forall operation_free (flat_ins (vs 0 (length Xs))
      (numbered_plugs (S (length Xs)) (S (length Xs)+plug_object_count ps) ps))).
    { apply Forall_forall. intros x member.
      apply SimultaneousWhiskArguments.flat_numbered_objects in member as (j & -> & _). constructor. }
    apply operation_free_type_renaming, free_maps; [exact generic_inputs|constructor].
  - change (Hom (Some (Xs,Z)) g (fs ++ [(k,t,u)])) with
      (with_face (Hom (Some (Xs,Z)) g fs) k t u).
    rewrite whisk_disk_result_snoc by exact active.
    assert (domain : operation_free_ty (whisk_disk_result_domain ps (Hom (Some (Xs,Z)) g fs))).
    { unfold whisk_disk_result_domain.
      apply operation_free_type_renaming.
      unfold whisk_disk_result, lower_ty in IH.
      now apply (OperationFreeTyping.operation_free_type_renaming_reflect _ _) in IH. }
    assert (endpoints : forall i,
      operation_free (coh (whisk_disk_context ps (Hom (Some (Xs,Z)) g fs))
        (whisk_disk_result ps (Hom (Some (Xs,Z)) g fs))
        (var i :: vs 3 (length (whisk_disk_levels ps (Hom (Some (Xs,Z)) g fs)))))).
    { intro i. apply free_coh; [apply whisk_disk_context_free|exact IH|].
      constructor; [constructor|apply Forall_map, Forall_forall; intros; constructor]. }
    now apply free_cell; try apply endpoints.
Qed.
