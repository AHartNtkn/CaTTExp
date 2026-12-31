(* Shape and operation-freeness of the generic whisk annotation and arguments. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowMoveScope CompositeTemplateSC NamedScope
  OperationFreeTyping SimultaneousWhiskArguments SimultaneousWhiskCoherence SimultaneousWhiskDisk
  SimultaneousWhiskDiskSyntax SimultaneousWhiskTemplate WhiskScope.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Local Lemma whisk_result_hom_dimension ps H :
  dim (whisk_result_hom ps H) = dim H.
Proof.
  unfold whisk_result_hom, dim, whisk_hom.
  cbn [faces]. now rewrite length_map, length_combine, length_seq, Nat.min_id.
Qed.

Definition whisk_disk_result_domain ps H :=
  lower_ty (3 + length (whisk_disk_levels ps H))
    (ty_of (whisk_result_hom (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H))).

Lemma whisk_disk_result_domain_shape Xs Z g fs ps x y k :
  length ps <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in let K := with_face H k x y in
  let n := length (whisk_disk_context ps K) in let a := length Xs in
  let children := plug_forest (level_name n) (S a) (S a+plug_object_count ps) 0 a ps in
  base_of (view (whisk_disk_result_domain ps H)) =
    Some (map var (flat_map tree_inputs children), var (level_name n a)) /\
  levels (whisk_disk_result_domain ps H) = dim H.
Proof.
  intros width H K n a children.
  assert (depth : n = 3 + length (whisk_disk_levels ps H)).
  { unfold n, K, H. rewrite whisk_disk_context_snoc.
    unfold whisk_disk_context, whisk_disk_argument_context.
    cbn [length]. rewrite tel_ctx_length. reflexivity. }
  unfold whisk_disk_result_domain. rewrite <- depth.
  split.
  - unfold lower_ty. rewrite view_ren_base, view_ty_of_base.
    unfold whisk_result_hom, whisk_hom.
    cbn [base_of option_map].
    assert (base : base_of (whisk_disk_hom ps H) = Some (vs 0 a, var a))
      by apply whisk_disk_numbered_base.
    unfold inputs, output. rewrite base.
    change (map (lower n) (flat_ins (vs 0 a) (whisk_disk_generic_plugs ps H))) with
      (map (ren (fun i => n-1-i)) (flat_ins (vs 0 a) (whisk_disk_generic_plugs ps H))).
    unfold whisk_disk_generic_plugs. change (length (inputs H)) with a.
    change (Some (map (lower n) (flat_ins (vs 0 a) (numbered_plugs (S a) (S a+plug_object_count ps) ps)),
      var (level_name n a)) = Some (map var (flat_map tree_inputs children), var (level_name n a))).
    now rewrite plug_forest_inputs.
  - rewrite CompositeTemplateSC.lowered_hom_levels, whisk_result_hom_dimension.
    apply numbered_dimension.
Qed.

Lemma whisk_disk_result_snoc Xs Z g fs ps k x y :
  trivial ps None = false ->
  let H := Hom (Some (Xs,Z)) g fs in
  let K := with_face H k x y in
  let G := whisk_disk_hom ps H in let qs := whisk_disk_generic_plugs ps H in
  let n := length (whisk_disk_levels ps H) in
  whisk_disk_result ps K =
  cell k (whisk_result_gap qs G) (whisk_disk_result_domain ps H)
    (coh (whisk_disk_context ps H) (whisk_disk_result ps H) (var 2 :: vs 3 n))
    (coh (whisk_disk_context ps H) (whisk_disk_result ps H) (var 1 :: vs 3 n)).
Proof.
  intros active H K G qs n.
  assert (depth : length (whisk_disk_context ps K) = 3+n).
  { unfold K, H, n. rewrite whisk_disk_context_snoc.
    unfold whisk_disk_context, whisk_disk_argument_context.
    cbn [length]. now rewrite tel_ctx_length. }
  assert (numbered : whisk_disk_hom ps K = with_face G k (var n) (var (S n))).
  { unfold whisk_disk_hom, K. change (inputs (with_face H k x y)) with (inputs H).
    rewrite endpoint_numbered_snoc. fold G.
    unfold n, whisk_disk_levels. rewrite length_app, numbered_types_length, Nat.add_1_r.
    reflexivity. }
  assert (left : lower (3+n) (term (whisk qs None (Cel G (var n)))) =
    coh (whisk_disk_context ps H) (whisk_disk_result ps H) (var 2 :: vs 3 n))
    by exact (whisk_disk_lower_endpoint Xs Z g fs ps false active).
  assert (right : lower (3+n) (term (whisk qs None (Cel G (var (S n))))) =
    coh (whisk_disk_context ps H) (whisk_disk_result ps H) (var 1 :: vs 3 n))
    by exact (whisk_disk_lower_endpoint Xs Z g fs ps true active).
  unfold whisk_disk_result at 1. rewrite depth, numbered.
  change (whisk_disk_generic_plugs ps K) with qs.
  rewrite whisk_result_type_snoc.
  change (cell k (whisk_result_gap qs G) (whisk_disk_result_domain ps H)
    (lower (3+n) (term (whisk qs None (Cel G (var n)))))
    (lower (3+n) (term (whisk qs None (Cel G (var (S n)))))) =
    cell k (whisk_result_gap qs G) (whisk_disk_result_domain ps H)
      (coh (whisk_disk_context ps H) (whisk_disk_result ps H) (var 2 :: vs 3 n))
      (coh (whisk_disk_context ps H) (whisk_disk_result ps H) (var 1 :: vs 3 n))).
  now rewrite left, right.
Qed.

(* Operation-free arguments and annotations of the generic whisk disk. *)
Lemma operation_free_term_renaming f t : operation_free t -> operation_free (ren f t).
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

Lemma operation_free_type_renaming f A : operation_free_ty A -> operation_free_ty (ren_ty f A).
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
