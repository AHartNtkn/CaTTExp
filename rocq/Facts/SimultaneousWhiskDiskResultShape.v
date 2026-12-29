(* The boundary annotation of the generic simultaneous whisk. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowMoveScope CompositeTemplateSC NamedScope
  SimultaneousWhiskDisk SimultaneousWhiskDiskSyntax SimultaneousWhiskDiskValues SimultaneousWhiskTemplate
  WhiskScope.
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
