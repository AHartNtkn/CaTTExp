(* A root disk stands in the gap after the flattened initial inputs. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import KernelPieces SimultaneousWhiskDisk SimultaneousWhiskDiskLabels
  SimultaneousWhiskDiskSyntax SimultaneousWhiskGeneratorZero SimultaneousWhiskTemplate.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Local Lemma firstn_vs o k n : n <= k -> firstn n (vs o k) = vs o n.
Proof.
  unfold vs. intro width. rewrite firstn_map. now rewrite SimultaneousWhiskDiskLabels.firstn_seq_bounded.
Qed.

Lemma whisk_disk_generator_gap Xs Z g fs ps n Gs :
  g <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in
  let a := length Xs in
  let F := plug_forest (level_name n) (S a) (S a + plug_object_count ps) 0 a ps in
  generator_children F Gs ->
  sum leaves (firstn g Gs) = whisk_result_gap (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H).
Proof.
  intros gap H a F labels.
  rewrite (Logic.proj2 generator_child_leaves F Gs labels g).
  unfold F. rewrite plug_forest_prefix by exact gap.
  unfold whisk_result_gap.
  change (gap_of (whisk_disk_hom ps H)) with g.
  change (inputs (whisk_disk_hom ps H)) with (vs 0 a).
  rewrite firstn_vs by exact gap. unfold whisk_disk_generic_plugs.
  change (length (inputs H)) with a. rewrite numbered_plugs_prefix.
  pose proof (plug_forest_inputs n (S a) (S a + plug_object_count ps) 0 g (firstn g ps)
    ltac:(rewrite length_firstn; lia)) as matches.
  apply (f_equal (@length tm)) in matches. now rewrite !length_map in matches.
Qed.

Lemma whisk_disk_top_stands Xs Z g fs ps x y Gs :
  length ps <= length Xs -> g <= length Xs ->
  let H := Hom (Some (Xs,Z)) g fs in let K := with_face H To x y in
  let C := whisk_disk_context ps K in
  let F := plug_forest (level_name (length C)) (S (length Xs)) (S (length Xs) + plug_object_count ps) 0 (length Xs) ps in
  generator_children F Gs ->
  Forall (fun G => degree (tyat C) G = 0) Gs ->
  stands (tyat C) (whisk_result_gap (whisk_disk_generic_plugs ps H) (whisk_disk_hom ps H)) 0 (GN 0 Gs).
Proof.
  intros width gap H K C F labels zero.
  set (D := tyat C) in *.
  assert (top : D 0 = cell To g (D 2) (var 2) (var 1)).
  { unfold D, C, K, H. rewrite whisk_disk_context_snoc.
    exact (Logic.proj2 (Logic.proj2 (ReflexivityDeclarations.reflexivity_ladder_lookup_snoc To g
      (whisk_disk_type ps H) (whisk_disk_argument_context ps H)))). }
  cbn [stands]. rewrite top. cbn [view gap_of Nat.add].
  split.
  - right. exact (whisk_disk_generator_gap Xs Z g fs ps (length C) Gs gap labels).
  - clear labels. generalize (0 : nat). induction zero as [|G Gs grade _ IH]; intro p; [reflexivity|].
    cbn beta iota zeta. split.
    + exact (Logic.proj2 (zero_degree_piece_boundary_and_gap D G grade) _ _).
    + apply IH.
Qed.
