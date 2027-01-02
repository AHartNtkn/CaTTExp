(* The singleton filler of the unary directed disk before renaming. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarPieces.
From CaTTExp.Facts Require Import CoherenceValueRenaming ContractedSCEquivariance DirectedMoverDisk KernelPieces NullaryWhiskCoherence
  ReflexivityDeclarations RenamingSyntax SimultaneousWhiskDiskDirectedCell
  SimultaneousWhiskGeneratorZero SimultaneousWhiskTemplate.
Import ListNotations.
Local Abbreviation disk := DirectedMoverDisk.mover_disk.
Local Abbreviation disk_hom := DirectedMoverDisk.mover_disk_hom.
Local Abbreviation top := DirectedMoverDisk.mover_disk_top.
Local Abbreviation ds := DirectedMoverDisk.mover_raw_snoc.

Local Lemma mover_disk_head_step g depth :
  tyat (disk g (S depth)) 1 = tyat (disk g (S depth)) 2 /\
  tyat (disk g (S depth)) 0 =
    cell To g (tyat (disk g (S depth)) 2) (var 2) (var 1) /\
  tyat (disk g (S depth)) 2 = wk_ty 2 (tyat (disk g depth) 0).
Proof.
  pose proof (Logic.proj2 (ds g depth)) as context.
  rewrite (Logic.proj1 (ds g depth)) in context.
  assert (head : disk g depth = top g depth :: tl (disk g depth)).
  { reflexivity. }
  rewrite head in context. rewrite context.
  pose proof (reflexivity_ladder_lookup_snoc To g (top g depth) (tl (disk g depth))) as [shift [pair at_top]].
  split; [exact pair|]. split; [exact at_top|].
  rewrite shift. now rewrite <- head.
Qed.

Local Lemma mover_disk_ground_profile g depth :
  let K := disk g depth in
  base_of (view (tyat K 0)) = Some ([var (length K-1)], var (length K-2)) /\
  all_to (tyat K 0) /\ levels (tyat K 0) = depth.
Proof.
  induction depth as [|depth IH]; [now repeat split|].
  cbv zeta in *. destruct (mover_disk_head_step g depth) as [_ [shape below]].
  rewrite shape,below.
  cbn [base_of view all_to levels]. split.
  - assert (base : forall A,
      base_of (view (wk_ty 2 A)) =
      option_map (fun p => (map (wk 2) (fst p),wk 2 (snd p))) (base_of (view A))).
    { induction A; cbn [view base_of wk_ty ren_ty tr_ty option_map]; assumption || reflexivity. }
    rewrite base, (Logic.proj1 IH), (Logic.proj2 (ds g depth)).
    cbn [option_map fst snd map length wk ren tr_tm].
    assert (width : 2 <= length (disk g depth)).
    { destruct depth; [change (2<=3); lia|]. rewrite (Logic.proj2 (ds g depth)). cbn [length]. lia. }
    replace (2+(length (disk g depth)-1)) with (S (length (disk g depth))) by lia.
    replace (2+(length (disk g depth)-2)) with (length (disk g depth)) by lia.
    now replace (S (S (length (disk g depth)))-1) with (S (length (disk g depth))) by lia.
  - assert (structure : forall A, all_to (wk_ty 2 A) <-> all_to A).
    { induction A; cbn [all_to wk_ty ren_ty tr_ty]; [tauto|tauto|now rewrite IHA]. }
    assert (grade : forall A, levels (wk_ty 2 A) = levels A).
    { induction A; cbn [levels wk_ty ren_ty tr_ty]; [reflexivity|reflexivity|now rewrite IHA]. }
    rewrite structure,grade. intuition congruence.
Qed.

Theorem directed_mover_disk_unique_source g depth :
  g <= 1 ->
  let K := disk g depth in let D := tyat K in let names := seq 0 (length K) in
  the_cell D names (D 0) [GN 0 [GE (length K-1)]].
Proof.
  intro gap.
  set (K := disk g depth). set (D := tyat K).
  set (names := seq 0 (length K)).
  set (w := length K-1). set (x := length K-2).
  assert (kinds : Forall (fun f : kind * tm * tm => fst (fst f) = To)
    (repeat (To,var 0,var 0) depth)).
  { induction depth; cbn [repeat]; now constructor. }
  destruct (SimultaneousWhiskDiskDirectedCell.whisk_disk_selected_generator [var 0] (var 1)
    g (repeat (To,var 0,var 0) depth) [] ltac:(cbn; lia) gap kinds)
    as (ins & out & Gs & labels & _ & zero & built & deg & unique).
  cbv zeta in ins,out,labels,zero,built,deg,unique.
  unfold whisk_disk_forest,level_name in labels. cbn [inputs base_of length plug_forest seq map] in labels. rewrite Nat.sub_0_r in labels.
  change (generator_children [Edge w] Gs) in labels.
  assert (Gs = [GE w]).
  { inversion labels as [|T G Ts Gs' head tail]; subst.
    inversion head; subst. now inversion tail. }
  subst Gs.
  assert (ins_eq : whisk_disk_input_names [] (disk_hom g depth) = [w]).
  { unfold whisk_disk_input_names, whisk_disk_forest,level_name,disk_hom.
    cbn [inputs base_of length plug_forest seq map flat_map tree_inputs app].
    now rewrite Nat.sub_0_r. }
  assert (out_eq : whisk_disk_output_name [] (disk_hom g depth) = x).
  { change (level_name (length K) 1 = length K-2). unfold level_name. lia. }
  fold (disk_hom g depth) in ins,out,built,unique.
  rewrite ins_eq in ins,built,unique. rewrite out_eq in out,built,unique.
  change (Forall (fun i => In i names) [w]) in ins.
  change (In x names) in out.
  change (piece D names (GN 0 [GE w]) [w] x) in built.
  unfold dim, disk_hom in deg,unique. cbn [faces] in deg,unique. rewrite repeat_length in deg,unique.
  change (degree D (GN 0 [GE w]) = depth) in deg.
  change (forall G, piece D names G [w] x -> degree D G = depth -> G = GN 0 [GE w]) in unique.
  pose proof (mover_disk_ground_profile g depth) as [profile [directed grade]].
  cbv zeta in profile,directed,grade. fold K D w x in profile,directed,grade.
  destruct depth as [|depth].
  - change (the_cell D names (maps [var w] (var x)) [GN 0 [GE w]]).
    apply (Coherence.one_map D names [w] x). split.
    + exists (GN 0 [GE w]). now repeat split.
    + intros z (G & -> & known & gr). now rewrite (unique G known gr).
  - destruct (mover_disk_head_step g depth) as [ends [shape _]].
    fold K D in ends,shape. change (the_cell D names (D 0) [GN 0 [GE w]]). rewrite shape in profile,directed,grade |- *.
    cbn [base_of view all_to levels] in profile,directed,grade.
    destruct directed as [_ directed].
    assert (size : 2 < length K).
    { unfold K. rewrite (Logic.proj2 (ds g depth)). cbn [length].
      destruct depth; [change (2<5); lia|]. rewrite (Logic.proj2 (ds g depth)). cbn [length]. lia. }
    assert (val2 : value_of D names (var 2) [GN 2 [GE w]]).
    { apply Coherence.value_var with (Xs:=[w]) (Y:=x); [apply in_seq; lia|exact ins|exact out|exact profile|exact directed]. }
    assert (val1 : value_of D names (var 1) [GN 1 [GE w]]).
    { apply Coherence.value_var with (Xs:=[w]) (Y:=x); [apply in_seq; lia|exact ins|exact out|now rewrite ends|now rewrite ends]. }
    assert (faces : repeat (To,var 0,var 0) (S depth) =
      repeat (To,var 0,var 0) depth ++ [(To,var 0,var 0)]).
    { change (repeat (To,var 0,var 0) (S depth) = repeat (To,var 0,var 0) depth ++ repeat (To,var 0,var 0) 1).
      rewrite <- repeat_app, Nat.add_1_r. reflexivity. }
    assert (boundary_top : boundary D (GN 0 [GE w]) =
      [(false,GN 1 [GE w]);(true,GN 2 [GE w])]).
    { unfold D,K,disk,disk_hom in zero |- *. rewrite faces in zero |- *.
      exact (whisk_disk_top_boundary [var 0] (var 1) g
        (repeat (To,var 0,var 0) depth) [] (var 0) (var 0) [GE w] zero). }
    eapply Coherence.one_cell with (Xs:=[w]) (Z:=x); [exact profile|exact val2|exact val1|].
    rewrite grade. eapply singleton_cell_unique; try eassumption.
    + cbn [stands]. rewrite shape. cbn [view gap_of levels Nat.add].
      split; [right|tauto].
      destruct g as [|[|g]]; [reflexivity|reflexivity|lia].
    + unfold part. cbn [flat_map]. now rewrite boundary_top.
    + unfold part. cbn [flat_map]. now rewrite boundary_top.
    + discriminate.
Qed.

Local Fixpoint mover_disk_unname depth i :=
  match depth with
  | 0 => i
  | S depth => if i =? 0 then 0 else if i =? 5 then 1 else
    2 + mover_disk_unname depth (i-6)
  end.

Local Lemma mover_disk_unname_left depth i :
  mover_disk_unname depth (mover_disk_name depth i) = i.
Proof.
  induction depth as [|depth IH] in i |- *.
  - now destruct i.
  - destruct i as [|[|i]]; [reflexivity|reflexivity|].
    change (mover_disk_unname (S depth) (mover_disk_name (S depth) (2+i)) = 2+i).
    rewrite DirectedMoverDisk.mover_disk_name_step. cbn [mover_disk_unname].
    replace ((6+mover_disk_name depth i) =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace ((6+mover_disk_name depth i) =? 5) with false by (symmetry; apply Nat.eqb_neq; lia).
    now replace (6+mover_disk_name depth i-6) with (mover_disk_name depth i) by lia; rewrite IH.
Qed.

Theorem directed_mover_sparse_unique_source g depth st :
  g <= 1 ->
  let K := DirectedMoverDisk.mover_source_with_frame g depth in
  let C := disk g depth in
  let rho := mover_disk_name depth in
  let D := now K st in
  let names := rest st in
  Permutation names (map rho (seq 0 (length C))) ->
  (forall i, i < length C -> D (rho i) = ren_ty rho (tyat C i)) ->
  the_cell D names (D 0) [GN 0 [GE (rho (length C-1))]].
Proof.
  intros gap K C rho D names perm look.
  assert (complete : cell_value_args_complete (tyat C 0)).
  { unfold C. destruct depth; [exact I|].
    rewrite (Logic.proj1 (Logic.proj2 (mover_disk_head_step g depth))). cbn [cell_value_args_complete].
    split; constructor. }
  assert (nonempty : 0 < length C).
  { unfold C. destruct depth; [change (0<3); lia|]. rewrite (Logic.proj2 (ds g depth)). cbn [length]. lia. }
  pose proof (the_cell_rename rho (mover_disk_unname depth) (tyat C) D
    (seq 0 (length C)) (tyat C 0) [GN 0 [GE (length C-1)]]
    (mover_disk_unname_left depth)
    (fun i inside => look i ltac:(apply in_seq in inside; lia)) complete
    (directed_mover_disk_unique_source g depth gap)) as filled.
  change (the_cell D (map rho (seq 0 (length C))) (ren_ty rho (tyat C 0)) [GN 0 [GE (rho (length C-1))]]) in filled.
  rewrite <- (look 0 nonempty) in filled.
  exact (the_cell_domain D _ names _ _ (Permutation_sym perm) filled).
Qed.
