(* An arrow of the base change moved along equations at its ends, with its components. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.Desc Core.DescExamples Core.CocartesianForm.
From CaTTExp Require Import Core.LastLifts Core.CocartesianEquiv Core.InvertibleLift Core.GroupoidFibrations Core.Equations Core.InductionEvery Core.PointMorphisms Core.OverIdentity.
From CaTTExp Require Import Core.BaseChange.ProblemCells Core.BaseChange.SolveCoherences.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (Equations.turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints.
From CaTTExp Require Import Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderLadder Core.BaseChange.Ladders Core.BaseChange.LadderSteps.
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.MoveArrowA.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
From CaTTExp Require Import Core.CircleLoops Core.CellsByPoints Core.BaseChange.ThirdValue Core.BaseChange.ThirdValueAt Core.BaseChangeArrow Core.BaseChange.ThirdChoice Core.BaseChange.MoveArrowA Core.BaseChange.MoveArrow.
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA Core.BaseChange.ExactArrowB Core.BaseChange.EndsOnly.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* The ends of the calculation do not see the arrows, and each end does not see the other *)
Definition BXa := seq 17 22. Definition BXb := seq 6 11 ++ seq 28 11.
Ltac frees := match goal with |- Forall _ ?l => let l' := eval vm_compute in l in change l with l' end; repeat (apply Forall_cons; [first [assumption|match goal with h : free ?B ?a |- free _ ?b => change (free B a); exact h end|apply free_vm; vmc]|]); apply Forall_nil.
Lemma y1'_fa q0_ q1_ q2_ q3_ : free BXa (fst3 q0_) -> free BXa (fst3 q1_) -> free BXa (fst3 q2_) -> free BXa (fst3 q3_) -> free BXa (fst3 (y1' q0_ q1_ q2_ q3_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3. unfold y1'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma y1_fa : free BXa (fst3 y1). Proof. apply y1'_fa; [apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma y1'_fb q0_ q1_ q2_ q3_ : free BXb (snd3 q0_) -> free BXb (snd3 q1_) -> free BXb (snd3 q2_) -> free BXb (snd3 q3_) -> free BXb (snd3 (y1' q0_ q1_ q2_ q3_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2 h3. unfold y1'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma y1_fb : free BXb (snd3 y1). Proof. apply y1'_fb; [apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma y2'_fa q0_ q1_ q2_ : free BXa (fst3 q0_) -> free BXa (fst3 q1_) -> free BXa (fst3 q2_) -> free BXa (fst3 (y2' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold y2'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma y2_fa : free BXa (fst3 y2). Proof. apply y2'_fa; [apply free_vm; vmc|apply free_vm; vmc|exact y1_fa]. Qed.
Lemma y2'_fb q0_ q1_ q2_ : free BXb (snd3 q0_) -> free BXb (snd3 q1_) -> free BXb (snd3 q2_) -> free BXb (snd3 (y2' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold y2'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma y2_fb : free BXb (snd3 y2). Proof. apply y2'_fb; [apply free_vm; vmc|apply free_vm; vmc|exact y1_fb]. Qed.
Lemma y3'_fa q0_ : free BXa (fst3 q0_) -> free BXa (fst3 (y3' q0_)).
Proof. destruct q0_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0. unfold y3'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma y3_fa : free BXa (fst3 y3). Proof. apply y3'_fa; [apply free_vm; vmc]. Qed.
Lemma y3'_fb q0_ : free BXb (snd3 q0_) -> free BXb (snd3 (y3' q0_)).
Proof. destruct q0_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0. unfold y3'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma y3_fb : free BXb (snd3 y3). Proof. apply y3'_fb; [apply free_vm; vmc]. Qed.
Lemma yM'_fa q0_ q1_ : free BXa (fst3 q0_) -> free BXa (fst3 q1_) -> free BXa (fst3 (yM' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold yM'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma yM_fa : free BXa (fst3 yM). Proof. apply yM'_fa; [exact y3_fa|exact y2_fa]. Qed.
Lemma yM'_fb q0_ q1_ : free BXb (snd3 q0_) -> free BXb (snd3 q1_) -> free BXb (snd3 (yM' q0_ q1_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1. unfold yM'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma yM_fb : free BXb (snd3 yM). Proof. apply yM'_fb; [exact y3_fb|exact y2_fb]. Qed.
