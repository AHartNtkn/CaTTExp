(* The ends of an equation of ladders do not depend on the arrows, and agree for two parallel arrows. *)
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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderUnique Core.BaseChange.CylinderLadder Core.BaseChange.Ladders.
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.PointLadders Core.BaseChange.PointLaddersA Core.BaseChange.PointLaddersB Core.BaseChange.PointLaddersC Core.BaseChange.PointLaddersD Core.BaseChange.PointLaddersE Core.BaseChange.EndsOnly.
From CaTTExp Require Import Core.BaseChange.LadderEnds0 Core.BaseChange.LadderEnds1 Core.BaseChange.LadderEnds2.
Lemma zs1_fa : free BZ (fst3 zs1). Proof. apply zs1'_fa; [apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs1_fb : free BZ (snd3 zs1). Proof. apply zs1'_fb; [apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs2_fa : free BZ (fst3 zs2). Proof. apply zs2'_fa; [apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs2_fb : free BZ (snd3 zs2). Proof. apply zs2'_fb; [apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs3_fa : free BZ (fst3 zs3). Proof. apply zs3'_fa; [exact zs1_fa|exact zs2_fa|apply free_vm; vmc]. Qed.
Lemma zs3_fb : free BZ (snd3 zs3). Proof. apply zs3'_fb; [exact zs1_fb|exact zs2_fb|apply free_vm; vmc]. Qed.
Lemma zs4_fa : free BZ (fst3 zs4). Proof. apply zs4'_fa; [apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs4_fb : free BZ (snd3 zs4). Proof. apply zs4'_fb; [apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs5_fa : free BZ (fst3 zs5). Proof. apply zs5'_fa; [exact zs4_fa|apply free_vm; vmc]. Qed.
Lemma zs5_fb : free BZ (snd3 zs5). Proof. apply zs5'_fb; [exact zs4_fb|apply free_vm; vmc]. Qed.
Lemma zs6_fa : free BZ (fst3 zs6). Proof. apply zs6'_fa; [apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs6_fb : free BZ (snd3 zs6). Proof. apply zs6'_fb; [apply free_vm; vmc|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs7_fa : free BZ (fst3 zs7). Proof. apply zs7'_fa; [exact zs6_fa|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs7_fb : free BZ (snd3 zs7). Proof. apply zs7'_fb; [exact zs6_fb|apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs8_fa : free BZ (fst3 zs8). Proof. apply zs8'_fa; [apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs8_fb : free BZ (snd3 zs8). Proof. apply zs8'_fb; [apply free_vm; vmc|apply free_vm; vmc]. Qed.
Lemma zs9_fa : free BZ (fst3 zs9). Proof. apply zs9'_fa; [apply free_vm; vmc|exact zs8_fa]. Qed.
Lemma zs9_fb : free BZ (snd3 zs9). Proof. apply zs9'_fb; [apply free_vm; vmc|exact zs8_fb]. Qed.
Lemma zsa_fa : free BZ (fst3 zsa). Proof. apply zsa'_fa; [apply free_vm; vmc]. Qed.
Lemma zsa_fb : free BZ (snd3 zsa). Proof. apply zsa'_fb; [apply free_vm; vmc]. Qed.
Lemma zsb_fa : free BZ (fst3 zsb). Proof. apply zsb'_fa; [exact zs9_fa|exact zsa_fa|apply free_vm; vmc]. Qed.
Lemma zsb_fb : free BZ (snd3 zsb). Proof. apply zsb'_fb; [exact zs9_fb|exact zsa_fb|apply free_vm; vmc]. Qed.
Lemma zsc_fa : free BZ (fst3 zsc). Proof. apply zsc'_fa; [apply free_vm; vmc|exact zs5_fa|apply free_vm; vmc]. Qed.
Lemma zsc_fb : free BZ (snd3 zsc). Proof. apply zsc'_fb; [apply free_vm; vmc|exact zs5_fb|apply free_vm; vmc]. Qed.
Lemma zsd_fa : free BZ (fst3 zsd). Proof. apply zsd'_fa; [apply free_vm; vmc|exact zsb_fa|exact zsc_fa]. Qed.
Lemma zsd_fb : free BZ (snd3 zsd). Proof. apply zsd'_fb; [apply free_vm; vmc|exact zsb_fb|exact zsc_fb]. Qed.
Lemma zse_fa : free BZ (fst3 zse). Proof. apply zse'_fa; [exact zsd_fa|exact zs7_fa|apply free_vm; vmc]. Qed.
Lemma zse_fb : free BZ (snd3 zse). Proof. apply zse'_fb; [exact zsd_fb|exact zs7_fb|apply free_vm; vmc]. Qed.
Lemma zsf_fa : free BZ (fst3 zsf). Proof. apply zsf'_fa; [exact zs3_fa|exact zse_fa]. Qed.
Lemma zsf_fb : free BZ (snd3 zsf). Proof. apply zsf'_fb; [exact zs3_fb|exact zse_fb]. Qed.
