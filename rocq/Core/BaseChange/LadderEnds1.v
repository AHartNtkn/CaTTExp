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
From CaTTExp Require Import Core.BaseChange.LadderEnds0.
Lemma zsc'_fa q0_ q1_ q2_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 q2_) -> free BZ (fst3 (zsc' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zsc'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zsc'_fb q0_ q1_ q2_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 q2_) -> free BZ (snd3 (zsc' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zsc'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
Lemma zsd'_fa q0_ q1_ q2_ : free BZ (fst3 q0_) -> free BZ (fst3 q1_) -> free BZ (fst3 q2_) -> free BZ (fst3 (zsd' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zsd'. apply part_free; [vm_compute; reflexivity|]. frees. Qed.
Lemma zsd'_fb q0_ q1_ q2_ : free BZ (snd3 q0_) -> free BZ (snd3 q1_) -> free BZ (snd3 q2_) -> free BZ (snd3 (zsd' q0_ q1_ q2_)).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. cbn [fst3 snd3 fst snd]. intros h0 h1 h2. unfold zsd'. apply part_free2; [vm_compute; reflexivity|]. frees. Qed.
