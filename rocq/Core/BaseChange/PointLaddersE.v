(* Two maps V → P compared over S, along an arrow of V. *)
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
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.PointLadders Core.BaseChange.PointLaddersA Core.BaseChange.PointLaddersB Core.BaseChange.PointLaddersC Core.BaseChange.PointLaddersD.
Definition zse' (q0_ q1_ q2_ : trip) := stp [(0, zg0); (0, tn zg1); (2, zg2); (3, zg3); (4, tn zg4); (5, zg5); (6, zg6); (5, zg12); (8, tn zg15); (9, zg16)]
  [mk 1 10 (zB12) (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 4; g 7; g 8; g 9]) q0_; mk 10 7 (zB3') (fun g s => lp (tn (g 9)) [tn (g 8); tn (g 7); g 5; g 6]) q1_; mk 1 7 (zRR) (fun g s => lthn (s 0) (s 1)) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 4; g 5; g 6]).
Lemma zse'_ok q0_ q1_ q2_ : tok ZZ (zB12) (lp (tn ((zg0))) [(tn zg1); (zg2); (zg3); (tn zg4); (zg12); (tn zg15); (zg16)]) q0_ -> tok ZZ (zB3') (lp (tn ((zg16))) [tn ((tn zg15)); tn ((zg12)); (zg5); (zg6)]) q1_ -> tok ZZ (zRR) (lthn ((zB12)) ((zB3'))) q2_ -> tok ZZ (zRR) (zEND) (zse' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold zse'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition zse := zse' (zsd) (zs7) (r3 zo zc).
Lemma zse_ok : tok ZZ (zRR) (zEND) zse. Proof. exact (zse'_ok _ _ _ (zsd_ok) (zs7_ok) (zp_RR)). Qed.
Definition zsf' (q0_ q1_ : trip) := stp [(0, zEND)]
  [mk 0 1 (zLL) (fun g s => g 0) q0_; mk 0 1 (zRR) (fun g s => g 0) q1_]
  (fun g s => s 0) (fun g s => s 1).
Lemma zsf'_ok q0_ q1_ : tok ZZ (zLL) ((zEND)) q0_ -> tok ZZ (zRR) ((zEND)) q1_ -> tok ZZ (zLL) (zRR) (zsf' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold zsf'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition zsf := zsf' (zs3) (zse).
Lemma zsf_ok : tok ZZ (zLL) (zRR) zsf. Proof. exact (zsf'_ok _ _ (zs3_ok) (zse_ok)). Qed.
