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
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.PointLadders Core.BaseChange.PointLaddersA Core.BaseChange.PointLaddersB Core.BaseChange.PointLaddersC.
Definition zsc' (q0_ q1_ q2_ : trip) := stp [(0, tn zg1); (1, zg9); (2, tn zg13); (3, zg14); (2, tn zk); (5, tn zg15); (6, zg16); (0, zg0)]
  [mk 3 2 (zg13) (fun g s => tn (g 2)) q0_; mk 8 4 (zB1) (fun g s => lp (tn (g 7)) [g 0; g 1; g 2; g 3]) q1_; mk 4 7 (zB2) (fun g s => lp (tn (g 3)) [s 0; lp (g 4) [g 5; g 6]]) q2_]
  (fun g s => lthn (s 1) (s 2)) (fun g s => lp (tn (g 7)) [g 0; g 1; g 4; g 5; g 6]).
Lemma zsc'_ok q0_ q1_ q2_ : tok ZZ (zg13) (tn ((tn zg13))) q0_ -> tok ZZ (zB1) (lp (tn ((zg0))) [(tn zg1); (zg9); (tn zg13); (zg14)]) q1_ -> tok ZZ (zB2) (lp (tn ((zg14))) [(zg13); lp ((tn zk)) [(tn zg15); (zg16)]]) q2_ -> tok ZZ (zB12) (lp (tn zg0) [tn zg1; zg9; tn zk; tn zg15; zg16]) (zsc' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold zsc'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition zsc := zsc' (r11 zg13) (zs5) (v 38, v 39, v 40).
Lemma zsc_ok : tok ZZ (zB12) (lp (tn zg0) [tn zg1; zg9; tn zk; tn zg15; zg16]) zsc. Proof. exact (zsc'_ok _ _ _ (zp_g13) (zs5_ok) (zp_B2)). Qed.
Definition zsd' (q0_ q1_ q2_ : trip) := stp [(0, tn zg1); (1, zg2); (2, zg3); (3, tn zg4); (4, zg12); (5, tn zg15); (6, zg16); (1, zg9); (0, zg0)]
  [mk 4 3 (zg4) (fun g s => tn (g 3)) q0_; mk 5 8 (zk) (fun g s => lp (tn (g 4)) [s 0; tn (g 2); tn (g 1); g 7]) q1_; mk 9 7 (zB12) (fun g s => lp (tn (g 8)) [g 0; g 7; tn (s 1); g 5; g 6]) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 8)) [g 0; g 1; g 2; g 3; g 4; g 5; g 6]).
Lemma zsd'_ok q0_ q1_ q2_ : tok ZZ (zg4) (tn ((tn zg4))) q0_ -> tok ZZ (zk) (lp (tn ((zg12))) [(zg4); tn ((zg3)); tn ((zg2)); (zg9)]) q1_ -> tok ZZ (zB12) (lp (tn ((zg0))) [(tn zg1); (zg9); tn ((zk)); (tn zg15); (zg16)]) q2_ -> tok ZZ (zB12) (lp (tn zg0) [tn zg1; zg2; zg3; tn zg4; zg12; tn zg15; zg16]) (zsd' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold zsd'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition zsd := zsd' (r11 zg4) (zsb) (zsc).
Lemma zsd_ok : tok ZZ (zB12) (lp (tn zg0) [tn zg1; zg2; zg3; tn zg4; zg12; tn zg15; zg16]) zsd. Proof. exact (zsd'_ok _ _ _ (zp_g4) (zsb_ok) (zsc_ok)). Qed.
