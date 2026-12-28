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
From CaTTExp Require Import Core.BaseChange.LadderSteps Core.BaseChange.PointLadders.
Definition zs1' (q0_ q1_ : trip) := stp [(0, zg0); (0, tn zg1); (2, zg2); (3, zg3); (3, zg7); (4, zg8)]
  [mk 1 5 (zA1) (fun g s => lp (tn (g 0)) [g 1; g 2; g 4]) q0_; mk 5 6 (zA2) (fun g s => lp (tn (g 4)) [g 3; g 5]) q1_]
  (fun g s => lthn (s 0) (s 1)) (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 5]).
Lemma zs1'_ok q0_ q1_ : tok ZZ (zA1) (lp (tn ((zg0))) [(tn zg1); (zg2); (zg7)]) q0_ -> tok ZZ (zA2) (lp (tn ((zg7))) [(zg3); (zg8)]) q1_ -> tok ZZ (zA12) (lp (tn zg0) [tn zg1; zg2; zg3; zg8]) (zs1' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold zs1'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition zs1 := zs1' (r6 zo zH jup dp) (r7 zo zH jcl).
Lemma zs1_ok : tok ZZ (zA12) (lp (tn zg0) [tn zg1; zg2; zg3; zg8]) zs1. Proof. exact (zs1'_ok _ _ (zp_A1) (zp_A2)). Qed.
Definition zs2' (q0_ q1_ : trip) := stp [(0, zg4); (0, zg5); (2, zg6); (1, zg8)]
  [mk 3 4 (zA3) (fun g s => lp (tn (g 2)) [tn (g 1); g 0; g 3]) q0_; mk 4 3 (zA3') (fun g s => tn (s 0)) q1_]
  (fun g s => s 1) (fun g s => lp (tn (g 3)) [tn (g 0); g 1; g 2]).
Lemma zs2'_ok q0_ q1_ : tok ZZ (zA3) (lp (tn ((zg6))) [tn ((zg5)); (zg4); (zg8)]) q0_ -> tok ZZ (zA3') (tn ((zA3))) q1_ -> tok ZZ (zA3') (lp (tn zg8) [tn zg4; zg5; zg6]) (zs2' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold zs2'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition zs2 := zs2' (r6 zo zH jdn di) (r4_ zo (assoc zH jdn di)).
Lemma zs2_ok : tok ZZ (zA3') (lp (tn zg8) [tn zg4; zg5; zg6]) zs2. Proof. exact (zs2'_ok _ _ (zp_A3) (zp_A3')). Qed.
Definition zs3' (q0_ q1_ q2_ : trip) := stp [(0, zg0); (0, tn zg1); (2, zg2); (3, zg3); (4, tn zg4); (5, zg5); (6, zg6); (4, zg8)]
  [mk 1 8 (zA12) (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 7]) q0_; mk 8 7 (zA3') (fun g s => lp (tn (g 7)) [g 4; g 5; g 6]) q1_; mk 1 7 (zLL) (fun g s => lthn (s 0) (s 1)) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 4; g 5; g 6]).
Lemma zs3'_ok q0_ q1_ q2_ : tok ZZ (zA12) (lp (tn ((zg0))) [(tn zg1); (zg2); (zg3); (zg8)]) q0_ -> tok ZZ (zA3') (lp (tn ((zg8))) [(tn zg4); (zg5); (zg6)]) q1_ -> tok ZZ (zLL) (lthn ((zA12)) ((zA3'))) q2_ -> tok ZZ (zLL) (zEND) (zs3' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold zs3'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition zs3 := zs3' (zs1) (zs2) (r3 zo zm).
Lemma zs3_ok : tok ZZ (zLL) (zEND) zs3. Proof. exact (zs3'_ok _ _ _ (zs1_ok) (zs2_ok) (zp_LL2)). Qed.
