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
Definition y1' (q0_ q1_ q2_ q3_ : trip) := stp [(0, A1m); (1, A2m); (2, tn A3m); (0, X9); (3, X7); (1, Zd); (2, Zu)]
  [mk 3 2 (A3m) (fun g s => tn (g 2)) q0_; mk 4 6 (A1) (fun g s => lp (tn (g 3)) [g 0; g 5]) q1_; mk 6 7 (A2) (fun g s => lp (tn (g 5)) [g 1; g 6]) q2_; mk 5 7 (A3) (fun g s => lp (tn (g 4)) [s 0; g 6]) q3_]
  (fun g s => lp (s 1) [s 2; tn (s 3)]) (fun g s => lp (tn (g 3)) [g 0; g 1; g 2; g 4]).
Lemma y1'_ok q0_ q1_ q2_ q3_ : tok QX (A3m) (tn ((tn A3m))) q0_ -> tok QX (A1) (lp (tn ((X9))) [(A1m); (Zd)]) q1_ -> tok QX (A2) (lp (tn ((Zd))) [(A2m); (Zu)]) q2_ -> tok QX (A3) (lp (tn ((X7))) [(A3m); (Zu)]) q3_ -> tok QX (nNx) (lp (tn X9) [A1m; A2m; tn A3m; X7]) (y1' q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros h0_ h1_ h2_ h3_. unfold y1'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, (h3_, tt))))|vmr|vmr|vmr]. Qed.
Definition y1 := y1' (z4) (z1) (z2) (z3).
Lemma y1_ok : tok QX (nNx) (lp (tn X9) [A1m; A2m; tn A3m; X7]) y1. Proof. exact (y1'_ok _ _ _ _ (z4_ok) (z1_ok) (z2_ok) (z3_ok)). Qed.
Definition y2' (q0_ q1_ q2_ : trip) := stp [(0, A1m); (1, A2m); (2, tn A3m); (0, X9); (4, D_); (3, X7); (6, U_)]
  [mk 0 5 (Dm_) (fun g s => lp (g 3) [g 4]) q0_; mk 3 7 (Um_) (fun g s => lp (g 5) [g 6]) q1_; mk 4 6 (nNx) (fun g s => lp (tn (g 3)) [g 0; g 1; g 2; g 5]) q2_]
  (fun g s => lp (tn (s 0)) [g 0; g 1; g 2; s 1]) (fun g s => lp (tn (g 4)) [s 2; g 6]).
Lemma y2'_ok q0_ q1_ q2_ : tok QX (Dm_) (lp ((X9)) [(D_)]) q0_ -> tok QX (Um_) (lp ((X7)) [(U_)]) q1_ -> tok QX (nNx) (lp (tn ((X9))) [(A1m); (A2m); (tn A3m); (X7)]) q2_ -> tok QX (ARg qi qU qD) (lp (tn D_) [nNx; U_]) (y2' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold y2'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition y2 := y2' (z6) (z5) (y1).
Lemma y2_ok : tok QX (ARg qi qU qD) (lp (tn D_) [nNx; U_]) y2. Proof. exact (y2'_ok _ _ _ (z6_ok) (z5_ok) (y1_ok)). Qed.
Definition y3' (q0_ : trip) := stp [(0, D_); (0, A1); (2, A2); (3, tn A3); (4, U_)]
  [mk 0 4 (nNx) (fun g s => lp (g 1) [g 2; g 3]) q0_]
  (fun g s => lp (tn (g 0)) [s 0; g 4]) (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 4]).
Lemma y3'_ok q0_ : tok QX (nNx) (lp ((A1)) [(A2); (tn A3)]) q0_ -> tok QX (lp (tn D_) [nNx; U_]) (ARg qi' qU' qD') (y3' q0_).
Proof. destruct q0_ as [[? ?] ?]. intros h0_. unfold y3'. apply stp_ok'; [vmr|vmr|knownv (h0_, tt)|vmr|vmr|vmr]. Qed.
Definition y3 := y3' (z7).
Lemma y3_ok : tok QX (lp (tn D_) [nNx; U_]) (ARg qi' qU' qD') y3. Proof. exact (y3'_ok _ (z7_ok)). Qed.
Definition yM' (q0_ q1_ : trip) := stp [(0, ARg qi' qU' qD')]
  [mk 0 1 (lp (tn D_) [nNx; U_]) (fun g s => g 0) q0_; mk 0 1 (ARg qi qU qD) (fun g s => s 0) q1_]
  (fun g s => s 1) (fun g s => g 0).
Lemma yM'_ok q0_ q1_ : tok QX (lp (tn D_) [nNx; U_]) ((ARg qi' qU' qD')) q0_ -> tok QX (ARg qi qU qD) ((lp (tn D_) [nNx; U_])) q1_ -> tok QX (ARg qi qU qD) (ARg qi' qU' qD') (yM' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold yM'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition yM := yM' (y3) (y2).
Lemma yM_ok : tok QX (ARg qi qU qD) (ARg qi' qU' qD') yM. Proof. exact (yM'_ok _ _ (y3_ok) (y2_ok)). Qed.
