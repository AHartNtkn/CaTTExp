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
Definition zs4' (q0_ q1_ q2_ : trip) := stp [(0, tn zg1); (1, zg9); (2, tn zg13)]
  [mk 0 1 (zt1) (fun g s => g 0) q0_; mk 2 3 (zo1) (fun g s => g 2) q1_; mk 0 3 (zP1) (fun g s => lp (s 0) [g 1; s 1]) q2_]
  (fun g s => s 2) (fun g s => lp (g 0) [g 1; g 2]).
Lemma zs4'_ok q0_ q1_ q2_ : tok ZZ (zt1) ((tn zg1)) q0_ -> tok ZZ (zo1) ((tn zg13)) q1_ -> tok ZZ (zP1) (lp ((zt1)) [(zg9); (zo1)]) q2_ -> tok ZZ (zP1) (lp (tn zg1) [zg9; tn zg13]) (zs4' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold zs4'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition zs4 := zs4' (r10t (las zo zH jup) dp) (r10t zoE dp) (r10 (liv zo zfE) zEl dp (v 28, v 29, v 30)).
Lemma zs4_ok : tok ZZ (zP1) (lp (tn zg1) [zg9; tn zg13]) zs4. Proof. exact (zs4'_ok _ _ _ (zp_t1) (zp_o1) (zp_P1)). Qed.
Definition zs5' (q0_ q1_ : trip) := stp [(0, zg0); (0, tn zg1); (2, zg9); (3, tn zg13); (4, zg14)]
  [mk 0 4 (zP1) (fun g s => lp (g 1) [g 2; g 3]) q0_; mk 1 5 (zB1) (fun g s => lp (tn (g 0)) [s 0; g 4]) q1_]
  (fun g s => s 1) (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 4]).
Lemma zs5'_ok q0_ q1_ : tok ZZ (zP1) (lp ((tn zg1)) [(zg9); (tn zg13)]) q0_ -> tok ZZ (zB1) (lp (tn ((zg0))) [(zP1); (zg14)]) q1_ -> tok ZZ (zB1) (lp (tn zg0) [tn zg1; zg9; tn zg13; zg14]) (zs5' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold zs5'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition zs5 := zs5' (zs4) (r5 zo zfE dp).
Lemma zs5_ok : tok ZZ (zB1) (lp (tn zg0) [tn zg1; zg9; tn zg13; zg14]) zs5. Proof. exact (zs5'_ok _ _ (zs4_ok) (zp_B1)). Qed.
Definition zs6' (q0_ q1_ q2_ : trip) := stp [(0, zg5); (0, zg12); (2, tn zg15)]
  [mk 1 0 (zt3) (fun g s => tn (g 0)) q0_; mk 2 3 (zo3) (fun g s => g 2) q1_; mk 1 3 (zP3) (fun g s => lp (s 0) [g 1; s 1]) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 0)) [g 1; g 2]).
Lemma zs6'_ok q0_ q1_ q2_ : tok ZZ (zt3) (tn ((zg5))) q0_ -> tok ZZ (zo3) ((tn zg15)) q1_ -> tok ZZ (zP3) (lp ((zt3)) [(zg12); (zo3)]) q2_ -> tok ZZ (zP3) (lp (tn zg5) [zg12; tn zg15]) (zs6' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold zs6'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition zs6 := zs6' (r10t (las zo zH jdn) di) (r10t zoY di) (r10 (liv zo zfY) zYl di (v 31, v 32, v 33)).
Lemma zs6_ok : tok ZZ (zP3) (lp (tn zg5) [zg12; tn zg15]) zs6. Proof. exact (zs6'_ok _ _ _ (zp_t3) (zp_o3) (zp_P3)). Qed.
Definition zs7' (q0_ q1_ q2_ : trip) := stp [(0, zg5); (1, zg6); (0, zg12); (3, tn zg15); (4, zg16)]
  [mk 1 4 (zP3) (fun g s => lp (tn (g 0)) [g 2; g 3]) q0_; mk 2 5 (zB3) (fun g s => lp (tn (g 1)) [s 0; g 4]) q1_; mk 5 2 (zB3') (fun g s => tn (s 1)) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 4)) [tn (g 3); tn (g 2); g 0; g 1]).
Lemma zs7'_ok q0_ q1_ q2_ : tok ZZ (zP3) (lp (tn ((zg5))) [(zg12); (tn zg15)]) q0_ -> tok ZZ (zB3) (lp (tn ((zg6))) [(zP3); (zg16)]) q1_ -> tok ZZ (zB3') (tn ((zB3))) q2_ -> tok ZZ (zB3') (lp (tn zg16) [tn (tn zg15); tn zg12; zg5; zg6]) (zs7' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold zs7'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition zs7 := zs7' (zs6) (r5 zo zfY di) (r4_ zo (post_ zfY di)).
Lemma zs7_ok : tok ZZ (zB3') (lp (tn zg16) [tn (tn zg15); tn zg12; zg5; zg6]) zs7. Proof. exact (zs7'_ok _ _ _ (zs6_ok) (zp_B3) (zp_B3')). Qed.
