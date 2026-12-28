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
Definition zs8' (q0_ q1_ : trip) := stp [(0, zg3); (0, zg10); (1, zg11)]
  [mk 2 3 (zl3) (fun g s => lp (tn (g 1)) [g 0; g 2]) q0_; mk 3 2 (zl3') (fun g s => tn (s 0)) q1_]
  (fun g s => s 1) (fun g s => lp (tn (g 2)) [tn (g 0); g 1]).
Lemma zs8'_ok q0_ q1_ : tok ZZ (zl3) (lp (tn ((zg10))) [(zg3); (zg11)]) q0_ -> tok ZZ (zl3') (tn ((zl3))) q1_ -> tok ZZ (zl3') (lp (tn zg11) [tn zg3; zg10]) (zs8' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold zs8'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition zs8 := zs8' (r8 zw jcl) (r4_ zl jcl).
Lemma zs8_ok : tok ZZ (zl3') (lp (tn zg11) [tn zg3; zg10]) zs8. Proof. exact (zs8'_ok _ _ (zp_l3) (zp_l3')). Qed.
Definition zs9' (q0_ q1_ : trip) := stp [(0, zg4); (0, zg12); (1, zg11); (1, tn zg3); (4, zg10)]
  [mk 2 3 (zl4) (fun g s => lp (tn (g 1)) [g 0; g 2]) q0_; mk 3 5 (zl3') (fun g s => lp (tn (g 2)) [g 3; g 4]) q1_]
  (fun g s => lthn (s 0) (s 1)) (fun g s => lp (tn (g 1)) [g 0; g 3; g 4]).
Lemma zs9'_ok q0_ q1_ : tok ZZ (zl4) (lp (tn ((zg12))) [(zg4); (zg11)]) q0_ -> tok ZZ (zl3') (lp (tn ((zg11))) [(tn zg3); (zg10)]) q1_ -> tok ZZ (lthn zl4 zl3') (lp (tn zg12) [zg4; tn zg3; zg10]) (zs9' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold zs9'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition zs9 := zs9' (r9 zw jdn di) (zs8).
Lemma zs9_ok : tok ZZ (lthn zl4 zl3') (lp (tn zg12) [zg4; tn zg3; zg10]) zs9. Proof. exact (zs9'_ok _ _ (zp_l4) (zs8_ok)). Qed.
Definition zsa' (q0_ : trip) := stp [(0, zg2); (0, zg9); (1, zg10); (1, zg3)]
  [mk 2 3 (zl2) (fun g s => lp (tn (g 1)) [g 0; g 2]) q0_]
  (fun g s => tn (s 0)) (fun g s => lp (tn (g 2)) [tn (g 0); g 1]).
Lemma zsa'_ok q0_ : tok ZZ (zl2) (lp (tn ((zg9))) [(zg2); (zg10)]) q0_ -> tok ZZ (tn zl2) (lp (tn zg10) [tn zg2; zg9]) (zsa' q0_).
Proof. destruct q0_ as [[? ?] ?]. intros h0_. unfold zsa'. apply stp_ok'; [vmr|vmr|knownv (h0_, tt)|vmr|vmr|vmr]. Qed.
Definition zsa := zsa' (r9 zw jup dp).
Lemma zsa_ok : tok ZZ (tn zl2) (lp (tn zg10) [tn zg2; zg9]) zsa. Proof. exact (zsa'_ok _ (zp_l2)). Qed.
Definition zsb' (q0_ q1_ q2_ : trip) := stp [(0, zg4); (0, zg12); (1, tn zg3); (3, zg10); (3, tn zg2); (5, zg9)]
  [mk 2 4 (lthn zl4 zl3') (fun g s => lp (tn (g 1)) [g 0; g 2; g 3]) q0_; mk 4 6 (tn zl2) (fun g s => lp (tn (g 3)) [g 4; g 5]) q1_; mk 2 6 (zk) (fun g s => lthn (s 0) (s 1)) q2_]
  (fun g s => s 2) (fun g s => lp (tn (g 1)) [g 0; g 2; g 4; g 5]).
Lemma zsb'_ok q0_ q1_ q2_ : tok ZZ (lthn zl4 zl3') (lp (tn ((zg12))) [(zg4); (tn zg3); (zg10)]) q0_ -> tok ZZ (tn zl2) (lp (tn ((zg10))) [(tn zg2); (zg9)]) q1_ -> tok ZZ (zk) (lthn ((lthn zl4 zl3')) ((tn zl2))) q2_ -> tok ZZ (zk) (lp (tn zg12) [zg4; tn zg3; tn zg2; zg9]) (zsb' q0_ q1_ q2_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?]. intros h0_ h1_ h2_. unfold zsb'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, (h2_, tt)))|vmr|vmr|vmr]. Qed.
Definition zsb := zsb' (zs9) (zsa) (v 35, v 36, v 37).
Lemma zsb_ok : tok ZZ (zk) (lp (tn zg12) [zg4; tn zg3; tn zg2; zg9]) zsb. Proof. exact (zsb'_ok _ _ _ (zs9_ok) (zsa_ok) (zp_k)). Qed.
