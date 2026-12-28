(* Uniqueness: two arrows of the base change with the same components are equal (`same_arrows` in SameArrows.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA Core.BaseChange.Cylinder2L.
From CaTTExp Require Import Core.BaseChange.Cylinder2F Core.BaseChange.TwoArrowsB Core.BaseChange.TwoArrowsC Core.BaseChange.PointLadders Core.BaseChange.PointLaddersE Core.BaseChange.TwoArrowsD Core.BaseChange.TwoArrowsE Core.BaseChange.EndsOnly.
From CaTTExp Require Import Core.BaseChange.TwoArrowsF Core.BaseChange.TwoArrowsH.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
Import CaTTExp.Core.BaseChange.TwoArrowsB(zE,zY,zEp,zYi).
Import CaTTExp.Core.BaseChange.TwoArrowsA(zk).
Ltac two := match goal with ha : ?a < 2 |- _ => destruct a as [|[|?]]; [| |exfalso; lia] end.
(* the data of ZZ over U2 at the arrow a; the cells are variables *)
Definition RRe a := lp (t1_ a) [t2_ a; tn (zE a)]. Definition RRx a := lp (w1_ a) [w2_ a; tn (zY a)].
Definition RRc a := lp (f1_ a) [zEp a; lp (tn (zk a)) [tn (zYi a); f2_ a]].
Definition aZd a c1 c2 C (q1 q2 q4 : trip) := let '(x1, y1, z1) := q1 in let '(x2, y2, z2) := q2 in let '(x4, y4, z4) := q4 in
  Row 0 8 ++ [ul a; D5; tm (n5 0); tm (n5 1); j5 a; tm dH; dEE; dXX; c1; c2; C; pf (ld_ ps5 dsH 0); pf (ld_ ps5 dsH 1); lcdc a ps5 dsH; pf (ls (zE a)); pf (lt_ (zE a)); lw (zE a); pf (ls (zY a)); pf (lt_ (zY a)); lw (zY a);
   x1; y1; z1; x2; y2; z2; kN a; lea la_; lea lb_; refl_ n_cell (lty (zk a)) (kN a); x4; y4; z4].
Lemma aZd_ok a (ha : a < 2) c1 c2 C q1 q2 q4 : ok_tm name T U2 c1 (eq_ty (dE' c1)) -> ok_tm name T U2 c2 (eq_ty (dX' c2)) -> ok_tm name T U2 C (eq_ty (dCc C)) ->
  tok U2 (liv (jw a) (dE' c1)) (RRe a) q1 -> tok U2 (liv (jw a) (dX' c2)) (RRx a) q2 -> tok U2 (liv (jw a) (dCc C)) (RRc a) q4 -> ok_sub name T U2 (list_sub (aZd a c1 c2 C q1 q2 q4)) ZZ.
Proof.
  destruct q1 as [[x1 y1] z1], q2 as [[x2 y2] z2], q4 as [[x4 y4] z4]. intros h1 h2 h3 [[a1 a2] a3] [[b1 b2] b3] [[e1 e2] e3].
  apply (args_known _ _ [16; 17; 18; 28; 29; 30; 31; 32; 33; 38; 39; 40]); [clear - ha; two; vmc|].
  refine (ok_eq _ _ _ _ h1 _, (ok_eq _ _ _ _ h2 _, (ok_eq _ _ _ _ h3 _, (ok_eq _ _ _ _ a1 _, (ok_eq _ _ _ _ a2 _, (ok_eq _ _ _ _ a3 _, (ok_eq _ _ _ _ b1 _, (ok_eq _ _ _ _ b2 _, (ok_eq _ _ _ _ b3 _,
    (ok_eq _ _ _ _ e1 _, (ok_eq _ _ _ _ e2 _, (ok_eq _ _ _ _ e3 _, tt)))))))))))); clear - ha; two; vmr.
Qed.
Lemma toZ a (ha : a < 2) c1 c2 C q1 q2 q4 x y : let s := list_sub (aZd a c1 c2 C q1 q2 q4) in
  subst_ty (lsa zLL zRR) s = lsa (mD a) (liv (jw a) (eD' c1 c2 C)) /\ subst_ty (lsb zLL zRR) s = lsb (mD a) (liv (jw a) (eD' c1 c2 C)) /\ subst_ty (lsw zLL zRR x y) s = lsw (mD a) (liv (jw a) (eD' c1 c2 C)) (subst_tm x s) (subst_tm y s).
Proof. destruct q1 as [[x1 y1] z1], q2 as [[x2 y2] z2], q4 as [[x4 y4] z4]. intros s. unfold s. two; repeat split; vmr. Qed.
Lemma same_ladder2 a (ha : a < 2) c1 c2 C q1 q2 q4 (hs : ok_sub name T U2 (list_sub (aZd a c1 c2 C q1 q2 q4)) ZZ) (q : trip) : tok ZZ zLL zRR q ->
  tok U2 (mD a) (liv (jw a) (eD' c1 c2 C)) (q3t (fun t => sub_ t (aZd a c1 c2 C q1 q2 q4)) q).
Proof.
  destruct q as [[x y] c]. intros [[da db] dc]. destruct (toZ a ha c1 c2 C q1 q2 q4 x y) as [p1 [p2 p3]].
  exact (puts _ _ _ _ _ _ ZZ_ok hs da p1, puts _ _ _ _ _ _ ZZ_ok hs db p2, puts _ _ _ _ _ _ ZZ_ok hs dc p3).
Qed.
Definition sZ a := q3t (fun t => sub_ t (aZd a gE gX (pf C2) (m1 a) (m2 a) (c1 a))) zsf.
Lemma sZ_ok a (ha : a < 2) : tok U2 (mD a) (liv (jw a) (eD' gE gX (pf C2))) (sZ a).
Proof. exact (same_ladder2 a ha _ _ _ _ _ _ (aZd_ok a ha _ _ _ _ _ _ gE_ok gX_ok (toU2 _ _ C2_ty) (m1_ok a ha) (m2_ok a ha) (c1_ok a ha)) _ zsf_ok). Qed.
