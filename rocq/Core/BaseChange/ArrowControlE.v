(* Uniqueness with control: the cell between two arrows with the same components can be chosen with a given image in X (ArrowControlU.v). *)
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
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA Core.BaseChange.ExactArrowB Core.BaseChange.EndsOnly Core.BaseChange.ExactArrowC Core.BaseChange.MoveArrowEnds.
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE Core.BaseChange.ExactArrowF Core.BaseChange.ExactArrowG Core.BaseChange.ExactArrowH Core.BaseChange.ExactArrowI Core.BaseChange.ExactArrowJ Core.BaseChange.LaterInduction.
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC Core.BaseChange.ArrowControlD.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Section Control.
Context (lam ds : Tm name) (hlam : ok_tm name T AL lam (arr (hom (v 5) jP) (v 6) (v 7))) (hds : ok_tm name T AL ds (lty (Dof lam ds))).
Local Notation claim := (claim lam ds).
Lemma ids_same : map (fun t => subst_tm t (list_sub (Row 0 9))) kl4 = kl4. Proof. vmr. Qed.
Lemma sc_kls : forallb (tm_in 15) (Row 0 15) = true /\ forallb (tm_in 13) kl2 = true /\ forallb (tm_in 11) kl3 = true. Proof. split; [|split]; vmr. Qed.
Lemma lens_ : 15 = len (jD ASl Ta (lup (v 8)) zs1) /\ 13 = len (jD ASl Tb (ldn (v 8)) zs2) /\ 11 = len (jD ASl Tz kz []). Proof. split; [|split]; vmr. Qed.
Lemma lgs_ : last_gaps Ta = true /\ last_gaps Tb = true /\ last_gaps Tz = true. Proof. split; [|split]; vmr. Qed.
Theorem K1 : forall G z, length z = 15 -> ok_sub name T G (list_sub z) CG -> claim G z.
Proof.
  destruct ctxs_ok as [[c1 c2] c3], ends_ok as [[a1 a2] a3], tys_ok as [[t1 t2] t3], kls_ok as [[k1 k2] k3], bases as [b1 [b2 b3]], kaps as [m1 [m2 m3]], idl as [i2 i3], sc_kls as [s1 [s2 s3]], lens_ as [l1 [l2 l3]], lgs_ as [g1 [g2 g3]].
  assert (n2 : length kl2 = 15) by reflexivity. assert (n3 : length kl3 = 15) by reflexivity. assert (n1 : length (Row 0 15) = 15) by reflexivity.
  assert (x3 : forall G s, ok_sub name T G s (jD ASl Tz kz []) -> claim G (map (fun t => subst_tm t s) kl3)).
  { refine (step _ _ hlam hds ASl Tz kz [] kl3 11 l3 n3 s3 AS_ok t3 a3 g3 c3 k3 _). rewrite b3, m3. exact (base_ _ _ hlam hds). }
  assert (x2 : forall G s, ok_sub name T G s (jD ASl Tb (ldn (v 8)) zs2) -> claim G (map (fun t => subst_tm t s) kl2)).
  { refine (step _ _ hlam hds ASl Tb (ldn (v 8)) zs2 kl2 13 l2 n2 s2 AS_ok t2 a2 g2 c2 k2 _). rewrite b2, m2. exact (x3 _ _ i3). }
  assert (x1 : forall G s, ok_sub name T G s (jD ASl Ta (lup (v 8)) zs1) -> claim G (map (fun t => subst_tm t s) (Row 0 15))).
  { refine (step _ _ hlam hds ASl Ta (lup (v 8)) zs1 (Row 0 15) 15 l1 n1 s1 AS_ok t1 a1 g1 c1 k1 _). rewrite b1, m1. exact (x2 _ _ i2). }
  clear x2 x3. intros G z hz hs. specialize (x1 G (list_sub z) hs). assert (e : map (fun t => subst_tm t (list_sub z)) (Row 0 15) = z); [|now rewrite e in x1].
  clear - hz. do 15 (destruct z as [|? z]; [discriminate hz|]). destruct z; [reflexivity|discriminate hz].
Qed.
End Control.
