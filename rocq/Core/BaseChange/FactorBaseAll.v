(* A factorisation of the image in E gives a factorisation in the base change (`factor_base` in FactorBaseAll.v). *)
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
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC Core.BaseChange.ArrowControlD Core.BaseChange.ArrowControlE.
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH Core.BaseChange.ArrowControlI Core.BaseChange.ArrowControlJ Core.BaseChange.ArrowControlK Core.BaseChange.ArrowControlL Core.BaseChange.ArrowControlM.
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT Core.BaseChange.ArrowControlU.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT Core.BaseChange.ArrowControlU.
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.FactorIntoOk Core.BaseChange.FactorIntoAt Core.BaseChange.LadderSquares Core.BaseChange.BaseTriangle Core.BaseChange.FactorBase.
From CaTTExp Require Import Core.BaseChange.FactorBaseAt Core.BaseChange.FactorBaseTypes.
(* A factorisation of the image in E gives one in the base change *)
Definition dT l := lty (Dt a7 a8 l (v 23) (v 0)).
Lemma dT_is l2 : dT l2 = subst_ty (dT (v 35)) (list_sub (Row 0 35 ++ [l2])). Proof. vmr. Qed.
Lemma DT_in : ty_in 36 (dT (v 35)) = true. Proof. vmr. Qed.
Theorem factor_base : {w : Tm name & {mu : Tm name & {ka : Tm name & {rh : Tm name & (ok_tm name T ZC w (tyH a7 a8) * ok_tm name T ZC mu (tMu w) * ok_tm name T ZC ka (tKa w) * ok_tm name T ZC rh (tRh w mu ka))%type}}}}.
Proof.
  destruct at_YC as [l2 [u2 [d2 [w2 [[[h1 h2] h3] h4]]]]]. destruct (at_CC _ _ _ _ h1 h2 h3 h4) as [h [n [hh hn]]]. fold (mT l2) in hh. fold (dT l2) in h3. pose proof sZ_ok as o.
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ YC_ok o h1) as k1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ YC_ok o h3) as k3. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ YC_ok o hh) as k5. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ YC_ok o hn) as k6.
  rewrite (nT_is l2 u2 d2 w2 h) in k6. rewrite ty_list in k6 by exact BT_in. rewrite map_app in k6. change (map (fun t => subst_tm t (list_sub sZ)) [l2; u2; d2; w2; h]) with [subst_tm l2 (list_sub sZ); subst_tm u2 (list_sub sZ); subst_tm d2 (list_sub sZ); subst_tm w2 (list_sub sZ); subst_tm h (list_sub sZ)] in k6. rewrite row_Z in k6.
  rewrite (mT_is l2) in k5. rewrite ty_list in k5 by exact MT_in. rewrite map_app in k5. change (map (fun t => subst_tm t (list_sub sZ)) [l2]) with [subst_tm l2 (list_sub sZ)] in k5. rewrite row_Z in k5. rewrite MT_at in k5.
  rewrite (dT_is l2) in k3. rewrite ty_list in k3 by exact DT_in. rewrite map_app in k3. change (map (fun t => subst_tm t (list_sub sZ)) [l2]) with [subst_tm l2 (list_sub sZ)] in k3. rewrite row_Z in k3.
  set (S_ := list_sub sZ) in *. assert (e : forall A, subst_ty A S_ = subst_ty A S_) by reflexivity. clear e.
  set (L := subst_tm l2 S_) in *. set (D := subst_tm d2 S_) in *. set (H := subst_tm h S_) in *. set (N := subst_tm n S_) in *.
  assert (g : ok_sub name T ZC (list_sub (gfin L D H N)) (ctx_of Dfi)).
  { clearbody L D H N. clear - k1 k3 k5 k6. 
    revert k3 k6. generalize (subst_tm u2 S_) (subst_tm w2 S_). intros U W k3 k6.
    apply (args_known _ _ [10; 12; 14; 18]); [vmc|].
    refine (ok_eq _ _ _ _ k1 _, (ok_eq _ _ _ _ k3 _, (ok_eq _ _ _ _ k5 _, (ok_eq _ _ _ _ k6 _, tt)))); vmr. }
  destruct rhP_ok as [[w0 p1] p2]. exists L, H, (sub_ kaP (gfin L D H N)), (sub_ rhP (gfin L D H N)).
  pose proof (puts _ _ _ _ _ _ w0 g p1 eq_refl) as j1. pose proof (puts _ _ _ _ _ _ w0 g p2 eq_refl) as j2.
  split; [split; [split|]|].
  - refine (ok_eq _ _ _ _ k1 _). vmr.
  - refine (ok_eq _ _ _ _ k5 _). reflexivity.
  - refine (ok_eq _ _ _ _ j1 _). clear. generalize L D H N. intros. vmr.
  - refine (ok_eq _ _ _ _ j2 _). clear. generalize L D H N. intros. vmr.
Qed.
