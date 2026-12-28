(* Every factorisation problem over an arrow of the base change, whose image in E is a cocartesian arrow after a map T → T₀, has a solution (`factorisation`). *)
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
From CaTTExp Require Import Core.BaseChange.FactorBaseAt Core.BaseChange.FactorBaseTypes Core.BaseChange.FactorBaseAll Core.BaseChange.FactorProblem.
Lemma more_ok G l D t A B : ok_sub name T G (list_sub l) D -> ok_tm name T G t B -> B = subst_ty A (list_sub l) -> ok_sub name T G (list_sub (l ++ [t])) (extend D A). Proof. intros h d ->. rewrite snoc_sub. now constructor. Qed.
Local Notation "'subs_' t l" := (subst_tm t (list_sub l)) (at level 10, t at next level, l at next level).
(* the solution in E, for the problem of EX *)
Definition esw := subst_tm (CS.sw CS.gs) (list_sub pE). Definition esm := subst_tm (CS.smu CS.gs) (list_sub pE). Definition esk := subst_tm (CS.ska CS.gs) (list_sub pE). Definition esr := subst_tm CR.R_ (list_sub pE).
Definition sF := sW1 ++ [esw; esm; esk; esr].
Definition tyF i s := subst_ty (nth i ZCl star) (list_sub s).
Lemma esw_ok : ok_tm name T EX esw (tyF 19 sW1).
Proof. refine (puts _ _ _ _ _ _ CS.PQ_ok pE_ok CS.sw_ok _). vmr. Qed.
Lemma row_pE : map (fun t => subst_tm t (list_sub pE)) (Row 0 15) = pE. Proof. vmr. Qed.
Lemma via_pE B xs : ty_in (15 + length xs) B = true -> subst_ty (subst_ty B (list_sub (Row 0 15 ++ xs))) (list_sub pE) = subst_ty B (list_sub (pE ++ map (fun t => subst_tm t (list_sub pE)) xs)).
Proof. intros h. rewrite ty_list by (rewrite length_app; exact h). now rewrite map_app, row_pE. Qed.
Definition HMt S := eqv (arr (ob 9 0) (rtc OverIdentity.gR (v 9) (v 10) 4) (v 11)) (comp2 (v 9) (v 0) (rtc OverIdentity.gR (v 9) (v 10) 4) (rtc OverIdentity.gR (v 9) (v 10) 5) (rlw OverIdentity.gR (v 9) (v 10)) (v 11) S) (v 12).
Definition HKt S := eqv (arr (ob 9 1) (rX OverIdentity.gR (v 9) (rtc OverIdentity.gR (v 9) (v 10) 5)) (rX OverIdentity.gR (v 9) (v 11))) (rwh OverIdentity.gR (v 9) (rtc OverIdentity.gR (v 9) (v 10) 5) (v 11) S) (v 13).
Definition RRt S M K := RR [v 9; v 0; v 1; v 2; rtc OverIdentity.gR (v 9) (v 10) 4; rtc OverIdentity.gR (v 9) (v 10) 5; v 11; rlw OverIdentity.gR (v 9) (v 10); S; v 12; M; v 13; K].
Definition HRt S M K := eqv (nth 14 CS.PQl star) (RRt S M K) (v 14).
Lemma ats : (forall S, HMt S = subst_ty (HMt (v 15)) (list_sub (Row 0 15 ++ [S]))) * (forall S, HKt S = subst_ty (HKt (v 15)) (list_sub (Row 0 15 ++ [S]))) * (forall S M K, HRt S M K = subst_ty (HRt (v 15) (v 16) (v 17)) (list_sub (Row 0 15 ++ [S; M; K]))).
Proof. split; [split|]; intros; vmr. Qed.
Lemma esmk_ok : ok_tm name T EX esm (subst_ty (HMt (v 15)) (list_sub (pE ++ [esw]))) * ok_tm name T EX esk (subst_ty (HKt (v 15)) (list_sub (pE ++ [esw]))) * ok_tm name T EX esr (subst_ty (HRt (v 15) (v 16) (v 17)) (list_sub (pE ++ [esw; esm; esk]))).
Proof.
  destruct ats as [[a b] c]. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ CS.PQ_ok pE_ok CS.smu_ok) as h1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ CS.PQ_ok pE_ok CS.ska_ok) as h2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ CS.PQ_ok pE_ok CR.R_ok) as h3.
  change (subst_ty _ (list_sub pE)) with (subst_ty (HMt (CS.sw CS.gs)) (list_sub pE)) in h1. rewrite a, via_pE in h1 by (clear; vmr).
  change (subst_ty _ (list_sub pE)) with (subst_ty (HKt (CS.sw CS.gs)) (list_sub pE)) in h2. rewrite b, via_pE in h2 by (clear; vmr).
  change (subst_ty _ (list_sub pE)) with (subst_ty (HRt (CS.sw CS.gs) (CS.smu CS.gs) (CS.ska CS.gs)) (list_sub pE)) in h3. rewrite c, via_pE in h3 by (clear; vmr).
  split; [split|]; [exact h1|exact h2|exact h3].
Qed.
Lemma sF_ok : ok_sub name T EX (list_sub sF) ZC.
Proof.
  destruct esmk_ok as [[a b] c]. pose proof esw_ok as d. revert a b c d. unfold sF. generalize esw esm esk esr. intros w m k r a b c d.
  assert (s : forall (l : list (Tm name)) x y z, l ++ x :: y :: z = (l ++ [x]) ++ y :: z) by (intros; now rewrite <- app_assoc). rewrite !s.
  change ZC with (extend (extend (extend (extend (ctx_of ZC0l) (tyY 31)) (tyY 32)) (tyY 33)) (tyY 34)).
  refine (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ (more_ok _ _ _ _ _ _ sW1_ok d _) a _) b _) c _); vmr.
Qed.
(* Every arrow λ of the base change with λ ▹ up cocartesian has factorisations: over the problem 11-16 *)
Lemma via_sF B xs : ty_in (23 + length xs) B = true -> subst_ty (subst_ty B (list_sub (Row 0 23 ++ xs))) (list_sub sF) = subst_ty B (list_sub (sF ++ map (fun t => subst_tm t (list_sub sF)) xs)).
Proof.
  intros h. assert (e : map (fun t => subst_tm t (list_sub sF)) (Row 0 23) = sF) by (unfold sF; generalize esw esm esk esr; intros; vmr). rewrite ty_list by (rewrite length_app; exact h). now rewrite map_app, e.
Qed.
Lemma atw : (forall w, tMu w = subst_ty (tMu (v 23)) (list_sub (Row 0 23 ++ [w]))) * (forall w, tKa w = subst_ty (tKa (v 23)) (list_sub (Row 0 23 ++ [w]))) * (forall w m k, tRh w m k = subst_ty (tRh (v 23) (v 24) (v 25)) (list_sub (Row 0 23 ++ [w; m; k]))).
Proof. split; [split|]; intros; vmr. Qed.
Definition fW := subst_ty CS.swT (list_sub pP). Definition fM w := subst_ty (HMt (v 15)) (list_sub (pP ++ [w])). Definition fK w := subst_ty (HKt (v 15)) (list_sub (pP ++ [w])). Definition fR w m k := subst_ty (HRt (v 15) (v 16) (v 17)) (list_sub (pP ++ [w; m; k])).
Theorem factorisation : {w : Tm name & {mu : Tm name & {ka : Tm name & {rh : Tm name & (ok_tm name T EX w fW * ok_tm name T EX mu (fM w) * ok_tm name T EX ka (fK w) * ok_tm name T EX rh (fR w mu ka))%type}}}}.
Proof.
  destruct factor_base as [w [m [k [r [[[h1 h2] h3] h4]]]]]. destruct atw as [[a b] c]. rewrite a in h2. rewrite b in h3. rewrite c in h4. pose proof sF_ok as o.
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ ZC_ok o h1) as k1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ ZC_ok o h2) as k2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ ZC_ok o h3) as k3. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ ZC_ok o h4) as k4.
  rewrite via_sF in k2 by (clear; vmr). rewrite via_sF in k3 by (clear; vmr). rewrite via_sF in k4 by (clear; vmr). cbn [map] in k2, k3, k4.
  exists (subst_tm w (list_sub sF)), (subst_tm m (list_sub sF)), (subst_tm k (list_sub sF)), (subst_tm r (list_sub sF)). revert k1 k2 k3 k4. generalize (subst_tm w (list_sub sF)) (subst_tm m (list_sub sF)) (subst_tm k (list_sub sF)) (subst_tm r (list_sub sF)). clear. unfold sF. generalize esw esm esk esr. intros x1 x2 x3 x4 w m k r k1 k2 k3 k4.
  split; [split; [split|]|]; [refine (ok_eq _ _ _ _ k1 _)|refine (ok_eq _ _ _ _ k2 _)|refine (ok_eq _ _ _ _ k3 _)|refine (ok_eq _ _ _ _ k4 _)]; vmr.
Qed.
