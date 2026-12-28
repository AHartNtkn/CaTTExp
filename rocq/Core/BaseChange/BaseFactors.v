(* Two factorisations in the base change are equal when their images in E are joined by a cell with the right image in S (`same_factor_base` in SameFactorBase.v). *)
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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.EqualLadders Core.BaseChange.ImageKappa Core.BaseChange.SwapLadder Core.BaseChange.ImageFactor Core.BaseChange.LaddersOver.
From CaTTExp Require Import Core.BaseChange.FactorIntoOk Core.BaseChange.FactorIntoAt Core.BaseChange.LadderSquares Core.BaseChange.BaseTriangle Core.BaseChange.FactorBase.
(* 0 W 1 P 2 X 3 d; 4 a 5 b 6 c; 7 l1, 8 β1, 9; 10 l2, 11 k, 12 κ : l2 ▹ d ≡ k; 13 m, 14 μ; 15 β, 16; 17 β2, 18; 19 r, 20 ρ *)
Definition dn2 := whisker (v 0) (v 1) (v 5) (v 6) (v 10) (v 2) (v 3).
Definition RRu := RR [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 10; v 13; v 14; v 11; v 12].
Definition Dul : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; cl 0 1 4 5; BX 4 5; lty (dl_ 4 5 (v 7) 8 (v 0)); cl 0 1 5 6; BX 5 6; eqv (BX 5 6) dn2 (v 11); cl 0 1 4 6; eqv (cl 0 1 4 6) ll (v 13); BX 4 6; lty (dl_ 4 6 (v 13) 15 (v 0));
  BX 5 6; lty (dl_ 5 6 (v 10) 17 (v 0)); eqv (BX 4 6) mP nP; eqv (eqv (BX 4 6) mP nP) RRu (v 19)].
Definition trl a c x y z p q := under D3t (cl 0 1 2 3) (v 4) (v 6) [v 0; v 2; pdn a; pdn c; x; y; z; p; q].
Definition kpL := trl 5 6 (v 17) dn2 (v 11) (sy2 (v 0) (v 2) (pdn 5) (pdn 6) dn2 (v 17) (stl (v 5) (v 6) (v 10) (v 17) (v 18))) (v 12).
Definition j1 := vaw 0 1 4 5 7. Definition j2 := vaw 0 1 5 6 10. Definition j3 := aw (v 0) (v 1) (v 4) (v 6) ll. Definition jm := vaw 0 1 4 6 13.
Definition dvL := ucg (vargs (dl_ 4 6 (v 13) 15 (v 16)) (dl_ 4 6 ll 15 (v 0)) (wv jm j3 (v 14) dd) (refl_ n_cell (BX 4 6) (v 15))).
Definition gvL := hF' (q_so (dl_ 4 5 (v 7) 8 (v 9)) (dl_ 5 6 (v 10) 17 (v 18)) (dl_ 4 6 ll 15 dvL) (wf j1 j2 j3 (refl_ n_cell (cl 0 1 4 6) ll) dd)).
Definition cwh0 a b c l x y p := under [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 3 4; cl 0 1 3 4; eqv (cl 0 1 3 4) (v 6) (v 7)] (cl 0 1 2 4) (cc 0 1 2 3 5 4 6) (cc 0 1 2 3 5 4 7) [v 0; v 2; a; b; c; l; x; y; p].
Definition trv0 H a b x y z p q := under D3t (cl 0 1 2 3) (v 4) (v 6) [v 0; H; a; b; x; y; z; p; q].
Definition cL x := comp2 (v 0) (v 2) (pdn 4) (pdn 5) (v 8) (pdn 6) x.
Definition ggL := trv0 (v 2) (pdn 4) (pdn 6) (v 15) (cL (v 17)) (cL (v 11)) gvL (cwh0 (pdn 4) (pdn 5) (pdn 6) (v 8) (v 17) (v 11) kpL).
Definition gfL r := subst_tm (gof (v 24)) (list_sub (gar ++ [r])).
Definition gkL := (eqv (BX 4 6) (v 15) (cL (v 11)), gfL (v 19), ggL).
Lemma gkL_ok : ok_ctx name T (ctx_of Dul) * ok_tm name T (ctx_of Dul) (uH Dul gkL (Row 0 21)) (tH gkL) * ok_tm name T (ctx_of Dul) kpL (eqv (BX 5 6) (v 17) (v 11)). Proof. split; [split|]; [apply closed_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
