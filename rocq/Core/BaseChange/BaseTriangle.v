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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.LadderSquares.
(* 0 W 1 P 2 X 3 d : P → X; 4 a 5 b 6 c : W → P; 7 l1, 8 β1, 9 : l1 ▹ d ~ β1; 10 l2, 11 k, 12; 13 m, 14 : l1·l2 ≡ m; 15 β, 16 : m ▹ d ~ β *)
Definition dd := mpv 1 2 3. Definition dl_ a b l x w := lde (v 0) (v 2) (ai (wh (aw (v 0) (v 1) (v a) (v b) l) dd)) (v x) (turn (grf (cmp (mpv 0 1 a) dd))) (turn (grf (cmp (mpv 0 1 b) dd))) w.
Definition pdn i := comp (v 0) (v 1) (v i) (v 2) (v 3). Definition BX a b := arr (ob 0 2) (pdn a) (pdn b).
Definition ll := comp2 (v 0) (v 1) (v 4) (v 5) (v 7) (v 6) (v 10).
Definition Dcl : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; cl 0 1 4 5; BX 4 5; lty (dl_ 4 5 (v 7) 8 (v 0)); cl 0 1 5 6; BX 5 6; lty (dl_ 5 6 (v 10) 11 (v 0)); cl 0 1 4 6; eqv (cl 0 1 4 6) ll (v 13); BX 4 6; lty (dl_ 4 6 (v 13) 15 (v 0))].
Definition Dst : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; cl 0 1 4 5; BX 4 5; lty (dl_ 4 5 (v 6) 7 (v 0))].
Definition stl a b l x w := under Dst (BX 4 5) (whisker (v 0) (v 1) (v 4) (v 5) (v 6) (v 2) (v 3)) (v 7) [v 0; v 1; v 2; v 3; a; b; l; x; w].
Definition kaP := stl (v 5) (v 6) (v 10) (v 11) (v 12).
Definition mP := whisker (v 0) (v 1) (v 4) (v 6) (v 13) (v 2) (v 3). Definition l1P := whisker (v 0) (v 1) (v 4) (v 5) (v 7) (v 2) (v 3).
Definition nP := comp2 (v 0) (v 2) (pdn 4) (pdn 5) l1P (pdn 6) (v 11).
Definition eP := sy2 (v 0) (v 2) (pdn 4) (pdn 6) mP (v 15) (stl (v 4) (v 6) (v 13) (v 15) (v 16)).
Definition fP := under [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 5) (v 6); cl 0 1 3 4] (cl 0 1 2 4) (cc 0 1 2 3 5 4 8) (cc 0 1 2 3 6 4 8) [v 0; v 2; pdn 4; pdn 5; pdn 6; l1P; v 8; stl (v 4) (v 5) (v 7) (v 8) (v 9); v 11].
Definition RRl := RR [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 7; v 10; v 13; v 14; v 11; kaP].
Definition F12 := wf (vaw 0 1 4 5 7) (vaw 0 1 5 6 10) (aw (v 0) (v 1) (v 4) (v 6) ll) (refl_ n_cell (cl 0 1 4 6) ll) dd.
Definition LL w := dl_ 4 6 ll 15 w.
Definition gar := firstn 18 (hargs (dl_ 4 5 (v 7) 8 (v 9)) (dl_ 5 6 (v 10) 11 (v 12)) (LL (v 0)) F12 F12) ++ [F12; v 15; mP; eP; nP; fP].
Definition GG r := subst_tm (Gof (v 24)) (list_sub (gar ++ [r])).
Definition tau := under D3 (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 6) [v 0; v 2; pdn 4; pdn 6; cdtl (LL (v 0)); cdtl (dl_ 4 6 (v 13) 15 (v 0)); v 15; under Dc (Bc (v 7) (v 8)) (ldg (v 7) (v 8) (v 4)) (ldg (v 7) (v 8) (v 5)) [v 0; v 1; v 4; v 6; ll; v 13; v 14; v 2; v 3]; v 16].
Definition cm0 := (lty (LL (v 0)), GG RRl, tau).
Lemma cm_ok : ok_ctx name T (ctx_of Dcl) * ok_tm name T (ctx_of Dcl) RRl (eqv (BX 4 6) mP nP) * ok_tm name T (ctx_of Dcl) (GG RRl) (lty (LL (v 0))) * ok_tm name T (ctx_of Dcl) tau (lty (LL (v 0))). Proof. split; [split; [split|]|]; [apply closed_sound|apply ctm_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
Lemma cm1_ok : ok_tm name T (ctx_of Dcl) (uH Dcl cm0 (Row 0 17)) (tH cm0). Proof. apply ctm_sound; vmc. Qed.
Definition Dfi := Dcl ++ [eqv (BX 4 6) mP nP; eqv (lty (LL (v 0))) tau (GG (v 17))].
Definition Dy3 : list (Ty name) := let C := eqv (cz 2 3) (v 4) (v 5) in [star; star; ob 0 1; ob 0 1; cz 2 3; cz 2 3; C; C; eqv C (v 6) (v 7)].
Definition rhP := subst_tm geq (list_sub (gar ++ [RRl; v 17; tau; uH Dcl cm0 (Row 0 17); under Dy3 (eqv (cz 2 3) (v 4) (v 5)) (v 7) (v 6) [v 0; v 2; pdn 4; pdn 6; cdtl (LL (v 0)); v 15; tau; GG (v 17); v 18]])).
Lemma rhP_ok : ok_ctx name T (ctx_of Dfi) * ok_tm name T (ctx_of Dfi) kaP (eqv (BX 5 6) (whisker (v 0) (v 1) (v 5) (v 6) (v 10) (v 2) (v 3)) (v 11)) * ok_tm name T (ctx_of Dfi) rhP (eqv (eqv (BX 4 6) mP nP) RRl (v 17)). Proof. split; [split|]; [apply closed_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
