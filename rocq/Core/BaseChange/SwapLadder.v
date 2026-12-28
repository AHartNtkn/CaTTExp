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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.EqualLadders.
(* the second ladder of a square replaced by an equal one: 0-20 as Dhc with y; 21 z, 22 y1's top q2, 23 : q2 ≡ r2; 24 q2', 25 : q2' ≡ r2'; 26 y1, 27; 28 F1, 29 : F ≡ F1·(r1 ◃ φ); 30 F1', 31; 32 *)
Definition cwg i x y p a b c := under [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 3 4; cl 0 1 3 4; eqv (cl 0 1 3 4) (v 6) (v 7)] (cl 0 1 2 4) (cc 0 1 2 3 5 4 6) (cc 0 1 2 3 5 4 7) [v 0; v 1; v a; v b; v c; v i; v x; v y; p].
Definition t3g a c x y z p q := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5); eqv (cl 0 1 2 3) (v 5) (v 6)] (cl 0 1 2 3) (v 4) (v 6) [v 0; v 1; v a; v c; x; y; z; p; q].
Definition yb1 w := lde (v 0) (v 1) (v 22) (v 24) (e01 3 9 10) (e01 4 11 12) w.
Definition Dyc : list (Ty name) := Dhc ++ [lty zh; cz 3 4; eqv (cz 3 4) (v 22) (v 6); cz 9 11; eqv (cz 9 11) (v 24) (v 15); lty (yb1 (v 0)); (let '(A, a, b) := Vof yh (yb1 (v 26)) (v 23) (v 25) in eqv A a b);
  eqv (cz 2 4) (v 17) (c3 2 3 4 5 22); eqv (eqv (cz 2 4) (v 17) (c3 2 3 4 5 6)) (v 18) (t3g 2 4 (v 17) (c3 2 3 4 5 22) (c3 2 3 4 5 6) (v 28) (cwg 5 22 6 (v 23) 2 3 4));
  eqv (cz 7 11) (v 19) (c3 7 9 11 13 24); eqv (eqv (cz 7 11) (v 19) (c3 7 9 11 13 15)) (v 20) (t3g 7 11 (v 19) (c3 7 9 11 13 24) (c3 7 9 11 13 15) (v 30) (cwg 13 24 15 (v 25) 7 9 11)); Hty xh (yb1 (v 26)) zh (v 28) (v 30)].
Definition yc1 := Hof xh yh zh (v 18) (v 20).
Lemma yc1_ok : ok_ctx name T (ctx_of Dyc) * ok_tm name T (ctx_of Dyc) (uH Dyc yc1 (Row 0 33)) (tH yc1). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* the cell at the bottom is the one of so0 *)
Definition un0 := (eqv (cz 7 11) (v 19) (c3 7 9 11 13 15), v 20, uH Dso so0 (Row 0 20 ++ [v 21])).
Lemma un_ok : ok_ctx name T (ctx_of Dh1) * ok_tm name T (ctx_of Dh1) (uH Dh1 un0 (Row 0 23)) (tH un0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
