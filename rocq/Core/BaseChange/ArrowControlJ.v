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
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC Core.BaseChange.ArrowControlD Core.BaseChange.ArrowControlE.
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH Core.BaseChange.ArrowControlI.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* Two arrows l1 l2 joined through L1, M, L2, with cells to β that agree *)
Definition Lg i := ldg (v 7) (v 8) (v i). Definition B7 := Bc (v 7) (v 8).
Definition btb := btr (v 7) (v 8).
Definition nrm L l e p := btb (Lg l) (Lg L) (v 9) (bsy (v 7) (v 8) (Lg L) (Lg l) e) (btb (Lg L) (Lg 6) (v 9) (bcw (v 7) (v 8) (v L) (v 6) p) (v 10)).
Definition grp L l r e p d := [H4; eqv H4 (v L) (v l); eqv B7 (Lg L) (Lg l); eqv (eqv B7 (Lg L) (Lg l)) (bcw (v 7) (v 8) (v L) (v l) (v r)) (v e); eqv H4 (v L) (v 6); eqv B7 (Lg l) (v 9); eqv (eqv B7 (Lg l) (v 9)) (nrm L l (v e) (v p)) (v d)].
Definition Dal : list (Ty name) := [star; star; ob 0 1; ob 0 1; H4; H4; H4; star; ob 1 7; B7; eqv B7 (Lg 6) (v 9)] ++ grp 11 4 12 13 15 16 ++ grp 18 5 19 20 22 23.
Definition D4 : list (Ty name) := [star; star; ob 0 1; ob 0 1; H4; H4; H4; H4; H4; eqv H4 (v 5) (v 4); eqv H4 (v 5) (v 6); eqv H4 (v 7) (v 6); eqv H4 (v 7) (v 8)].
Definition hh := under D4 H4 (v 4) (v 8) [v 0; v 1; v 2; v 3; v 4; v 11; v 6; v 18; v 5; v 12; v 15; v 22; v 19].
Definition alg := under Dal (eqv B7 (Lg 4) (v 9)) (btb (Lg 4) (Lg 5) (v 9) (bcw (v 7) (v 8) (v 4) (v 5) hh) (v 23)) (v 16) (Row 0 25).
Lemma alg_ok : ok_ctx name T (ctx_of Dal) * ok_tm name T (ctx_of Dal) hh (eqv H4 (v 4) (v 5)) * ok_tm name T (ctx_of Dal) alg (eqv (eqv B7 (Lg 4) (v 9)) (btb (Lg 4) (Lg 5) (v 9) (bcw (v 7) (v 8) (v 4) (v 5) hh) (v 23)) (v 16)).
Proof. split; [split|]; [apply closed_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
