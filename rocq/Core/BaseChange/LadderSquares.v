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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto.
(* the cell at the bottom from the ladder: 0-18 Dhc, 19 β, 20 M, 21 : β ≡ M, 22 N, 23 : N ≡ r1'·r2', 24 the ladder; or 24 : M ≡ N *)
Definition zg w := lde (v 0) (v 1) (v 17) (v 19) (e01 2 7 8) (e01 4 11 12) w.
Definition Cz := cz 7 11.
Definition Dg0 : list (Ty name) := firstn 19 Dhc ++ [Cz; Cz; eqv Cz (v 19) (v 20); Cz; eqv Cz (v 22) (c3 7 9 11 13 15)].
Definition p3 x y z w p q r := under [star; star; ob 0 1; ob 0 1; cz 2 3; cz 2 3; cz 2 3; cz 2 3; eqv (cz 2 3) (v 4) (v 5); eqv (cz 2 3) (v 5) (v 6); eqv (cz 2 3) (v 6) (v 7)] (cz 2 3) (v 4) (v 7) ([v 0; v 1; v 7; v 11; x; y; z; w; p; q; r]).
Definition sy3 x y p := sy2 (v 0) (v 1) (v 7) (v 11) x y p.
Definition gof r := p3 (v 19) (v 20) (v 22) (c3 7 9 11 13 15) (v 21) r (v 23). (* β ≡ r1'·r2' *)
Definition Gof r := hcg (hargs xh yh (zg (v 0)) (v 18) (gof r)).
Definition sg0 := (Cz, v 20, v 22).
Definition Dgt := Dg0 ++ [lty (zg (v 0))]. Definition Dgr := Dg0 ++ [eqv Cz (v 20) (v 22)].
Definition sol_ t := uH Dgt sg0 (Row 0 24 ++ [t]).
Definition sg1 := (eqv Cz (v 20) (v 22), v 24, sol_ (Gof (v 24))).
Lemma sg_ok : ok_ctx name T (ctx_of Dgt) * ok_ctx name T (ctx_of Dgr) * ok_tm name T (ctx_of Dgt) (sol_ (v 24)) (tH sg0) * ok_tm name T (ctx_of Dgr) (uH Dgr sg1 (Row 0 25)) (tH sg1) * ok_tm name T (ctx_of Dgr) (Gof (v 24)) (lty (zg (v 0))).
Proof. split; [split; [split; [split|]|]|]; [apply closed_sound|apply closed_sound|apply ctm_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
Definition Dgc := Dgt ++ [lty (zg (v 0)); eqv (lty (zg (v 0))) (v 24) (v 25)].
Definition sg2 := (eqv Cz (v 20) (v 22), sol_ (v 24), sol_ (v 25)).
Lemma sg2_ok : ok_ctx name T (ctx_of Dgc) * ok_tm name T (ctx_of Dgc) (uH Dgc sg2 (Row 0 27)) (tH sg2). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* two cells r, r' with the same ladder τ *)
Definition Dge := Dg0 ++ [eqv Cz (v 20) (v 22); eqv Cz (v 20) (v 22); lty (zg (v 0)); eqv (lty (zg (v 0))) (Gof (v 24)) (v 26); eqv (lty (zg (v 0))) (Gof (v 25)) (v 26)].
Definition D5q : list (Ty name) := let C := eqv (cz 2 3) (v 4) (v 5) in [star; star; ob 0 1; ob 0 1; cz 2 3; cz 2 3; C; C; eqv C (v 6) (v 7); C; eqv C (v 7) (v 9); C; eqv C (v 11) (v 9); C; eqv C (v 13) (v 11)].
Definition D5T := (eqv (cz 2 3) (v 4) (v 5), v 6, v 13).
Definition geq := let g i := Row 0 24 ++ [v i] in let c i j := uH Dgc sg2 (Row 0 24 ++ [Gof (v i); v 26; v j]) in
  uH D5q D5T [v 0; v 1; v 7; v 11; v 20; v 22; v 24; sol_ (Gof (v 24)); uH Dgr sg1 (g 24); sol_ (v 26); c 24 27; sol_ (Gof (v 25)); c 25 28; v 25; uH Dgr sg1 (g 25)].
Lemma geq_ok : ok_ctx name T (ctx_of Dge) * ok_tm name T (ctx_of Dge) geq (eqv (eqv Cz (v 20) (v 22)) (v 24) (v 25)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
