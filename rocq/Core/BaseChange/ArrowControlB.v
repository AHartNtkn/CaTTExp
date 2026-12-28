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
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Definition H_ : Ty name := arr (hom (v 5) jP) (v 6) (v 7).
Definition Dc : list (Ty name) := let H := arr (ob 0 1) (v 2) (v 3) in [star; star; ob 0 1; ob 0 1; H; H; eqv H (v 4) (v 5); star; ob 1 7].
Definition ldg D g x := cdtl (lde (v 0) D (ai (wh (aw (v 0) (v 1) (v 2) (v 3) x) (mp (v 1) D g))) (v 0) (turn (grf (cmp (mp (v 0) (v 1) (v 2)) (mp (v 1) D g)))) (turn (grf (cmp (mp (v 0) (v 1) (v 3)) (mp (v 1) D g)))) (v 0)).
Definition Bc D g : Ty name := arr (hom (v 0) D) (comp (v 0) (v 1) (v 2) D g) (comp (v 0) (v 1) (v 3) D g).
Definition cwd l l' h := under Dc (Bc (v 7) (v 8)) (ldg (v 7) (v 8) (v 4)) (ldg (v 7) (v 8) (v 5)) [v 5; jP; v 6; v 7; l; l'; h; v 3; tm jdn].
Definition D3 : list (Ty name) := let C := arr (ob 0 1) (v 2) (v 3) in [star; star; ob 0 1; ob 0 1; C; C; C; eqv C (v 4) (v 5); eqv C (v 5) (v 6)].
Definition t3 x y z p q := under D3 (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 6) [v 5; v 3; ad_; bd_; x; y; z; p; q].
(* 0-8 AS, 9 10 two arrows, 11 β, 12 : 9 ≡ 10, 13 : 10 ▹ down ≡ β, 14 : 9 ▹ down ≡ 8 ▹ down, 15 : 8 ▹ down ≡ β *)
Definition DGl := ASl ++ [H_; H_; Tb; eqv H_ (v 9) (v 10); eqv Tb (ldn (v 10)) (v 11); eqv Tb (ldn (v 9)) (ldn (v 8)); eqv Tb (ldn (v 8)) (v 11)].
Definition SG : Ty name := eqv (eqv Tb (ldn (v 9)) (v 11)) (t3 (ldn (v 9)) (ldn (v 10)) (v 11) (cwd (v 9) (v 10) (v 12)) (v 13)) (t3 (ldn (v 9)) (ldn (v 8)) (v 11) (v 14) (v 15)).
Definition HA : Ty name := eqv H_ (v 9) (v 10).
Lemma DG_ok : ok_ctx name T (ctx_of DGl). Proof. apply closed_sound. vmc. Qed.
Lemma SG_ok : ok_ctx name T (extend (ctx_of DGl) SG). Proof. apply closed_sound. vmc. Qed.
(* at refl: 0-8 AS, 9 an arrow, 10 : 9 ▹ down ≡ 8 ▹ down *)
Definition DBl := ASl ++ [H_; eqv Tb (ldn (v 9)) (ldn (v 8))].
Definition rfH := refl_ n_cell H_ (v 9). Definition rfd := refl_ n_cell Tb (ldn (v 8)).
Definition atB := Row 0 9 ++ [v 9; v 9; ldn (v 8); rfH; v 10; v 10; rfd].
Definition SB := let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; arr (ob 0 1) (v 2) (v 3); star; ob 1 5; Bc (v 5) (v 6); eqv (Bc (v 5) (v 6)) (ldg (v 5) (v 6) (v 4)) (v 7)] in
  let H := arr (ob 0 1) (v 2) (v 3) in let B := Bc (v 5) (v 6) in let x := ldg (v 5) (v 6) (v 4) in
  let t p q y z := under D3 (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 6) [v 0; v 5; comp (v 0) (v 1) (v 2) (v 5) (v 6); comp (v 0) (v 1) (v 3) (v 5) (v 6); x; y; z; p; q] in
  let c := under Dc (Bc (v 7) (v 8)) (ldg (v 7) (v 8) (v 4)) (ldg (v 7) (v 8) (v 5)) [v 0; v 1; v 2; v 3; v 4; v 4; refl_ n_cell H (v 4); v 5; v 6] in
  under D (eqv B x (v 7)) (t c (v 8) x (v 7)) (t (v 8) (refl_ n_cell B (v 7)) (v 7) (v 7)) [v 5; jP; v 6; v 7; v 9; v 3; tm jdn; ldn (v 8); v 10].
Lemma DB_ok : ok_ctx name T (ctx_of DBl). Proof. apply closed_sound. vmc. Qed.
Lemma SB_ok : ok_tm name T (ctx_of DBl) SB (subst_ty SG (list_sub atB)). Proof. apply ctm_sound. vmc. Qed.
