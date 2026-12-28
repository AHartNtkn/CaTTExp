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
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* Calculations with the base component, over any W, P, D *)
Definition H4 : Ty name := arr (ob 0 1) (v 2) (v 3).
Definition btr D g x y z p q := under D3 (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 6) [v 0; D; comp (v 0) (v 1) (v 2) D g; comp (v 0) (v 1) (v 3) D g; x; y; z; p; q].
Definition bcw D g l l' h := under Dc (Bc (v 7) (v 8)) (ldg (v 7) (v 8) (v 4)) (ldg (v 7) (v 8) (v 5)) [v 0; v 1; v 2; v 3; l; l'; h; D; g].
Definition bsy D g x y p := let C := arr (ob 0 1) (v 2) (v 3) in under [star; star; ob 0 1; ob 0 1; C; C; eqv C (v 4) (v 5)] C (v 5) (v 4) [v 0; D; comp (v 0) (v 1) (v 2) D g; comp (v 0) (v 1) (v 3) D g; x; y; p].
Definition tt_ x y z p q := under D3 (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 6) [v 0; v 1; v 2; v 3; x; y; z; p; q].
Definition ss_ x y p := under [star; star; ob 0 1; ob 0 1; H4; H4; eqv H4 (v 4) (v 5)] H4 (v 5) (v 4) [v 0; v 1; v 2; v 3; x; y; p].
(* rotation: x y z w at 4-7, a : x ≡ y, b : y ≡ w, e : x ≡ z, d : z ≡ w, N : a·b ≡ e·d gives e⁻¹·(a·b) ≡ d *)
Definition Drt : list (Ty name) := let H := H4 in [star; star; ob 0 1; ob 0 1; H; H; H; H; eqv H (v 4) (v 5); eqv H (v 5) (v 7); eqv H (v 4) (v 6); eqv H (v 6) (v 7); eqv (eqv H (v 4) (v 7)) (tt_ (v 4) (v 5) (v 7) (v 8) (v 9)) (tt_ (v 4) (v 6) (v 7) (v 10) (v 11))].
Definition ab := tt_ (v 4) (v 5) (v 7) (v 8) (v 9). Definition ed := tt_ (v 4) (v 6) (v 7) (v 10) (v 11).
Definition ei m := tt_ (v 6) (v 4) (v 7) (ss_ (v 4) (v 6) (v 10)) m.
Definition cong1 := (* x z w e m m' : m ≡ m' *) under [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 4) (v 5); eqv H4 (v 4) (v 6); eqv H4 (v 4) (v 6); eqv (eqv H4 (v 4) (v 6)) (v 8) (v 9)] (eqv H4 (v 5) (v 6))
   (tt_ (v 5) (v 4) (v 6) (ss_ (v 4) (v 5) (v 7)) (v 8)) (tt_ (v 5) (v 4) (v 6) (ss_ (v 4) (v 5) (v 7)) (v 9)) [v 0; v 1; v 2; v 3; v 4; v 6; v 7; v 10; ab; ed; v 12].
Definition can1 := under [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 4) (v 5); eqv H4 (v 5) (v 6)] (eqv H4 (v 5) (v 6)) (tt_ (v 5) (v 4) (v 6) (ss_ (v 4) (v 5) (v 7)) (tt_ (v 4) (v 5) (v 6) (v 7) (v 8))) (v 8) [v 0; v 1; v 2; v 3; v 4; v 6; v 7; v 10; v 11].
Definition tw_ s t x y z p q := let E := eqv H4 (v 4) (v 5) in under [star; star; ob 0 1; ob 0 1; H4; H4; E; E; E; eqv E (v 6) (v 7); eqv E (v 7) (v 8)] E (v 6) (v 8) [v 0; v 1; v 2; v 3; s; t; x; y; z; p; q].
Definition rot_ := tw_ (v 6) (v 7) (ei ab) (ei ed) (v 11) cong1 can1.
Lemma rot_ok : ok_ctx name T (ctx_of Drt) * ok_tm name T (ctx_of Drt) rot_ (eqv (eqv H4 (v 6) (v 7)) (ei ab) (v 11)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* cancelling on the right: x y w at 4 5 6, a a' : x ≡ y, b : y ≡ w, N : a·b ≡ a'·b *)
Definition Drc : list (Ty name) := [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 4) (v 5); eqv H4 (v 4) (v 5); eqv H4 (v 5) (v 6); eqv (eqv H4 (v 4) (v 6)) (tt_ (v 4) (v 5) (v 6) (v 7) (v 9)) (tt_ (v 4) (v 5) (v 6) (v 8) (v 9))].
Definition mb i := tt_ (v 4) (v 5) (v 6) (v i) (v 9). Definition mbb m := tt_ (v 4) (v 6) (v 5) m (ss_ (v 5) (v 6) (v 9)).
Definition cong2 := under [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 5) (v 6); eqv H4 (v 4) (v 6); eqv H4 (v 4) (v 6); eqv (eqv H4 (v 4) (v 6)) (v 8) (v 9)] (eqv H4 (v 4) (v 5))
   (tt_ (v 4) (v 6) (v 5) (v 8) (ss_ (v 5) (v 6) (v 7))) (tt_ (v 4) (v 6) (v 5) (v 9) (ss_ (v 5) (v 6) (v 7))) [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 9; mb 7; mb 8; v 10].
Definition D2c := [star; star; ob 0 1; ob 0 1; H4; H4; H4; eqv H4 (v 4) (v 5); eqv H4 (v 5) (v 6)].
Definition can2 i := under D2c (eqv H4 (v 4) (v 5)) (tt_ (v 4) (v 6) (v 5) (tt_ (v 4) (v 5) (v 6) (v 7) (v 8)) (ss_ (v 5) (v 6) (v 8))) (v 7) [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v i; v 9].
Definition can2' i := under D2c (eqv H4 (v 4) (v 5)) (v 7) (tt_ (v 4) (v 6) (v 5) (tt_ (v 4) (v 5) (v 6) (v 7) (v 8)) (ss_ (v 5) (v 6) (v 8))) [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v i; v 9].
Definition rc_ := tw_ (v 4) (v 5) (v 7) (mbb (mb 7)) (v 8) (can2' 7) (tw_ (v 4) (v 5) (mbb (mb 7)) (mbb (mb 8)) (v 8) cong2 (can2 8)).
Lemma rc_ok : ok_ctx name T (ctx_of Drc) * ok_tm name T (ctx_of Drc) rc_ (eqv (eqv H4 (v 4) (v 5)) (v 7) (v 8)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
