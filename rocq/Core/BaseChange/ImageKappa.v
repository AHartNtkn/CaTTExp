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
(* A factorisation l2 in the base change over YC0 (0-30): 31 l2 : b → c and 32-37 its components, 38 : l1·l2 ≡ m, 39 : β2 ≡ k, 40 : g is what these give *)
Definition l12v := comp2 (v 5) jP a6 a7 (v 9) a8 (v 31). Definition rfv := refl_ n_cell (tyH a6 a8) l12v.
Definition i1v := aA a6 a7 (v 9). Definition i2v := aA a7 a8 (v 31). Definition i3v := aA a6 a8 l12v. Definition imv := aA a6 a8 (v 16).
Definition rfa := refl_ n_cell (tyU a6 a8) (v 17). Definition rfb := refl_ n_cell (tyD a6 a8) (v 19).
Definition Umv := Ut a6 a8 (v 16) (v 17) (v 18). Definition Dmv := Dt a6 a8 (v 16) (v 19) (v 20).
Definition mu38 := v 38.
Definition uv := ucg (vargs Umv (Ut a6 a8 l12v (v 17) (v 0)) (wv imv i3v mu38 jup) rfa). Definition dv := ucg (vargs Dmv (Dt a6 a8 l12v (v 19) (v 0)) (wv imv i3v mu38 jdn) rfb).
Definition Uzv := Ut a6 a8 l12v (v 17) uv. Definition Dzv := Dt a6 a8 l12v (v 19) dv.
Definition vU := Build_vq Umv Uzv (wv imv i3v mu38 jup) rfa (refl_ n_cell (lty Uzv) uv). Definition vD := Build_vq Dmv Dzv (wv imv i3v mu38 jdn) rfb (refl_ n_cell (lty Dzv) dv).
Definition qUv := q_so (Ut a6 a7 (v 9) (v 10) (v 11)) (Ut a7 a8 (v 31) (v 32) (v 33)) Uzv (wf i1v i2v i3v rfv jup). Definition qDv := q_so (Dt a6 a7 (v 9) (v 12) (v 13)) (Dt a7 a8 (v 31) (v 34) (v 35)) Dzv (wf i1v i2v i3v rfv jdn).
Definition fv_ := hF' qUv. Definition gv_ := hF' qDv.
Definition cwh a b c l x y p := (* l ◃ p on 2-cells: l·x ≡ l·y *) under [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 3 4; cl 0 1 3 4; eqv (cl 0 1 3 4) (v 6) (v 7)] (cl 0 1 2 4) (cc 0 1 2 3 5 4 6) (cc 0 1 2 3 5 4 7) [v 5; v 3; a; b; c; l; x; y; p].
Definition trv H a b x y z p q := under [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5); eqv (cl 0 1 2 3) (v 5) (v 6)] (cl 0 1 2 3) (v 4) (v 6) [v 5; H; a; b; x; y; z; p; q].
Definition ggv := trv (v 3) (adn a6) (adn a8) (v 19) (mD_ (adn a6) (adn a7) (adn a8) (v 12) (v 34)) (mD_ (adn a6) (adn a7) (adn a8) (v 12) (v 23)) gv_ (cwh (adn a6) (adn a7) (adn a8) (v 12) (v 34) (v 23) (v 39)).
Definition VCl := YC0l ++ blk a7 a8 31 ++ [eqv (tyH a6 a8) l12v (v 16); eqv (tyD a7 a8) (v 34) (v 23); eqv (eqv (tyD a6 a8) (v 19) (mD_ (adn a6) (adn a7) (adn a8) (v 12) (v 23))) (v 24) ggv].
Definition VC := ctx_of VCl.
Lemma VC_ok : ok_ctx name T VC. Proof. apply closed_sound. vmc. Qed.
Definition vR := let las' g h := v_as imv i3v mu38 g h in v_th (v_th (v_th (v_th (v_tn (v_po vD di)) (las' jdn di)) (v_iv imv i3v mu38 (turn jcl))) (v_tn (las' jup dp))) (v_po vU dp).
Definition Kacv := Kt a6 a8 (v 17) (v 19) (v 0).
Definition vK := v_ed vR Kacv Kacv (A0f a6) (A0f a8).
Definition qRv := let las' g h := q_as i1v i2v i3v rfv g h in q_th (q_th (q_th (q_th (q_tn (q_po qDv di)) (las' jdn di)) (q_iv i1v i2v i3v rfv (turn jcl))) (q_tn (las' jup dp))) (q_po qUv dp).
Definition qKv := q_ed qRv (Kt a6 a7 (v 10) (v 12) (v 0)) (Kt a7 a8 (v 32) (v 34) (v 0)) Kacv (A0f a6) (A0f a7) (A0f a8).
Definition kzv := v_w vK (v 21) (v 22) (Adn a6 a8 (v 19)) di (Aup a6 a8 (v 17)) dp.
Definition rho28 := uH Dhv hv0 (qa qKv ++ [v 14; v 15; v 36; v 37; v 21; kzv]).
