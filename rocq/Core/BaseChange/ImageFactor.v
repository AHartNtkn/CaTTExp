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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.EqualLadders Core.BaseChange.ImageKappa Core.BaseChange.SwapLadder.
(* the image of l2 in E is a factorisation of the image of the problem *)
Definition WLv := cdl (v 5) (v 0) (v 32) sb_ sc_. Definition wEv := lr' WLv.
Definition qEv := q_so A1L WLv MEL fv_. Definition mEi := hF' qEv.
Definition lwE := comp2 (v 5) (v 0) (v 25) (v 27) (v 29) cE wEv.
Definition muEv := sy2 (v 5) (v 0) (v 25) cE mE lwE mEi.
Definition Y1v := lthn (Kt a7 a8 (v 32) (v 34) (v 36)) (lpo WLv dp).
Definition kwv := wv (Adn a7 a8 (v 23)) (Adn a7 a8 (v 34)) (v 39) di.
Definition vEk := v_so K2S Y1v kwv. Definition kaEv := vF' vEk.
Definition REv := RE wEv muEv kaEv.
Definition qB1 := q_th (Build_hq (Kt a6 a7 (v 10) (v 12) (v 14)) (Kt a7 a8 (v 32) (v 34) (v 36)) (Kt a6 a8 (v 17) (v 19) (v 21)) (Fdn (v 12) (v 34) (v 19) gv_) (Fup (v 10) (v 32) (v 17) fv_) rho28) (q_po qEv dp).
(* g ▹ i is what gv ▹ i and κ' ▹ i give *)
Definition Dgk : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 3 4; cl 0 1 3 4; eqv (cl 0 1 3 4) (v 6) (v 7); cl 0 1 2 4; eqv (cl 0 1 2 4) (v 9) (cc 0 1 2 3 5 4 6);
  eqv (cl 0 1 2 4) (v 9) (cc 0 1 2 3 5 4 7); eqv (eqv (cl 0 1 2 4) (v 9) (cc 0 1 2 3 5 4 7)) (v 11) (t3g 2 4 (v 9) (cc 0 1 2 3 5 4 6) (cc 0 1 2 3 5 4 7) (v 10) (cwg 5 6 7 (v 8) 2 3 4)); star; ob 1 13].
Definition gk0 := let H := mpv 1 13 14 in let b1 := vaw 0 1 2 3 5 in let b2 := vaw 0 1 3 4 6 in let k := vaw 0 1 3 4 7 in let b := vaw 0 1 2 4 9 in
  let P f := comp2 (v 0) (v 13) (as_ (wh b1 H)) (at_ (wh b1 H)) (ai (wh b1 H)) (at_ (wh b2 H)) f in let x := ai (wh b H) in let y := P (ai (wh b2 H)) in let z := P (ai (wh k H)) in
  let a := as_ (wh b H) in let c := at_ (wh b H) in let m := at_ (wh b1 H) in
  let D3c := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5); eqv (cl 0 1 2 3) (v 5) (v 6)] in
  let cw := under [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 3 4; cl 0 1 3 4; eqv (cl 0 1 3 4) (v 6) (v 7)] (cl 0 1 2 4) (cc 0 1 2 3 5 4 6) (cc 0 1 2 3 5 4 7) [v 0; v 13; a; m; c; ai (wh b1 H); ai (wh b2 H); ai (wh k H); wv k b2 (v 8) H] in
  (eqv (arty (wh b H)) x z, wf b1 k b (v 11) H, under D3c (cl 0 1 2 3) (v 4) (v 6) [v 0; v 13; a; c; x; y; z; wf b1 b2 b (v 10) H; cw]).
Lemma gk_ok : ok_ctx name T (ctx_of Dgk) * ok_tm name T (ctx_of Dgk) (uH Dgk gk0 (Row 0 15)) (tH gk0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition gkv := uH Dgk gk0 [v 5; v 3; adn a6; adn a7; adn a8; v 12; v 34; v 23; v 39; v 19; gv_; v 24; v 40; v 1; v 4].
(* RR(μ, κ) from μ⁻¹ ▹ p and κ *)
Definition Drk := firstn 8 DRR ++ [cl 0 1 5 6; cl 0 1 4 6; eqv (cl 0 1 4 6) (v 9) (cc 0 1 4 5 7 6 8)] ++ skipn 11 DRR.
Definition rk0 := let H := mpv 1 2 3 in let A := vaw 0 1 4 5 7 in let w := vaw 0 1 5 6 8 in let m := vaw 0 1 4 6 9 in let P f := comp2 (v 0) (v 2) (as_ (wh A H)) (at_ (wh A H)) (ai (wh A H)) (at_ (wh w H)) f in
  let x := ai (wh m H) in let y := P (ai (wh w H)) in let z := P (v 11) in let a := as_ (wh m H) in let c := at_ (wh m H) in let b := at_ (wh A H) in
  let D3c := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5); eqv (cl 0 1 2 3) (v 5) (v 6)] in
  let cw := under [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 3 4; cl 0 1 3 4; eqv (cl 0 1 3 4) (v 6) (v 7)] (cl 0 1 2 4) (cc 0 1 2 3 5 4 6) (cc 0 1 2 3 5 4 7) [v 0; v 2; a; b; c; ai (wh A H); ai (wh w H); v 11; v 12] in
  (eqv (arty (wh m H)) x z, RR (Row 0 10 ++ [sy2 (v 0) (v 1) (v 4) (v 6) (v 9) (cc 0 1 4 5 7 6 8) (v 10); v 11; v 12]), under D3c (cl 0 1 2 3) (v 4) (v 6) [v 0; v 2; a; c; x; y; z; wf A w m (v 10) H; cw]).
Lemma rk_ok : ok_ctx name T (ctx_of Drk) * ok_tm name T (ctx_of Drk) (uH Drk rk0 (Row 0 13)) (tH rk0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition rkv := uH Drk rk0 [v 5; v 0; v 1; v 2; v 25; v 27; cE; v 29; wEv; mE; mEi; kS; kaEv].
Definition hEv := let h := hargs L1T K2S MT (Fdn (v 12) (v 23) (v 19) (v 24)) REv ++ [lw MT] in
  uH Dyc yc1 (h ++ [lr Y1v; kwv; lr' Y1v; kaEv; lw Y1v; vP vEk; hF qB1; gkv; hF' qB1; rkv; hP qB1]).
Definition rhEv := uH Dh1 un0 (hargs L1T K2S MT (Fdn (v 12) (v 23) (v 19) (v 24)) REv ++ [lw MT; hEv]).
