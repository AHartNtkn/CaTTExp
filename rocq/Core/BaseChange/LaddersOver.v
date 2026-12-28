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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.EqualLadders Core.BaseChange.SwapLadder.
Definition Dvi : list (Ty name) := [star; star; ob 0 1; ob 0 1; cz 2 3; cz 2 3; eqv (cz 2 3) (v 5) (v 4); eqv (cz 2 3) (v 5) (v 4); eqv (eqv (cz 2 3) (v 5) (v 4)) (v 7) (v 6)].
Definition vi0 := Vof (idl_ o1_) (idl_ o2_) (v 6) (v 7).
Lemma vi_ok : ok_ctx name T (ctx_of Dvi) * ok_tm name T (ctx_of Dvi) (uH Dvi vi0 (Row 0 9)) (tH vi0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition v_id (x z : arw) f f' p := Build_vq (idl_ x) (idl_ z) f f' (uH Dvi vi0 (o3 x z f ++ [f'; p])).
(* (h⁻¹) ▹ p and (h ▹ p)⁻¹ *)
Definition Dwy : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; cl 0 1 4 5; cl 0 1 4 5; eqv (cl 0 1 4 5) (v 6) (v 7)].
Definition wy0 := let H := mpv 1 2 3 in let x := vaw 0 1 4 5 6 in let y := vaw 0 1 4 5 7 in let w := under Dwy (arty (wh x H)) (ai (wh x H)) (ai (wh y H)) (Row 0 9) in
  (eqv (arty (wh x H)) (ai (wh y H)) (ai (wh x H)), wv x y (sy2 (v 0) (v 1) (v 4) (v 5) (v 6) (v 7) (v 8)) H, sy2 (v 0) (v 2) (as_ (wh x H)) (at_ (wh x H)) (ai (wh x H)) (ai (wh y H)) w).
Lemma wy_ok : ok_ctx name T (ctx_of Dwy) * ok_tm name T (ctx_of Dwy) (uH Dwy wy0 (Row 0 9)) (tH wy0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* other forms of the two ladders *)
Definition zvv w := lde (v 0) (v 1) (v 11) (v 13) ua_ uc_ w.
Definition Dvv : list (Ty name) := Dv1 ++ [lty xv; eqv (lty xv) (v 10) (v 17); lty zv; eqv (lty zv) (v 15) (v 19)].
Definition vv0 := Vof (xw_ (v 17)) (zvv (v 19)) (v 12) (v 14).
Lemma vv_ok : ok_ctx name T (ctx_of Dvv) * ok_tm name T (ctx_of Dvv) (uH Dvv vv0 (Row 0 21)) (tH vv0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition v_v q x' e z' e' := let '(Build_vq x z f f' p) := q in Build_vq (seta x x') (seta z z') f f' (uH Dvv vv0 (va q ++ [x'; e; z'; e'])).
(* two ladders over one: 0-10 the ladder x; 11 q, 12 φ : q ≡ r; 13 s, 14 ψ : s ≡ r; 15 s', 16 ψ' : s' ≡ r'; 17 q', 18 G : q' ≡ s'; 19 φ' : q' ≡ r', 20 : φ' ≡ G·ψ'; 21 y 22, 23 y' 24, 25 F : s ≡ q, 26 : F ≡ ψ·φ⁻¹ *)
Definition D3t : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5); eqv (cl 0 1 2 3) (v 5) (v 6)].
Definition tr3 W S a c x y z p q := trans_ n_cell W S a c x y z p q.
Definition Dtb : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 5) (v 4); cl 0 1 2 3; eqv (cl 0 1 2 3) (v 7) (v 4)].
(* s ≡ r ≡ q *)
Definition tb_ W S a c r q ph s ps := under Dtb (cl 0 1 2 3) (v 7) (v 5) [W; S; a; c; r; q; ph; s; ps].
Definition yq q q' w := lde (v 0) (v 1) (v q) (v q') ua_ uc_ w.
Definition eV h := let '(A, a, b) := h in eqv A a b : Ty name.
Definition Dvt : list (Ty name) := firstn 11 Duc ++ [cz 2 3; eqv (cz 2 3) (v 11) (v 4); cz 2 3; eqv (cz 2 3) (v 13) (v 4); cz 5 7; eqv (cz 5 7) (v 15) (v 9); cz 5 7; eqv (cz 5 7) (v 17) (v 15); eqv (cz 5 7) (v 17) (v 9);
  eqv (eqv (cz 5 7) (v 17) (v 9)) (v 19) (tr3 (v 0) (v 1) (v 5) (v 7) (v 17) (v 15) (v 9) (v 18) (v 16)); lty (yq 11 17 (v 0)); eV (Vof xv (yq 11 17 (v 21)) (v 12) (v 19)); lty (yq 13 15 (v 0)); eV (Vof xv (yq 13 15 (v 23)) (v 14) (v 16));
  eqv (cz 2 3) (v 13) (v 11); eqv (eqv (cz 2 3) (v 13) (v 11)) (v 25) (tb_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 11) (v 12) (v 13) (v 14))].
Definition vt0 := Vof (yq 11 17 (v 21)) (yq 13 15 (v 23)) (v 25) (sy2 (v 0) (v 1) (v 5) (v 7) (v 17) (v 15) (v 18)).
Lemma vt_ok : ok_ctx name T (ctx_of Dvt) * ok_tm name T (ctx_of Dvt) (uH Dvt vt0 (Row 0 27)) (tH vt0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* ψ ▹ h and φ ▹ h *)
Definition Dtw := Dtb ++ [star; ob 1 9].
Definition tw0 := let H := mpv 1 9 10 in let k := vaw 0 1 2 3 4 in let q := vaw 0 1 2 3 5 in let s := vaw 0 1 2 3 7 in
  (eqv (arty (wh s H)) (ai (wh s H)) (ai (wh q H)), wv q s (tb_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) H, tb_ (v 0) (v 9) (as_ (wh k H)) (at_ (wh k H)) (ai (wh k H)) (ai (wh q H)) (wv k q (v 6) H) (ai (wh s H)) (wv k s (v 8) H)).
Lemma tw_ok : ok_ctx name T (ctx_of Dtw) * ok_tm name T (ctx_of Dtw) (uH Dtw tw0 (Row 0 11)) (tH tw0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* z ≡ X and κ ≡ X *)
Definition Dzx : list (Ty name) := let C := eqv (cl 0 1 2 3) (v 4) (v 5) in [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; C; C; eqv C (v 7) (v 6); C; eqv C (v 9) (v 6)].
Definition zx0 := (eqv (cl 0 1 2 3) (v 4) (v 5), v 7, v 9).
Lemma zx_ok : ok_ctx name T (ctx_of Dzx) * ok_tm name T (ctx_of Dzx) (uH Dzx zx0 (Row 0 11)) (tH zx0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
