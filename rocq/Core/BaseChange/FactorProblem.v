(* Every factorisation problem over an arrow of the base change, whose image in E is a cocartesian arrow after a map T → T₀, has a solution (`factorisation`). *)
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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.FactorIntoOk Core.BaseChange.FactorIntoAt Core.BaseChange.LadderSquares Core.BaseChange.BaseTriangle Core.BaseChange.FactorBase.
From CaTTExp Require Import Core.BaseChange.FactorBaseAt Core.BaseChange.FactorBaseTypes Core.BaseChange.FactorBaseAll.
From CaTTExp Require Core.BaseChange.CocartSolve Core.BaseChange.CocartRho0 Core.BaseChange.CocartRho.
Module CS := CaTTExp.Core.BaseChange.CocartSolve.
Module CR := CaTTExp.Core.BaseChange.CocartRho.
(* 0-4 E S p X i; 5 T, 6 7 x y : T → P, 8 λ : x → y; 9 T₀, 10 11 u₀ v₀ : T₀ → E, 12 a₀ : u₀ → v₀, 13 14 the inverse of χ(a₀); 15 μ : T → T₀, 16 17 x ▹ up ≡ μ ; u₀ and y ▹ up ≡ μ ; v₀, 18 λ ▹ up ≡ μ ◃ a₀ along them;
   19 W, 20 t : W → T, 21 e : W → P, 22 m : t ; x → e, 23 k : t ; y ; dn → e ; dn, 24 r *)
Definition Tup i := comp (v 5) jP (v i) (v 0) (tm jup). Definition lup_ := whisker (v 5) jP (v 6) (v 7) (v 8) (v 0) (tm jup).
Definition mu0 i := comp (v 5) (v 9) (v 15) (v 0) (v i). Definition ma0 := lwhisker (v 5) (v 9) (v 15) (v 0) (v 10) (v 11) (v 12).
Definition e18 := lde (v 5) (v 0) lup_ ma0 (eqn (v 5) (v 0) (Tup 6) (mu0 10) (v 16)) (eqn (v 5) (v 0) (Tup 7) (mu0 11) (v 17)) (v 18).
Definition pP := [jP; v 3; tm jdn; v 5; v 6; v 7; v 8; v 0; v 0; v 19; v 20; v 21; v 22; v 23; v 24].
Definition EXl : list (Ty name) := firstn 5 ALl ++ [star; hom (v 5) jP; hom (v 5) jP; tyH (v 6) (v 7); star; ob 9 0; ob 9 0; cl 9 0 10 11; cocart1 n_st (v 0) (v 1) (v 2) (v 9) (v 10) (v 11) (v 12); cocart2 n_st n_cell (v 0) (v 1) (v 2) (v 9) (v 10) (v 11) (v 12) (v 13);
  ob 5 9; eq_ty (ls e18); eq_ty (lt_ e18); lty e18] ++ map (fun i => subst_ty (nth i CS.PQl star) (list_sub pP)) (seq 9 6).
Definition EX := ctx_of EXl.
Definition tx i := comp (v 19) (v 5) (v 20) jP (v i). Definition l1t := lwhisker (v 19) (v 5) (v 20) jP (v 6) (v 7) (v 8).
Definition tmu := cmp (mp (v 19) (v 5) (v 20)) (mp (v 5) (v 9) (v 15)).
Definition uEt i := tm (cmp tmu (mp (v 9) (v 0) (v i))). Definition lEt := lwhisker (v 19) (v 9) (tm tmu) (v 0) (v 10) (v 11) (v 12).
(* (t ◃ λ) ▹ up to t ◃ (λ ▹ up) *)
Definition Dat : list (Ty name) := [star; star; ob 0 1; star; ob 1 3; ob 1 3; cl 1 3 4 5; star; ob 3 7].
Definition at0 := let t := mpv 0 1 2 in let a := mpv 1 3 4 in let b := mpv 1 3 5 in let h := mpv 3 7 8 in let l := lwhisker (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) in
  let A := aw (v 0) (v 3) (tm (cmp t a)) (tm (cmp t b)) l in let r := cdt (v 0) (v 7) (ai (wh A h)) (turn (grf (cmp (a_s A) h))) (turn (grf (cmp (a_t A) h))) in let w := lwhisker (v 0) (v 1) (v 2) (v 7) (tm (cmp a h)) (tm (cmp b h)) (whisker (v 1) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) in
  let x := lde (v 0) (v 7) r w (assoc t a h) (assoc t b h) (v 0) in (lty x, cdt (v 0) (v 7) r (assoc t a h) (assoc t b h), w, r).
Definition L1 := match at0 with (eqv A _ _, a, b, r) => let t := mp (v 19) (v 5) (v 20) in lde (v 19) (v 0) (subst_tm r (list_sub [v 19; v 5; v 20; jP; v 6; v 7; v 8; v 0; tm jup])) (subst_tm b (list_sub [v 19; v 5; v 20; jP; v 6; v 7; v 8; v 0; tm jup]))
   (assoc t (mp (v 5) jP (v 6)) jup) (assoc t (mp (v 5) jP (v 7)) jup) (under Dat A a b [v 19; v 5; v 20; jP; v 6; v 7; v 8; v 0; tm jup]) | _ => dl0 end.
(* t ◃ a square *)
Definition Dpr : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7); cl 0 1 5 7] ++ [lty (vl 0 1 6 8 10); star; ob 11 0].
Definition lpr0 (t : map_ (K := name)) (x : led) w := let i := fr x in let j := to_ x in lde (dom t) (lS x) (lwhisker (dom t) (lW x) (tm t) (lS x) (as_ i) (at_ i) (ai i)) (lwhisker (dom t) (lW x) (tm t) (lS x) (as_ j) (at_ j) (ai j)) (pre_ t (ls x)) (pre_ t (lt_ x)) w.
Definition lpr t x := let y := lpr0 (mpv 11 0 12) (vl 0 1 6 8 10) (v 0) in lpr0 t x (under Dpr (lsph (v 11) (v 1) (ls y) (lt_ y)) (cdt (v 11) (v 1) (lr y) (ls y) (lt_ y)) (lr' y) (st x ++ [rhs (ls x); pf (ls x); rhs (lt_ x); pf (lt_ x); lr' x; lw x; dom t; tm t])).
(* t ◃ (m ◃ a) to (t ; m) ◃ a *)
Definition Dlm : list (Ty name) := [star; star; ob 0 1; star; ob 1 3; star; ob 3 5; ob 3 5; cl 3 5 6 7].
Definition llm0 (t m : map_ (K := name)) (a : arw) w := let c i := mp (dom m) (aV a) (tm (cmp m i)) in let l := lwhisker (dom m) (cod_ m) (tm m) (aV a) (as_ a) (at_ a) (ai a) in
  lde (dom t) (aV a) (lwhisker (dom t) (dom m) (tm t) (aV a) (tm (c (a_s a))) (tm (c (a_t a))) l) (lwhisker (dom t) (cod_ m) (tm (cmp t m)) (aV a) (as_ a) (at_ a) (ai a)) (turn (assoc t m (a_s a))) (turn (assoc t m (a_t a))) w.
Definition llm t m a := let y := llm0 (mpv 0 1 2) (mpv 1 3 4) (vaw 3 5 6 7 8) (v 0) in llm0 t m a (under Dlm (lsph (v 0) (v 5) (ls y) (lt_ y)) (cdt (v 0) (v 5) (lr y) (ls y) (lt_ y)) (lr' y) [dom t; cod_ t; tm t; cod_ m; tm m; aV a; as_ a; at_ a; ai a]).
Definition tot := lpath L1 [lpr (mp (v 19) (v 5) (v 20)) e18; llm (mp (v 19) (v 5) (v 20)) (mp (v 5) (v 9) (v 15)) (vaw 9 0 10 11 12)].
Definition sW1 := [v 0; v 1; v 2; v 3; v 4; v 19; tx 6; tx 7; v 21; l1t; v 22; v 23; v 24; uEt 10; pf (ls tot); uEt 11; pf (lt_ tot); lEt; lw tot].
Lemma EX_ok : ok_ctx name T EX. Proof. apply closed_sound. vmc. Qed.
Lemma lpr_ok : ok_tm name T (ctx_of Dpr) (lw (lpr (mpv 11 0 12) (vl 0 1 6 8 10))) (lty (lpr (mpv 11 0 12) (vl 0 1 6 8 10))). Proof. apply ctm_sound. vmc. Qed.
Lemma llm_ok : ok_tm name T (ctx_of Dlm) (lw (llm (mpv 0 1 2) (mpv 1 3 4) (vaw 3 5 6 7 8))) (lty (llm (mpv 0 1 2) (mpv 1 3 4) (vaw 3 5 6 7 8))). Proof. apply ctm_sound. vmc. Qed.
Lemma sW1_ok : ok_sub name T EX (list_sub sW1) (ctx_of ZC0l). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* the problem in E *)
Definition atW t := subst_tm (subst_tm t (list_sub sY)) (list_sub sW1).
Definition pE := [v 0; v 1; v 2; v 9; v 10; v 11; v 12; v 13; v 14; v 19; tm tmu; atW cE; atW mE; atW kS; atW rE].
Lemma pE_ok : ok_sub name T EX (list_sub pE) CS.PQ. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
