(* The lift of the universal cell of the comma of the base change: the object, the arrow, that it lies over the cell, and that it is cocartesian. *)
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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.FactorBaseAt Core.BaseChange.FactorBaseTypes Core.BaseChange.FactorBaseAll Core.BaseChange.BaseFactorisation Core.BaseChange.EqualLadders.
From CaTTExp Require Import Core.BaseChange.ImageKappa Core.BaseChange.SwapLadder Core.BaseChange.ImageFactor Core.BaseChange.LaddersOver Core.BaseChange.FactorIntoOk Core.BaseChange.FactorIntoAt Core.BaseChange.LadderSquares Core.BaseChange.BaseTriangle.
From CaTTExp Require Import Core.BaseChange.FactorBase Core.BaseChange.SameFactor Core.BaseChange.BaseFactors Core.BaseChange.FactorProblem Core.BaseChange.SameFactorBase.
From CaTTExp Require Core.BaseChange.CocartFactorisations Core.BaseChange.CocartControlA.
Module CF := CaTTExp.Core.BaseChange.CocartFactorisations.
Module CA_ := CaTTExp.Core.BaseChange.CocartControlA.
Module CU := CaTTExp.Core.BaseChange.CocartUnique.
From CaTTExp Require Import Core.BaseChange.TwoFactors Core.BaseChange.ImageFactorOk Core.BaseChange.BaseFactorisation Core.BaseChange.TwoImages Core.BaseChange.TwoImagesA Core.BaseChange.TwoImagesB Core.PointIsLift Core.PointMorphisms.
(* The lift of a base change. 0-4 E S p X i; the fibration p: 5 α : T_E → E, 6 o : α ; p ≡ cod, 7 ℓ : pr → α, 8 c, 9 10 the inverse of χ(ℓ). *)
Definition cps := [v 0; v 1; v 2]. Definition cpP := [jP; v 3; tm jdn].
Definition TE := comma n_st (v 0) (v 1) (v 2). Definition prE := pr n_st (v 0) (v 1) (v 2). Definition cdE := cod n_st (v 0) (v 1) (v 2). Definition unE := uni n_st (v 0) (v 1) (v 2).
Definition FXl : list (Ty name) := firstn 5 ALl ++ [hom TE (v 0); eqv (hom TE (v 1)) (comp TE (v 0) (v 5) (v 1) (v 2)) cdE; arr (hom TE (v 0)) prE (v 5); lift_over n_cell (v 0) (v 1) (v 2) TE prE cdE unE (v 5) (v 6) (v 7);
  cocart1 n_st (v 0) (v 1) (v 2) TE prE (v 5) (v 7); cocart2 n_st n_cell (v 0) (v 1) (v 2) TE prE (v 5) (v 7) (v 9)].
Definition FX := ctx_of FXl.
Lemma FX_ok : ok_ctx name T FX. Proof. apply closed_sound. vmc. Qed.
Definition WP := comma n_st jP (v 3) (tm jdn).
Definition qq := mp WP jP (pr n_st jP (v 3) (tm jdn)). Definition dd := mp WP (v 3) (cod n_st jP (v 3) (tm jdn)). Definition uu_ := uni n_st jP (v 3) (tm jdn).
Definition Ep := mpv 0 1 2. Definition Ei := mpv 3 1 4.
Definition auu := aw WP (v 3) (tm (cmp qq jdn)) (tm dd) uu_.
Definition e2_ := let r := ai (wh auu Ei) in let a := turn (mce qq) in let b := grf (cmp dd Ei) in let x := cdt WP (v 1) r a b in lde WP (v 1) r x a b (refl_ n_cell (lsph WP (v 1) a b) x).
Definition cellm := lr' e2_.
Definition sgm := [WP; tm (cmp qq jup); tm (cmp dd Ei); cellm].
Definition mm := mp WP TE (last_lift n_st 3 (comma_sig (K := name)) cps sgm).
Definition cen i := endn 3 comma_sig 1 0 i sgm (last_all n_st 3 comma_sig cps) (last_lifts n_st 3 comma_sig cps sgm) cps.
Definition eq4 := eqn WP (v 0) (tm (cmp qq jup)) (tm (cmp mm (mp TE (v 0) prE))) (cen 1).
Definition eq5 := eqn WP (v 1) (tm (cmp dd Ei)) (tm (cmp mm (mp TE (v 1) cdE))) (cen 2).
Definition cvl := cell_n 3 comma_sig 1 0 2 sgm (last_all n_st 3 comma_sig cps) (last_lifts n_st 3 comma_sig cps sgm) cps.
Definition Aa := eqn WP (v 1) (tm (cmp (cmp qq jup) Ep)) (tm (cmp mm (cmp (mp TE (v 0) prE) Ep))) (after_c WP (v 0) (tm (cmp qq jup)) TE (tm mm) prE (v 1) (v 2) (pf eq4)).
Definition mAl := mp TE (v 0) (v 5). Definition eo := eqn TE (v 1) (tm (cmp mAl Ep)) cdE (v 6).
Definition zP := path (assoc mm mAl Ep) [pre_ mm eo; turn eq5].
Definition sgP := [WP; tm (cmp mm mAl); tm dd; pf zP].
Definition alP := mp WP jP (lft 5 PS (Row 0 5) sgP).
Definition eU : eq_ (K := name) := lk 5 PS (Row 0 5) sgP 6 (v 0). Definition eD : eq_ (K := name) := lk 5 PS (Row 0 5) sgP 7 (v 3).
Definition zv := ls_ (Row 0 5) sgP.
Definition okq (e : eq_ (K := name)) := ctm FX (pf e) (eq_ty e).
