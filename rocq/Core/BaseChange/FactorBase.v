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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.FactorIntoOk Core.BaseChange.FactorIntoAt Core.BaseChange.LadderSquares Core.BaseChange.BaseTriangle.
(* The factorisation problem in the base change: 0-4 E S p X i, 5 W, 6 7 8 a b c, 9 l1 : a → b, 10 m : a → c, 11 k : b ▹ dn → c ▹ dn, 12 r : m ▹ dn ≡ (l1 ▹ dn)·k; 13-18 l1 ▹ up up to the cells at its ends *)
Definition cbl a b l := let x := cdtl (Ut a b l (v 0) (v 0)) in let y := cdtl (Dt a b l (v 0) (v 0)) in let u := refl_ n_cell (tyU a b) x in let d := refl_ n_cell (tyD a b) y in let k := kt a b l x y u d in [l; x; u; y; d; k; refl_ n_cell (tyK a b x y) k].
Definition whd a b l := whisker (v 5) jP a b l (v 3) (tm jdn).
Definition zsa := eqn (v 5) (v 0) (aup a6) (v 13) (v 14). Definition zsb := eqn (v 5) (v 0) (aup a7) (v 15) (v 16).
Definition ZC0l := firstn 6 ALl ++ [hom (v 5) jP; hom (v 5) jP; hom (v 5) jP; tyH a6 a7; tyH a6 a8; tyD a7 a8; eqv (tyD a6 a8) (whd a6 a8 (v 10)) (mD_ (adn a6) (adn a7) (adn a8) (whd a6 a7 (v 9)) (v 11));
  hom (v 5) (v 0); eq_ty zsa; hom (v 5) (v 0); eq_ty zsb; HE (v 13) (v 15); lty (lde (v 5) (v 0) (nth 1 (cbl a6 a7 (v 9)) (v 0)) (v 17) zsa zsb (v 0))].
Definition bgn l1 l2 m h k d2 d1 b1 be dm := [v 5; jP; v 3; tm jdn; a6; a7; a8; l1; b1; d1; l2; k; d2; m; h; be; dm].
Definition gZ := subst_tm (subst_tm (gof (v 24)) (list_sub (gar ++ [v 17]))) (list_sub (let x := cbl a6 a7 (v 9) in let y := cbl a6 a8 (v 10) in bgn (v 9) (v 0) (v 10) (v 0) (v 11) (v 0) (nth 4 x (v 0)) (nth 3 x (v 0)) (nth 3 y (v 0)) (nth 4 y (v 0)) ++ [v 12])).
Definition sY := Row 0 9 ++ cbl a6 a7 (v 9) ++ cbl a6 a8 (v 10) ++ [v 11; gZ] ++ Row 13 6.
Definition tyY i := subst_ty (nth i YCl star) (list_sub (sY ++ Row 19 4)).
Definition ZCl := ZC0l ++ map tyY [31; 32; 33; 34].
Definition ZC := ctx_of ZCl.
Definition sZ := sY ++ Row 19 4.
Lemma ZC_ok : ok_ctx name T ZC. Proof. apply closed_sound. vmc. Qed.
Lemma sZ_ok : ok_sub name T ZC (list_sub sZ) YC. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition rZ1 l2 := [v 5; jP; v 3; tm jdn; a7; a8; l2].
Definition gfin l2 d2 h n := let x := cbl a6 a7 (v 9) in let y := cbl a6 a8 (v 10) in bgn (v 9) l2 (v 10) h (v 11) d2 (nth 4 x (v 0)) (nth 3 x (v 0)) (nth 3 y (v 0)) (nth 4 y (v 0)) ++ [v 12; n].
Definition RRw w mu ka := RR [v 5; jP; v 3; tm jdn; a6; a7; a8; v 9; w; v 10; mu; v 11; ka].
Definition tMu w := eqv (tyH a6 a8) (comp2 (v 5) jP a6 a7 (v 9) a8 w) (v 10).
Definition tKa w := eqv (tyD a7 a8) (whd a7 a8 w) (v 11).
Definition tRh w mu ka := eqv (eqv (tyD a6 a8) (whd a6 a8 (v 10)) (mD_ (adn a6) (adn a7) (adn a8) (whd a6 a7 (v 9)) (v 11))) (RRw w mu ka) (v 12).
Lemma at_YC : {l2 : Tm name & {u2 : Tm name & {d2 : Tm name & {w2 : Tm name & (ok_tm name T YC l2 (tyH a7 a8) * ok_tm name T YC u2 (lty (Ut a7 a8 l2 al2 (v 0))) * ok_tm name T YC d2 (lty (Dt a7 a8 l2 (v 23) (v 0))) * ok_tm name T YC w2 (eqv (tyK a7 a8 al2 (v 23)) (kt a7 a8 l2 al2 (v 23) u2 d2) ka2))%type}}}}.
Proof.
  destruct exact_arrow as [l [u [d [w0 hx]]]]. pose proof (ArrowControlK.wr_ok _ _ _ _ hx) as h4. destruct hx as [[[h1 h2] h3] _]. set (w := ArrowControlK.wr _ _ _ _) in h4. clearbody w. pose proof qb_ok as o. unfold qb in o. exists (sub_ l qb), (sub_ u qb), (sub_ d qb), (sub_ w qb). unfold qb, sub_.
  pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ AL_ok o h1) as k1. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ AL_ok o h2) as k2. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ AL_ok o h3) as k3. pose proof (Kernel.kernel_subst _ _ _ _ _ _ _ AL_ok o h4) as k4.
  clear - k1 k2 k3 k4. revert k1 k2 k3 k4. generalize al2 ka2. intros x z k1 k2 k3 k4.
  split; [split; [split|]|]; [refine (ok_eq _ _ _ _ k1 _)|refine (ok_eq _ _ _ _ k2 _)|refine (ok_eq _ _ _ _ k3 _)|refine (ok_eq _ _ _ _ k4 _)]; vmr.
Qed.
