(* Uniqueness: two arrows of the base change with the same components are equal (`same_arrows` in SameArrows.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA Core.BaseChange.Cylinder2L.
From CaTTExp Require Import Core.BaseChange.Cylinder2F Core.BaseChange.TwoArrowsB Core.BaseChange.TwoArrowsC Core.BaseChange.PointLadders Core.BaseChange.PointLaddersE Core.BaseChange.TwoArrowsD Core.BaseChange.TwoArrowsE Core.BaseChange.EndsOnly.
From CaTTExp Require Import Core.BaseChange.TwoArrowsF Core.BaseChange.TwoArrowsH Core.BaseChange.LadderEnds0 Core.BaseChange.LadderEnds Core.BaseChange.TwoArrowsG Core.BaseChange.TwoEndsA Core.BaseChange.TwoEndsB Core.BaseChange.TwoEndsD.
From CaTTExp Require Import Core.BaseChange.TwoEndsE.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
Import CaTTExp.Core.BaseChange.TwoArrowsB(zE,zY,zEp,zYi).
Import CaTTExp.Core.BaseChange.TwoArrowsA(zk).
Theorem same_arrows : { t & ok_tm name T U2 t (eqv (arr (hom (v 5) jP) (v 6) (v 7)) (v 11) (v 14)) }.
Proof.
  pose proof (toU2 _ _ C2_ty) as hC. pose proof (sZ_ok 0 ltac:(lia)) as h0. pose proof (sZ_ok 1 ltac:(lia)) as h1. destruct same_ends as [ea eb].
  destruct (sZ 0) as [[x y] z], (sZ 1) as [[x' y'] z']. cbn [fst3 snd3 fst snd] in ea, eb. subst x' y'. destruct h0 as [[a b] c], h1 as [[_ _] c'].
  destruct (agree_ _ _ _ gE_ok gX_ok hC _ _ _ _ a b c c') as [w hw]. destruct (K_is _ _ _ gE_ok gX_ok hC w hw) as [e he].
  refine (conclude_ _ hC e he _). apply s11_AL. exact (tm_scope name T AL _ _ C2_ty).
Qed.
