(* Existence: an arrow of the base change with exactly the given components (`exact_arrow` in ExactArrow.v). *)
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
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE Core.BaseChange.ExactArrowF Core.BaseChange.ExactArrowG Core.BaseChange.ExactArrowH.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Definition frW := v 5. Definition frS := v 1.
Lemma frame_ : ok_tm name T AL (v 5) star * ok_tm name T AL (v 1) star * ok_tm name T AL (lhs (ls AK)) (hom (v 5) (v 1)) * ok_tm name T AL (lhs (lt_ AK)) (hom (v 5) (v 1)) * ok_tm name T AL (lr AK) (arr (hom (v 5) (v 1)) (lhs (ls AK)) (lhs (lt_ AK))) *
  ok_tm name T AL (rhs (ls AK)) (hom (v 5) (v 1)) * ok_tm name T AL (rhs (lt_ AK)) (hom (v 5) (v 1)) * ok_tm name T AL (lr' AK) (arr (hom (v 5) (v 1)) (rhs (ls AK)) (rhs (lt_ AK))).
Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma compose_L R1 R2 a b c a' b' c' : okL R1 -> okL R2 -> R1 = eta R1 -> R2 = eta R2 -> tok AL AK R1 (a, b, c) -> tok AL R1 R2 (a', b', c') -> {x : Tm name & {y : Tm name & {z : Tm name & tok AL AK R2 (x, y, z)}}}.
Proof.
  intros o1 o2 e1 e2 h1 h2. destruct frame_ as [[[[[[[f1 f2] f3] f4] f5] f6] f7] f8]. assert (h1' : tok AL (eta AK) (eta R1) (a, b, c)) by (rewrite <- eta_K, <- e1; exact h1). assert (h2' : tok AL (eta R1) (eta R2) (a', b', c')) by (rewrite <- e1, <- e2; exact h2).
  destruct (tc_ AL (v 5) (v 1) (lhs (ls AK)) (lhs (lt_ AK)) (lr AK) (rhs (ls AK)) (rhs (lt_ AK)) (lr' AK) f1 f2 f3 f4 f5 f6 f7 f8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ okL_K o1 o2 h1' h2') as [x [y [z h]]]. exists x, y, z. change (tok AL (eta AK) (eta R2) (x, y, z)) in h. rewrite <- eta_K, <- e2 in h. exact h.
Qed.
Lemma ends_a l u d A : ok_tm name T AL A (lsa AK (Rga l u d)) -> ok_tm name T AL A (eqt_ (turn (mf (v 6))) (Rf (v 6))). Proof. intros h. refine (ok_eq _ _ _ _ h _). clear. vmr. Qed.
Lemma ends_b l u d A : ok_tm name T AL A (lsb AK (Rga l u d)) -> ok_tm name T AL A (eqt_ (turn (mf (v 7))) (Rf (v 7))). Proof. intros h. refine (ok_eq _ _ _ _ h _). clear. vmr. Qed.
Lemma Zt_ok : ok_tm name T AL (Zt (v 6)) (eqt_ (Rmt (v 6)) (turn (mf (v 6)))) * ok_tm name T AL (Zt (v 7)) (eqt_ (Rmt (v 7)) (turn (mf (v 7)))). Proof. split; apply ctm_sound; vmc. Qed.
Definition endc t A x z := ok_tm name T AL z (eqv (eqt_ (Rmt t) (Rf t)) x (jne (Rmt t) (turn (mf t)) (Rf t) (Zt t) A)).
Definition eEa := eqn (v 5) (v 1) (lhs (ls AK)) (rhs (ls AK)). Definition eEb := eqn (v 5) (v 1) (lhs (lt_ AK)) (rhs (lt_ AK)).
Definition okf := okl AL (v 5) (v 1) (lhs (ls AK)) (lhs (lt_ AK)) (lr AK) (rhs (ls AK)) (rhs (lt_ AK)) (lr' AK).
Lemma asm_ k1 k2 kw p1 p2 pw m1 m2 mw o1 o2 ow a b c z z' x y zx zy cB x0 y0 zx0 zy0 cF a0 b0 : okf k1 k2 kw -> okf p1 p2 pw -> okf m1 m2 mw -> okf o1 o2 ow ->
  tok AL (fL k1 k2 kw) (fL p1 p2 pw) (a, b, c) -> ok_tm name T AL z (eqt_ (eEa m1) (eEa k1)) -> ok_tm name T AL z' (eqt_ (eEb m2) (eEb k2)) ->
  tok AL (fL m1 m2 mw) (fL p1 p2 pw) (x, y, cB) -> ok_tm name T AL zx (eqv (eqt_ (eEa m1) (eEa p1)) x (jne (eEa m1) (eEa k1) (eEa p1) z a)) -> ok_tm name T AL zy (eqv (eqt_ (eEb m2) (eEb p2)) y (jne (eEb m2) (eEb k2) (eEb p2) z' b)) ->
  ok_tm name T AL a0 (eqt_ (eEa k1) (eEa o1)) -> ok_tm name T AL b0 (eqt_ (eEb k2) (eEb o2)) ->
  tok AL (fL m1 m2 mw) (fL o1 o2 ow) (x0, y0, cF) -> ok_tm name T AL zx0 (eqv (eqt_ (eEa m1) (eEa o1)) x0 (jne (eEa m1) (eEa k1) (eEa o1) z a0)) -> ok_tm name T AL zy0 (eqv (eqt_ (eEb m2) (eEb o2)) y0 (jne (eEb m2) (eEb k2) (eEb o2) z' b0)) ->
  {w : Tm name & ok_tm name T AL w (lsw (fL k1 k2 kw) (fL o1 o2 ow) a0 b0)}.
Proof. destruct frame_ as [[[[[[[f1 f2] f3] f4] f5] f6] f7] f8]. exact (asm AL _ _ _ _ _ _ _ _ f1 f2 f3 f4 f5 f6 f7 f8 k1 k2 kw p1 p2 pw m1 m2 mw o1 o2 ow a b c z z' x y zx zy cB x0 y0 zx0 zy0 cF a0 b0). Qed.
