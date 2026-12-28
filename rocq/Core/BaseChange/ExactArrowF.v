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
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
(* The two uses of QX over AL, for any arrow with its components and any points at the ends *)
Section Use.
Context (Mk1 w61 w71 Mk2 w62 w72 : Tm name).
Definition ptM t M w6 w7 := (ok_tm name T AL M (eqv (hom (v 5) jP) (m_t t) t) * ok_tm name T AL w6 (eqt_ (post_ (mM t M) jup) (path (turn (m6 t)) [rup (lf t)])) * ok_tm name T AL w7 (eqt_ (post_ (mM t M) jdn) (path (turn (m7 t)) [rdn (lf t)])))%type.
Context (hE1 : ptM (v 6) Mk1 w61 w71) (hE2 : ptM (v 7) Mk2 w62 w72).
Section B.
Context (l u d : Tm name) (hl : ok_tm name T AL l (arr (hom (v 5) jP) (v 6) (v 7))) (hu : ok_tm name T AL u (lty (Uof l u))) (hd : ok_tm name T AL d (lty (Dof l d))).
Definition aB := two_ends Mk1 w61 w71 Mk2 w62 w72 ++ [l; v 8; v 9; u; d].
Lemma aB_ok : ok_sub name T AL (list_sub aB) (ctx_of QBl).
Proof.
  destruct hE1 as [[a1 a2] a3], hE2 as [[b1 b2] b3]. apply (args_known _ _ [10; 15; 16; 21; 26; 27; 28; 31; 32]); [clear; vmc|].
  refine (ok_eq _ _ _ _ a1 _, (ok_eq _ _ _ _ a2 _, (ok_eq _ _ _ _ a3 _, (ok_eq _ _ _ _ b1 _, (ok_eq _ _ _ _ b2 _, (ok_eq _ _ _ _ b3 _, (ok_eq _ _ _ _ hl _, (ok_eq _ _ _ _ hu _, (ok_eq _ _ _ _ hd _, tt))))))))); clear; vmr.
Qed.
Lemma sub_comp D D' s l0 : ok_ctx name T D -> ok_ctx name T D' -> ok_sub name T D (list_sub l0) D' -> ok_sub name T AL (list_sub s) D -> ok_sub name T AL (list_sub (map (fun x => subst_tm x (list_sub s)) l0)) D'.
Proof. intros w w' h k. rewrite <- compose_list. exact (CaTTExp.Core.BaseChange.ArrowData.comp_ok _ _ _ _ _ w w' k h). Qed.
Definition lB x := subst_tm x (list_sub aB).
Definition tB := two_ends Mk1 w61 w71 Mk2 w62 w72 ++ [lB lm; l; lB (lw Lb); v 8; v 9; lB (lw bU); lB (lw bD); u; d; lB (rf_ bU); lB (rf_ bD)].
Lemma tB_ok : ok_sub name T AL (list_sub tB) QX.
Proof. pose proof (sub_comp _ _ _ _ QB_ok QX_ok sB_ok aB_ok) as h. assert (e : map (fun x => subst_tm x (list_sub aB)) sB = tB) by (clear; unfold sB, tB; rewrite map_app; cbn [map]; refine (f_equal2 (@app _) _ _); [reflexivity|unfold lB; repeat (refine (f_equal2 cons _ _); [reflexivity|]); reflexivity]). rewrite e in h. exact h. Qed.
End B.
Section F.
Context (l u d : Tm name) (hl : ok_tm name T AL l (arr (hom (v 5) jP) (m_t (v 6)) (m_t (v 7))))
 (hu : ok_tm name T AL u (let i := aw (v 5) jP (m_t (v 6)) (m_t (v 7)) l in lty (lde (v 5) (v 0) (ai (wh i jup)) (v 8) (turn (m6 (v 6))) (turn (m6 (v 7))) u)))
 (hd : ok_tm name T AL d (let i := aw (v 5) jP (m_t (v 6)) (m_t (v 7)) l in lty (lde (v 5) (v 3) (ai (wh i jdn)) (v 9) (turn (m7 (v 6))) (turn (m7 (v 7))) d))).
Lemma aF_ok : ok_sub name T AL (list_sub (aB l u d)) (ctx_of QFl).
Proof.
  destruct hE1 as [[a1 a2] a3], hE2 as [[b1 b2] b3]. apply (args_known _ _ [10; 15; 16; 21; 26; 27; 28; 31; 32]); [clear; vmc|].
  refine (ok_eq _ _ _ _ a1 _, (ok_eq _ _ _ _ a2 _, (ok_eq _ _ _ _ a3 _, (ok_eq _ _ _ _ b1 _, (ok_eq _ _ _ _ b2 _, (ok_eq _ _ _ _ b3 _, (ok_eq _ _ _ _ hl _, (ok_eq _ _ _ _ hu _, (ok_eq _ _ _ _ hd _, tt))))))))); clear; vmr.
Qed.
Definition lF x := subst_tm x (list_sub (aB l u d)).
Definition tF := two_ends Mk1 w61 w71 Mk2 w62 w72 ++ [l; lF l0; lF (lw Lf); v 8; v 9; u; d; lF (sub_ ivw vU); lF (sub_ ivw vD); lF (sub_ ivc vU); lF (sub_ ivc vD)].
Lemma tF_ok : ok_sub name T AL (list_sub tF) QX.
Proof. pose proof (sub_comp _ _ _ _ QF_ok QX_ok sF_ok aF_ok) as h. assert (e : map (fun x => subst_tm x (list_sub (aB l u d))) sF = tF) by (clear; unfold sF, tF; rewrite map_app; cbn [map]; refine (f_equal2 (@app _) _ _); [reflexivity|unfold lF; repeat (refine (f_equal2 cons _ _); [reflexivity|]); reflexivity]). rewrite e in h. exact h. Qed.
End F.
End Use.
