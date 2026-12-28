(* An arrow a → b into the base change P from its components α (in E), β (in X) and κ (over S), and its components computed. *)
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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowInto Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.Ladders Core.BaseChange.LadderSteps Core.BaseChange.CylinderLadder.
From CaTTExp Require Import Core.BaseChange.ArrowData.
(* FC over AL: the cylinder on W *)
Definition q3t (f : Tm name -> Tm name) (q : trip) : trip := let '(a, b, c) := q in (f a, f b, f c).
Definition cl1 := q3t (fun t => sub_ t argF1) cyl_ladder. Definition cl2 := q3t (fun t => sub_ t argF2) cyl_ladder.
Definition lyp s i := pf (ly_ ps5 s i).
Definition aAF f1 f2 a1 b1 c1 a2 b2 c2 := Row 0 10 ++ [Cy5; tm (m5 0); tm (m5 1); i5; hEE; hXX; hSS; f1; f2; lyp sgE 0; lyp sgE 1; lcyc ps5 sgE; lyp sgX 0; lyp sgX 1; lcyc ps5 sgX; lyp sgS 0; lyp sgS 1; lcyc ps5 sgS; v 10; a1; b1; c1; a2; b2; c2].
Definition ayA f1 f2 k := typ FC k (aAF f1 f2 vo vo vo vo vo vo).
Definition ayC1 f1 f2 a b := typ FC 31 (aAF f1 f2 a b vo vo vo vo). Definition ayC2 f1 f2 a b := typ FC 34 (aAF f1 f2 vo vo vo a b vo).
Lemma aAF_ok f1 f2 a1 b1 c1 a2 b2 c2 : ok_tm name T AL f1 (eq_ty fF1) -> ok_tm name T AL f2 (eq_ty fF2) -> ok_tm name T AL a1 (ayA f1 f2 29) -> ok_tm name T AL b1 (ayA f1 f2 30) -> ok_tm name T AL c1 (ayC1 f1 f2 a1 b1) ->
  ok_tm name T AL a2 (ayA f1 f2 32) -> ok_tm name T AL b2 (ayA f1 f2 33) -> ok_tm name T AL c2 (ayC2 f1 f2 a2 b2) -> ok_sub name T AL (list_sub (aAF f1 f2 a1 b1 c1 a2 b2 c2)) FC.
Proof.
  intros d1 d2 x1 y1 z1 x2 y2 z2. apply (args_known _ _ [17; 18; 29; 30; 31; 32; 33; 34]); [vmr|].
  refine (ok_eq _ _ _ _ d1 _, (ok_eq _ _ _ _ d2 _, (ok_eq _ _ _ _ x1 _, (ok_eq _ _ _ _ y1 _, (ok_eq _ _ _ _ z1 _, (ok_eq _ _ _ _ x2 _, (ok_eq _ _ _ _ y2 _, (ok_eq _ _ _ _ z2 _, tt)))))))); vmr.
Qed.
Definition gA1 := lsa yf yR4. Definition gB1 := lsb yf yR4.
Definition cla := fst3 cyl_ladder. Definition clb := snd3 cyl_ladder. Definition clc := snd cyl_ladder.
Lemma cl_ok : ok_tm name T MY cla (lsa yf yR4) * ok_tm name T MY clb (lsb yf yR4) * ok_tm name T MY clc (lsw yf yR4 cla clb).
Proof. pose proof cyl_ladder_ok as h. unfold cla, clb, clc, fst3, snd3. destruct cyl_ladder as [[a b] c]. exact h. Qed.
(* for any cells of these types *)
Lemma u1a a : ok_tm name T MY a (lsa yf yR4) -> ok_tm name T AL (sub_ a argF1) (ayA cF1 cF2 29). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MY_ok F1a_ok d eq_refl) _). vmr. Qed.
Lemma u1b a : ok_tm name T MY a (lsb yf yR4) -> ok_tm name T AL (sub_ a argF1) (ayA cF1 cF2 30). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MY_ok F1a_ok d eq_refl) _). vmr. Qed.
Lemma u1c a b c : ok_tm name T MY c (lsw yf yR4 a b) -> ok_tm name T AL (sub_ c argF1) (ayC1 cF1 cF2 (sub_ a argF1) (sub_ b argF1)). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MY_ok F1a_ok d eq_refl) _). vmr. Qed.
Lemma u2a a : ok_tm name T MY a (lsa yf yR4) -> ok_tm name T AL (sub_ a argF2) (ayA cF1 cF2 32). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MY_ok F2a_ok d eq_refl) _). vmr. Qed.
Lemma u2b a : ok_tm name T MY a (lsb yf yR4) -> ok_tm name T AL (sub_ a argF2) (ayA cF1 cF2 33). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MY_ok F2a_ok d eq_refl) _). vmr. Qed.
Lemma u2c a b c : ok_tm name T MY c (lsw yf yR4 a b) -> ok_tm name T AL (sub_ c argF2) (ayC2 cF1 cF2 (sub_ a argF2) (sub_ b argF2)). Proof. intros d. refine (ok_eq _ _ _ _ (puts _ _ _ _ _ _ MY_ok F2a_ok d eq_refl) _). vmr. Qed.
Definition aAFc := aAF cF1 cF2 (sub_ cla argF1) (sub_ clb argF1) (sub_ clc argF1) (sub_ cla argF2) (sub_ clb argF2) (sub_ clc argF2).
Lemma aAFc_ok : ok_sub name T AL (list_sub aAFc) FC.
Proof. destruct cl_ok as [[a b] c]. exact (aAF_ok _ _ _ _ _ _ _ _ cF1_ok cF2_ok (u1a _ a) (u1b _ b) (u1c _ _ _ c) (u2a _ a) (u2b _ b) (u2c _ _ _ c)). Qed.
