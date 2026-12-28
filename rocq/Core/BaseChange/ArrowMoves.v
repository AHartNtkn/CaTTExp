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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.Agreement Core.BaseChange.ArrowCylinder.
Lemma OM_ok : ok_ctx name T OM. Proof. apply closed_sound. vmc. Qed.
Lemma LamO : ok_tm name T OM Lam (arr (hom (v 5) jP) (v 6) (v 7)). Proof. apply ctm_sound. vmc. Qed.
Lemma LupO : ok_tm name T OM Lup (eqv bal (whisker (v 5) jP (v 6) (v 7) Lam (v 0) (tm jup)) (v 8)). Proof. apply ctm_sound. vmc. Qed.
Lemma LdnO : ok_tm name T OM Ldn (eqv bbe (whisker (v 5) jP (v 6) (v 7) Lam (v 3) (tm jdn)) (v 9)). Proof. apply ctm_sound. vmc. Qed.
(* The arrow into P over AL, its components, and how they agree over S *)
Definition s_4 := let '(a, b, c) := x4 in aF4 a b c.
Lemma s_4ok : ok_sub name T FC (list_sub s_4) BM4.
Proof.
  unfold s_4. pose proof x4_ok as h. destruct x4 as [[a b] c]. destruct h as [[da db] dc]. apply aF4_ok; [refine (ok_eq _ _ _ _ da _)|refine (ok_eq _ _ _ _ db _)|refine (ok_eq _ _ _ _ dc _)]; vmr.
Qed.
Definition ch t := subst_tm (subst_tm (subst_tm (subst_tm t sh4) s42) (list_sub s_4)) (list_sub aAFc).
Definition cht A := subst_ty (subst_ty (subst_ty (subst_ty A sh4) s42) (list_sub s_4)) (list_sub aAFc).
Lemma ch_ok t A : ok_tm name T OM t A -> ok_tm name T AL (ch t) (cht A).
Proof. intros d. exact (Kernel.kernel_subst _ _ _ _ _ _ _ FC_ok aAFc_ok (Kernel.kernel_subst _ _ _ _ _ _ _ BM4_ok s_4ok (Kernel.kernel_subst _ _ _ _ _ _ _ OM2_ok s42_ok (Kernel.kernel_subst _ _ _ _ _ _ _ OM_ok sh4_ok d)))). Qed.
Definition arr_ := ch Lam. Definition arr_u := ch Lup. Definition arr_d := ch Ldn.
Definition AA := aw (v 5) jP (v 6) (v 7).
Definition Aal := aw (v 5) (v 0) au_ bu_ (v 8). Definition Abe := aw (v 5) (v 3) ad_ bd_ (v 9).
Definition AK := lde (v 5) (v 1) (ai (wh Abe di)) (ai (wh Aal dp)) (turn (mce la_)) (turn (mce lb_)) (v 10).
Definition AR l u d := lpath (ltrn (lpo (lce (wh (AA l) jdn) Abe d) di)) [las (AA l) jdn di; liv (AA l) (turn jcl); ltrn (las (AA l) jup dp); lpo (lce (wh (AA l) jup) Aal u) dp].
(* the equation of ladders, at the four substitutions one after the other; what they put in is a variable each time *)
Definition AK' k := lde (v 5) (v 1) (ai (wh Abe di)) (ai (wh Aal dp)) (turn (mce la_)) (turn (mce lb_)) (v k).
Definition Q1 k l u d := lsa (AK' k) (AR l u d). Definition Q2 k l u d := lsb (AK' k) (AR l u d). Definition Q3 k l u d a b := lsw (AK' k) (AR l u d) a b.
Definition moves k s k' := forall l u d a b, subst_ty (Q1 k l u d) s = Q1 k' (subst_tm l s) (subst_tm u s) (subst_tm d s) /\ subst_ty (Q2 k l u d) s = Q2 k' (subst_tm l s) (subst_tm u s) (subst_tm d s) /\
  subst_ty (Q3 k l u d a b) s = Q3 k' (subst_tm l s) (subst_tm u s) (subst_tm d s) (subst_tm a s) (subst_tm b s).
Lemma mv1 : moves 35 sh4 29. Proof. intros l u d a b. repeat split; vmr. Qed.
Lemma mv2 x0 x1 x2 x3 x4 x5 : moves 29 (list_sub (fil2 x0 x1 x2 x3 x4 x5)) 29. Proof. intros l u d a b. repeat split; vmr. Qed.
Lemma mv3 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 a b c : moves 29 (list_sub ((Row 0 16 ++ [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; y0; y1; y2]) ++ [v 28; a; b; c])) 28. Proof. intros l u d a' b'. repeat split; vmr. Qed.
Lemma mv4 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 y6 y7 z0 z1 z2 z3 z4 z5 : moves 28 (list_sub (Row 0 10 ++ [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; y0; y1; y2; y3; y4; y5; y6; y7; v 10; z0; z1; z2; z3; z4; z5])) 10. Proof. intros l u d a b. repeat split; vmr. Qed.
Lemma mv3' : moves 29 (list_sub s_4) 28. Proof. unfold s_4. destruct x4 as [[a b] c]. exact (mv3 _ _ _ _ _ _ _ _ _ _ _ _ _ a b c). Qed.
Lemma mv4' : moves 28 (list_sub aAFc) 10. Proof. exact (mv4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma mv2' : moves 29 s42 29. Proof. exact (mv2 X0 (sub_ xiu (aDA 0)) (sub_ xid (aDA 0)) X1 (sub_ xiu (aDA 1)) (sub_ xid (aDA 1))). Qed.
Section Mv.
Context (S1 S2 S3 S4 : Sub name) (h1 : moves 35 S1 29) (h2 : moves 29 S2 29) (h3 : moves 29 S3 28) (h4 : moves 28 S4 10).
Let c t := subst_tm (subst_tm (subst_tm (subst_tm t S1) S2) S3) S4.
Let ct A := subst_ty (subst_ty (subst_ty (subst_ty A S1) S2) S3) S4.
Lemma mv_ l u d a b : ct (Q1 35 l u d) = Q1 10 (c l) (c u) (c d) /\ ct (Q2 35 l u d) = Q2 10 (c l) (c u) (c d) /\ ct (Q3 35 l u d a b) = Q3 10 (c l) (c u) (c d) (c a) (c b).
Proof.
  unfold ct, c. destruct (h1 l u d a b) as [p1 [p2 p3]]. rewrite p1, p2, p3. clear p1 p2 p3.
  set (l1 := subst_tm l S1). set (u1 := subst_tm u S1). set (d1 := subst_tm d S1). set (a1 := subst_tm a S1). set (b1 := subst_tm b S1). destruct (h2 l1 u1 d1 a1 b1) as [p1 [p2 p3]]. rewrite p1, p2, p3. clear p1 p2 p3.
  set (l2 := subst_tm l1 S2). set (u2 := subst_tm u1 S2). set (d2 := subst_tm d1 S2). set (a2 := subst_tm a1 S2). set (b2 := subst_tm b1 S2). destruct (h3 l2 u2 d2 a2 b2) as [p1 [p2 p3]]. rewrite p1, p2, p3. clear p1 p2 p3.
  apply h4.
Qed.
End Mv.
Lemma mv l u d a b : cht (Q1 35 l u d) = Q1 10 (ch l) (ch u) (ch d) /\ cht (Q2 35 l u d) = Q2 10 (ch l) (ch u) (ch d) /\ cht (Q3 35 l u d a b) = Q3 10 (ch l) (ch u) (ch d) (ch a) (ch b).
Proof. exact (mv_ sh4 s42 (list_sub s_4) (list_sub aAFc) mv1 mv2' mv3' mv4' l u d a b). Qed.
Definition arr_agree : trip := q3t ch omega_.
Theorem arr_ok : ok_tm name T AL arr_ (arr (hom (v 5) jP) (v 6) (v 7)).
Proof. assert (e : cht (arr (hom (v 5) jP) (v 6) (v 7)) = arr (hom (v 5) jP) (v 6) (v 7)) by (lazy; reflexivity). rewrite <- e. exact (ch_ok _ _ LamO). Qed.
Theorem arr_u_ok : ok_tm name T AL arr_u (TLu arr_).
Proof. assert (e : cht (eqv bal (whisker (v 5) jP (v 6) (v 7) Lam (v 0) (tm jup)) (v 8)) = TLu arr_) by reflexivity. rewrite <- e. exact (ch_ok _ _ LupO). Qed.
Theorem arr_d_ok : ok_tm name T AL arr_d (TLd arr_).
Proof. assert (e : cht (eqv bbe (whisker (v 5) jP (v 6) (v 7) Lam (v 3) (tm jdn)) (v 9)) = TLd arr_) by reflexivity. rewrite <- e. exact (ch_ok _ _ LdnO). Qed.
