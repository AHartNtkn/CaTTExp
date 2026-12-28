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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.ConstantTargets Core.CircleExamples Core.PushMaps Core.PullLifts Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues.
From CaTTExp Require Import Core.CoverPoints Core.PullUnit Core.PointIsLift.
Local Notation pstT := PullUnit.pstT.
Local Notation postN := PointValues.postN.
Local Notation preN := PointValues.preN.
Local Notation preT := PointValues.preT.
Local Notation prepo := PointValues.prepo.
Local Notation pr2 := PointValues.pr2.
Local Notation po2 := PointValues.po2.
Local Notation prpr := PointValues.prpr.
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB.
(* The arrow over AL, from the lift of P on the cylinder *)
Definition Cy5 := cyl_ ps5. Definition m5 i := lgy ps5 i. Definition i5 := nt (upy ps5) 3.
Definition hEE := recy ps5 sgE. Definition hXX := recy ps5 sgX. Definition hSS := recy ps5 sgS.
Definition cF1 := sub_ (pf YF) argF1. Definition cF2 := sub_ (pf YF) argF2.
Definition fF1 : eq_ (K := name) := eqn Cy5 (v 1) (comp Cy5 (v 0) hEE (v 1) (v 2)) hSS cF1. Definition fF2 : eq_ (K := name) := eqn Cy5 (v 1) (comp Cy5 (v 3) hXX (v 1) (v 4)) hSS cF2.
Lemma cF1_ok : ok_tm name T AL cF1 (eq_ty fF1). Proof. refine (put _ _ _ _ _ _ MY_ok F1a_ok cyl_fuse _). vmc. Qed.
Lemma cF2_ok : ok_tm name T AL cF2 (eq_ty fF2). Proof. refine (put _ _ _ _ _ _ MY_ok F2a_ok cyl_fuse _). vmc. Qed.
(* the pieces of GC at j = 0, 1 *)
Definition tyw i a b := typ GC i (a ++ b).
Definition aGC F1 F2 w1 w2 j := let e := if Nat.eqb j 0 then au_ else bu_ in let y := if Nat.eqb j 0 then ad_ else bd_ in
  [v 5; Cy5; v 0; v 1; v 3; tm (m5 j); hEE; v 2; hXX; v 4; hSS; F1; F2; e; pf (ly_ ps5 sgE j); y; pf (ly_ ps5 sgX j); pf (mce (if Nat.eqb j 0 then la_ else lb_)); pf (ly_ ps5 sgS j); w1; w2].
Lemma aGC_ok F1 F2 w1 w2 j : j < 2 -> ok_tm name T AL F1 (eq_ty fF1) -> ok_tm name T AL F2 (eq_ty fF2) -> ok_tm name T AL w1 (typ GC 19 (aGC F1 F2 vo vo j)) -> ok_tm name T AL w2 (typ GC 20 (aGC F1 F2 vo vo j)) ->
  ok_sub name T AL (list_sub (aGC F1 F2 w1 w2 j)) GC.
Proof.
  intros h a b c d. destruct j as [|[|j]]; [| |lia].
  - assert (e1 : typ GC 11 (aGC F1 F2 w1 w2 0) = eq_ty fF1) by (vm_compute; reflexivity). assert (e2 : typ GC 12 (aGC F1 F2 w1 w2 0) = eq_ty fF2) by (vm_compute; reflexivity).
    apply (args_known _ _ [11; 12; 19; 20]); [vmc|]. split; [rewrite e1; exact a|split; [rewrite e2; exact b|split; [exact c|split; [exact d|exact tt]]]].
  - assert (e1 : typ GC 11 (aGC F1 F2 w1 w2 1) = eq_ty fF1) by (vm_compute; reflexivity). assert (e2 : typ GC 12 (aGC F1 F2 w1 w2 1) = eq_ty fF2) by (vm_compute; reflexivity).
    apply (args_known _ _ [11; 12; 19; 20]); [vmc|]. split; [rewrite e1; exact a|split; [rewrite e2; exact b|split; [exact c|split; [exact d|exact tt]]]].
Qed.
Definition ww1 j := sub_ (aFt j) argF1. Definition ww2 j := sub_ (aFt j) argF2.
Lemma ww10 : ok_tm name T AL (ww1 0) (typ GC 19 (aGC cF1 cF2 vo vo 0)). Proof. refine (put _ _ _ _ _ _ MY_ok F1a_ok (fst cyl_fuse_at) _). vmc. Qed.
Lemma ww11 : ok_tm name T AL (ww1 1) (typ GC 19 (aGC cF1 cF2 vo vo 1)). Proof. refine (put _ _ _ _ _ _ MY_ok F1a_ok (snd cyl_fuse_at) _). vmc. Qed.
Lemma ww20 : ok_tm name T AL (ww2 0) (typ GC 20 (aGC cF1 cF2 vo vo 0)). Proof. refine (put _ _ _ _ _ _ MY_ok F2a_ok (fst cyl_fuse_at) _). vmc. Qed.
Lemma ww21 : ok_tm name T AL (ww2 1) (typ GC 20 (aGC cF1 cF2 vo vo 1)). Proof. refine (put _ _ _ _ _ _ MY_ok F2a_ok (snd cyl_fuse_at) _). vmc. Qed.
(* generic part: F1, F2 and what they are along the ends give C and what it is along them *)
Definition cC := pf (path fF1 [turn fF2]). Definition fC : eq_ (K := name) := eqn Cy5 (v 1) (lhs fF1) (lhs fF2) cC.
Definition wv j := aGC cF1 cF2 (ww1 j) (ww2 j) j.
Lemma wv0_ok : ok_sub name T AL (list_sub (wv 0)) GC. Proof. exact (aGC_ok _ _ _ _ 0 ltac:(lia) cF1_ok cF2_ok ww10 ww20). Qed.
Lemma wv1_ok : ok_sub name T AL (list_sub (wv 1)) GC. Proof. exact (aGC_ok _ _ _ _ 1 ltac:(lia) cF1_ok cF2_ok ww11 ww21). Qed.
Lemma gC_ok : ok_tm name T GC (pf gC) (eq_ty gC). Proof. apply ctm_sound. vmc. Qed.
Lemma cC_sub j : j < 2 -> sub_ (pf gC) (wv j) = cC. Proof. intros h. destruct j as [|[|j]]; [| |lia]; vm_compute; reflexivity. Qed.
Lemma cC_ok : ok_tm name T AL cC (eq_ty fC). Proof. rewrite <- (cC_sub 0 ltac:(lia)). refine (put _ _ _ _ _ _ GC_ok wv0_ok gC_ok _). vmc. Qed.
Definition cg_ j := sub_ along_ (wv j).
Definition sgL c := [Cy5; hEE; hXX; c].
Definition aBM c w0 w1 := Row 0 10 ++ [Cy5; tm (m5 0); tm (m5 1); i5; hEE; hXX; c; lft 5 PS (Row 0 5) (sgL c); pf (lk 5 PS (Row 0 5) (sgL c) 6 (v 0)); pf (lk 5 PS (Row 0 5) (sgL c) 7 (v 3)); ls_ (Row 0 5) (sgL c);
  pf (ly_ ps5 sgE 0); pf (ly_ ps5 sgE 1); lcyc ps5 sgE; pf (ly_ ps5 sgX 0); pf (ly_ ps5 sgX 1); lcyc ps5 sgX; w0; w1].
(* over a variable cell c *)
Definition ALc := extend AL (eq_ty fC).
Lemma ALc_ok : ok_ctx name T ALc. Proof. apply closed_sound. vmc. Qed.
Definition cg_ty c j := typ BM (27 + j) (aBM c vo vo).
Definition ALd := extend (extend ALc (cg_ty (v 11) 0)) (cg_ty (v 11) 1).
Lemma ALd_ok : ok_ctx name T ALd. Proof. apply closed_sound. vmc. Qed.
Lemma aBMv_ok : ok_sub name T ALd (list_sub (aBM (v 11) (v 12) (v 13))) BM. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.

Definition cgt c j := cg_ty c j.
Lemma cg0_ok : ok_tm name T AL (cg_ 0) (cg_ty cC 0). Proof. refine (put _ _ _ _ _ _ GC_ok wv0_ok along_ok _). vmc. Qed.
Lemma cg1_ok : ok_tm name T AL (cg_ 1) (cg_ty cC 1). Proof. refine (put _ _ _ _ _ _ GC_ok wv1_ok along_ok _). vmc. Qed.
Definition row11 := Row 0 11.
Lemma sALd_ok c w0 w1 : ok_tm name T AL c (eq_ty fC) -> ok_tm name T AL w0 (cg_ty c 0) -> ok_tm name T AL w1 (cg_ty c 1) -> ok_sub name T AL (list_sub (row11 ++ [c; w0; w1])) ALd.
Proof.
  intros a b d. apply (args_known _ _ [11; 12; 13]); [vmc|].
  assert (e0 : typ ALd 11 (row11 ++ [c; w0; w1]) = eq_ty fC) by (vm_compute; reflexivity).
  assert (e1 : typ ALd 12 (row11 ++ [c; w0; w1]) = cg_ty c 0) by (vm_compute; reflexivity).
  assert (e2 : typ ALd 13 (row11 ++ [c; w0; w1]) = cg_ty c 1) by (vm_compute; reflexivity).
  rewrite <- e0 in a. rewrite <- e1 in b. rewrite <- e2 in d. exact (a, (b, (d, tt))).
Qed.
Definition sAL := row11 ++ [cC; cg_ 0; cg_ 1].
Lemma sAL_ok : ok_sub name T AL (list_sub sAL) ALd. Proof. exact (sALd_ok _ _ _ cC_ok cg0_ok cg1_ok). Qed.
(* the arrow and its values: over BM, over ALd, over AL *)
Definition aBMv := aBM (v 11) (v 12) (v 13).
Definition gLa t := sub_ (sub_ (sub_ t aBX) aBMv) sAL.
Definition arrow_into := gLa Lam. Definition arrow_up := gLa Lup. Definition arrow_down := gLa Ldn.
Definition gA A := subst_ty (subst_ty (subst_ty A (list_sub aBX)) (list_sub aBMv)) (list_sub sAL).
Lemma gLa_ok t A : ok_tm name T BX t A -> ok_tm name T AL (gLa t) (gA A).
Proof. intros d. refine (puts _ _ _ _ _ _ ALd_ok sAL_ok (puts _ _ _ _ _ _ BM_ok aBMv_ok (puts _ _ _ _ _ _ BX_ok aBX_ok d eq_refl) eq_refl) eq_refl). Qed.
Definition TLu l := eqv (arr (hom (v 5) (v 0)) au_ bu_) (whisker (v 5) jP (v 6) (v 7) l (v 0) (tm jup)) (v 8).
Definition TLd l := eqv (arr (hom (v 5) (v 3)) ad_ bd_) (whisker (v 5) jP (v 6) (v 7) l (v 3) (tm jdn)) (v 9).
Theorem arrow_into_ok : ok_tm name T AL arrow_into (arr (hom (v 5) jP) (v 6) (v 7)).
Proof. assert (e : gA (arr (hom (v 5) jP) (v 6) (v 7)) = arr (hom (v 5) jP) (v 6) (v 7)) by (lazy; reflexivity). rewrite <- e. exact (gLa_ok _ _ Lam_ok). Qed.
Theorem arrow_up_ok : ok_tm name T AL arrow_up (TLu arrow_into).
Proof. assert (e : gA (eqv bal (whisker (v 5) jP (v 6) (v 7) Lam (v 0) (tm jup)) (v 8)) = TLu arrow_into) by reflexivity. rewrite <- e. exact (gLa_ok _ _ Lup_ok). Qed.
Theorem arrow_down_ok : ok_tm name T AL arrow_down (TLd arrow_into).
Proof. assert (e : gA (eqv bbe (whisker (v 5) jP (v 6) (v 7) Lam (v 3) (tm jdn)) (v 9)) = TLd arrow_into) by reflexivity. rewrite <- e. exact (gLa_ok _ _ Ldn_ok). Qed.
