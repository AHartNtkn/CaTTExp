(* Two maps V → P compared over S, along an arrow of V. *)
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
From CaTTExp Require Import Core.BaseChange.Cylinder Core.BaseChange.AgreeAlong Core.BaseChange.ArrowIntoA Core.BaseChange.ArrowIntoB Core.BaseChange.ArrowInto Core.BaseChange.CylinderUnique Core.BaseChange.CylinderLadder Core.BaseChange.Ladders.
From CaTTExp Require Import Core.BaseChange.LadderSteps.
(* Two maps V → P compared over S. 0-4 E S p X i; 5 W, 6 a, 7 b : W → P, 8 λ : a → b; 9 V, 10 s, 11 t : W → V, 12 ι : s → t; 13 H : V → P, 14 hE, 15 hY; 16 H ; up ≡ hE, 17 H ; down ≡ hY,
   18 C : hE ; p ≡ hY ; i; 19 20 s ; H ≡ a, t ; H ≡ b, 21 ι ▹ H is λ; 22-24 ι ▹ hE is λ ▹ up; 25-27 ι ▹ hY is λ ▹ down; 28-30, 31-33 what 16 and 17 are along ι;
   34 κ : the ladder of λ ; the square of P, 35-37 its value; 38-40 what C is along ι *)
Definition zo := aw (v 5) (v 9) (v 10) (v 11) (v 12). Definition zl := aw (v 5) jP (v 6) (v 7) (v 8). Definition zH := mp (v 9) jP (v 13). Definition zE := mpv 9 0 14. Definition zY := mpv 9 3 15.
Definition zi j := mpv 5 9 (10 + j). Definition zz j := mp (v 5) jP (v (6 + j)).
Definition zfE : eq_ (K := name) := eqn (v 9) (v 0) (tm (cmp zH jup)) (v 14) (v 16). Definition zfY : eq_ (K := name) := eqn (v 9) (v 3) (tm (cmp zH jdn)) (v 15) (v 17).
Definition zC : eq_ (K := name) := eqn (v 9) (v 1) (tm (cmp zE dp)) (tm (cmp zY di)) (v 18).
Definition zlu := wh zl jup. Definition zld := wh zl jdn. Definition zmu := wh zo zH.
Definition zw := lde (v 5) jP (ai zmu) (v 8) (eqn (v 5) jP (tm (cmp (zi 0) zH)) (v 6) (v 19)) (eqn (v 5) jP (tm (cmp (zi 1) zH)) (v 7) (v 20)) (v 21).
Definition zle j : eq_ (K := name) := eqn (v 5) (v 0) (tm (cmp (zi j) zE)) (tm (cmp (zz j) jup)) (v (22 + j)). Definition zly j : eq_ (K := name) := eqn (v 5) (v 3) (tm (cmp (zi j) zY)) (tm (cmp (zz j) jdn)) (v (25 + j)).
Definition zoE := lde (v 5) (v 0) (ai (wh zo zE)) (ai zlu) (zle 0) (zle 1) (v 24). Definition zoY := lde (v 5) (v 3) (ai (wh zo zY)) (ai zld) (zly 0) (zly 1) (v 27).
Definition zEl := [ltrn (las zo zH jup); lpo zw jup; ltrn zoE]. Definition zYl := [ltrn (las zo zH jdn); lpo zw jdn; ltrn zoY].
Definition zk := lde (v 5) (v 1) (ai (wh zld di)) (ai (wh zlu dp)) (turn (mce (zz 0))) (turn (mce (zz 1))) (v 34).
Definition zN := lpath (las zl jdn di) [liv zl (turn jcl); ltrn (las zl jup dp)].
Definition zCR := lpath (ltrn (las zo zE dp)) [lpo zoE dp; lpath (ltrn zk) [ltrn (lpo zoY di); las zo zY di]].
Definition t3 (L R : led) n := [lsa L R; lsb L R; lsw L R (v n) (v (S n))].
Definition ZZl : list (Ty name) := firstn 5 ALl ++ [star; hom (v 5) jP; hom (v 5) jP; arr (hom (v 5) jP) (v 6) (v 7); star; ob 5 9; ob 5 9; cl 5 9 10 11; hom (v 9) jP; ob 9 0; ob 9 3; eq_ty zfE; eq_ty zfY; eq_ty zC;
  eq_ty (ls zw); eq_ty (lt_ zw); lty zw; eq_ty (zle 0); eq_ty (zle 1); lty zoE; eq_ty (zly 0); eq_ty (zly 1); lty zoY]
  ++ t3 (liv zo zfE) (lpl zEl) 28 ++ t3 (liv zo zfY) (lpl zYl) 31 ++ [lty zk] ++ t3 zk zN 35 ++ t3 (liv zo zC) zCR 38.
Definition ZZ := ctx_of ZZl.
Lemma ZZ_ok : ok_ctx name T ZZ. Proof. apply closed_sound. vmc. Qed.
Definition zc := [post_ zfE dp; zC; turn (post_ zfY di)].
Definition zm := [assoc zH jup dp; pre_ zH jcl; turn (assoc zH jdn di)].
Definition lrf (x : led) : trip := lrel (firstn 11 Dth) [] [] [] (gl2 0) (gl2 0) (xa x).
Definition lp := lpath. Definition tn := ltrn.
Definition zg0 := las zo (cmp zH jup) dp.
Definition zg1 := lpo (las zo zH jup) dp.
Definition zg2 := las zmu jup dp.
Definition zg3 := liv zmu jcl.
Definition zg4 := las zmu jdn di.
Definition zg5 := lpo (las zo zH jdn) di.
Definition zg6 := las zo (cmp zH jdn) di.
Definition zg7 := las zo zH ozu.
Definition zg8 := las zo zH ozd.
Definition zg9 := lpo (lpo zw jup) dp.
Definition zg10 := lpo zw ozu.
Definition zg11 := lpo zw ozd.
Definition zg12 := lpo (lpo zw jdn) di.
Definition zg13 := lpo zoE dp.
Definition zg14 := las zo zE dp.
Definition zg15 := lpo zoY di.
Definition zg16 := las zo zY di.
Definition zA1 := liv zo (assoc zH jup dp).
Definition zA2 := liv zo (pre_ zH jcl).
Definition zA3 := liv zo (assoc zH jdn di).
Definition zA3' := liv zo (turn (assoc zH jdn di)).
Definition zLL := liv zo (path (assoc zH jup dp) [pre_ zH jcl; turn (assoc zH jdn di)]).
Definition zRR := liv zo (path (post_ zfE dp) [zC; turn (post_ zfY di)]).
Definition zA12 := lthn zA1 zA2.
Definition zB1 := liv zo (post_ zfE dp).
Definition zB2 := liv zo zC.
Definition zB3 := liv zo (post_ zfY di).
Definition zB3' := liv zo (turn (post_ zfY di)).
Definition zP1 := lpo (liv zo zfE) dp.
Definition zP3 := lpo (liv zo zfY) di.
Definition zt1 := lpo (tn (las zo zH jup)) dp.
Definition zt3 := lpo (tn (las zo zH jdn)) di.
Definition zo1 := lpo (tn zoE) dp.
Definition zo3 := lpo (tn zoY) di.
Definition zl2 := las zl jup dp.
Definition zl4 := las zl jdn di.
Definition zl3 := liv zl jcl.
Definition zl3' := liv zl (turn jcl).
Definition zB12 := lthn zB1 zB2.
Definition zEND := lp (tn zg0) [tn zg1; zg2; zg3; tn zg4; zg5; zg6].
Lemma zp_A1 : tok ZZ (zA1) (lp (tn zg0) [tn zg1; zg2; zg7]) (r6 zo zH jup dp). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_A2 : tok ZZ (zA2) (lp (tn zg7) [zg3; zg8]) (r7 zo zH jcl). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_A3 : tok ZZ (zA3) (lp (tn zg6) [tn zg5; zg4; zg8]) (r6 zo zH jdn di). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_A3' : tok ZZ (zA3') (tn zA3) (r4_ zo (assoc zH jdn di)). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_LL : tok ZZ (zLL) (lp zA1 [zA2; zA3']) (r3 zo zm). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_RR : tok ZZ (zRR) (lthn zB12 zB3') (r3 zo zc). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_B1 : tok ZZ (zB1) (lp (tn zg0) [zP1; zg14]) (r5 zo zfE dp). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_B3 : tok ZZ (zB3) (lp (tn zg6) [zP3; zg16]) (r5 zo zfY di). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_B3' : tok ZZ (zB3') (tn zB3) (r4_ zo (post_ zfY di)). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_P1 : tok ZZ (zP1) (lp zt1 [zg9; zo1]) (r10 (liv zo zfE) zEl dp (v 28, v 29, v 30)). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_P3 : tok ZZ (zP3) (lp zt3 [zg12; zo3]) (r10 (liv zo zfY) zYl di (v 31, v 32, v 33)). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_t1 : tok ZZ (zt1) (tn zg1) (r10t (las zo zH jup) dp). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_t3 : tok ZZ (zt3) (tn zg5) (r10t (las zo zH jdn) di). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_o1 : tok ZZ (zo1) (tn zg13) (r10t zoE dp). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_o3 : tok ZZ (zo3) (tn zg15) (r10t zoY di). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_B2 : tok ZZ (zB2) (lp (tn zg14) [zg13; lp (tn zk) [tn zg15; zg16]]) (v 38, v 39, v 40). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_k : tok ZZ (zk) (lp zl4 [zl3'; tn zl2]) (v 35, v 36, v 37). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_l2 : tok ZZ (zl2) (lp (tn zg9) [zg2; zg10]) (r9 zw jup dp). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_l4 : tok ZZ (zl4) (lp (tn zg12) [zg4; zg11]) (r9 zw jdn di). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_l3 : tok ZZ (zl3) (lp (tn zg10) [zg3; zg11]) (r8 zw jcl). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_l3' : tok ZZ (zl3') (tn zl3) (r4_ zl jcl). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_A12 : tok ZZ (zA12) (zA12) (lrf zA12). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_B12 : tok ZZ (zB12) (zB12) (lrf zB12). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_LL2 : tok ZZ (zLL) (lthn zA12 zA3') (r3 zo zm). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_g13 : tok ZZ (zg13) (tn (tn zg13)) (r11 zg13). Proof. repeat split; apply ctm_sound; vmc. Qed.
Lemma zp_g4 : tok ZZ (zg4) (tn (tn zg4)) (r11 zg4). Proof. repeat split; apply ctm_sound; vmc. Qed.
