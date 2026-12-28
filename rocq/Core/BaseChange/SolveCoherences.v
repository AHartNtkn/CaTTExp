(* Factorisation problems (W, t, e, m, k, r) over an arrow a, and the coherences that solve them (used in CocartSolve.v). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep.
From CaTTExp Require Import Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv.
From CaTTExp Require Import Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps.
From CaTTExp Require Import Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ.
From CaTTExp Require Import Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops.
From CaTTExp Require Import Core.BaseChangeArrow Core.OverIdentity.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell).
Local Notation path := (path n_cell).
Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell).
Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell).
Local Notation one_l := (one_l n_cell).
Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
Local Notation ar := (arrow_of n_cell).
From CaTTExp Require Import Core.BaseChange.ProblemCells.
(* 0 W, 1 L, 2 R, 3 h : W → R, 4 χ : L → R, 5 d : L ≡ R, 6 |d| ≡ χ;  y := h ; |d|⁻¹ *)
Definition DHl : list (Ty name) := [star; star; star; ob 0 2; ob 1 2; eqv star (v 1) (v 2); eqv (ob 1 2) (ar star (v 1) (v 2) (v 5)) (v 4)].
Definition hy := comp (v 0) (v 2) (v 3) (v 1) (at_ [v 1; v 2; v 5; v 4; v 6] back_).
Definition hz i := comp (v 0) (v 2) (v 3) (v 7) (v i). Definition hc i := comp (v 1) (v 2) (v 4) (v 7) (v i). Definition yz i := comp (v 0) (v 1) hy (v 7) (v i).
(* 7 X, then x : W → X, x_R, x_L with x ≡ h ; x_R and x_L ≡ χ ; x_R *)
Definition trip n X : list (Ty name) := [ob 0 X; ob 2 X; ob 1 X; eqv (ob 0 X) (v n) (comp (v 0) (v 2) (v 3) (v X) (v (n + 1))); eqv (ob 1 X) (v (n + 2)) (comp (v 1) (v 2) (v 4) (v X) (v (n + 1)))].
Definition D4' := DHl ++ [star] ++ trip 8 7.
Definition h4' l := under D4' (ob 0 7) (v 8) (yz 10) l.
Definition g7 := map v (seq 0 7).
Definition h4at n := h4' (g7 ++ [v 7] ++ map v (seq n 5)).
(* cells: m, m_R, m_L with their cells *)
Definition cyR n n' m := carry (v 0) (v 7) (v n) (v n') (hz (n + 1)) (hz (n' + 1)) (v (n + 3)) (v (n' + 3)) (lwhisker (v 0) (v 2) (v 3) (v 7) (v (n + 1)) (v (n' + 1)) (v m)).
Definition cyL n n' m := carry (v 1) (v 7) (v (n + 2)) (v (n' + 2)) (hc (n + 1)) (hc (n' + 1)) (v (n + 4)) (v (n' + 4)) (lwhisker (v 1) (v 2) (v 4) (v 7) (v (n + 1)) (v (n' + 1)) (v m)).
Definition cyy n n' q q' m := carry (v 0) (v 7) (v n) (v n') (yz (n + 2)) (yz (n' + 2)) q q' (lwhisker (v 0) (v 1) hy (v 7) (v (n + 2)) (v (n' + 2)) m).
Definition cel n n' m := [cl 0 7 n n'; cl 2 7 (n + 1) (n' + 1); cl 1 7 (n + 2) (n' + 2); eqv (cl 0 7 n n') (v m) (cyR n n' (m + 1)); eqv (cl 1 7 (n + 2) (n' + 2)) (v (m + 2)) (cyL n n' (m + 1))].
Definition D3' := D4' ++ trip 13 7 ++ cel 8 13 18.
Definition f3' l := under D3' (cl 0 7 8 13) (v 18) (cyy 8 13 (h4at 8) (h4at 13) (v 20)) l.
Definition f3at n n' m := f3' (g7 ++ [v 7] ++ map v (seq n 5) ++ map v (seq n' 5) ++ map v (seq m 5)).
(* r *)
Definition D2' := D4' ++ trip 13 7 ++ trip 18 7 ++ cel 8 18 23 ++ cel 8 13 28 ++ cel 13 18 33 ++
  [eqv (cl 0 7 8 18) (v 23) (comp2 (v 0) (v 7) (v 8) (v 13) (v 28) (v 18) (v 33));
   eqv (cl 2 7 9 19) (v 24) (comp2 (v 2) (v 7) (v 9) (v 14) (v 29) (v 19) (v 34));
   eqv (cl 1 7 10 20) (v 25) (comp2 (v 1) (v 7) (v 10) (v 15) (v 30) (v 20) (v 35));
   eqv (eqv (cl 0 7 8 18) (v 23) (comp2 (v 0) (v 7) (v 8) (v 13) (v 28) (v 18) (v 33))) (v 38)
     (CR [v 0; v 2; v 7; v 3; v 8; v 9; v 11; v 13; v 14; v 16; v 18; v 19; v 21; v 23; v 24; v 26; v 28; v 29; v 31; v 33; v 34; v 36; v 39]);
   eqv (eqv (cl 1 7 10 20) (v 25) (comp2 (v 1) (v 7) (v 10) (v 15) (v 30) (v 20) (v 35))) (v 40)
     (CR [v 1; v 2; v 7; v 4; v 10; v 9; v 12; v 15; v 14; v 17; v 20; v 19; v 22; v 25; v 24; v 27; v 30; v 29; v 32; v 35; v 34; v 37; v 39])].
Definition B2 := eqv (cl 0 7 8 18) (v 23) (comp2 (v 0) (v 7) (v 8) (v 13) (v 28) (v 18) (v 33)).
Definition R2 := CR [v 0; v 1; v 7; hy; v 8; v 10; h4at 8; v 13; v 15; h4at 13; v 18; v 20; h4at 18; v 23; v 25; f3at 8 18 23; v 28; v 30; f3at 8 13 28; v 33; v 35; f3at 13 18 33; v 40].
Definition f2' l := under D2' B2 (v 38) R2 l.
Lemma h4_ok : ok_tm name T (ctx_of D4') (h4' (map v (seq 0 13))) (eqv (ob 0 7) (v 8) (yz 10)). Proof. apply ctm_sound. vmc. Qed.
Lemma f3_ok : ok_tm name T (ctx_of D3') (f3' (map v (seq 0 23))) (eqv (cl 0 7 8 13) (v 18) (cyy 8 13 (h4at 8) (h4at 13) (v 20))). Proof. apply ctm_sound. vmc. Qed.
Lemma f2_ok : ok_tm name T (ctx_of D2') (f2' (map v (seq 0 43))) (eqv B2 (v 38) R2). Proof. apply ctm_sound. vmc. Qed.
(* W, L, E, y; three maps x ≡ y ; x_L; the cells *)
Definition yo' X i := comp (v 0) (v 1) (v 3) (v X) (v i).
Definition tri n X : list (Ty name) := [ob 0 X; ob 1 X; eqv (ob 0 X) (v n) (yo' X (n + 1))].
Definition cyo X n n' q q' m := carry (v 0) (v X) (v n) (v n') (yo' X (n + 1)) (yo' X (n' + 1)) q q' (lwhisker (v 0) (v 1) (v 3) (v X) (v (n + 1)) (v (n' + 1)) m).
Definition Dmu : list (Ty name) := [star; star; star; ob 0 1] ++ tri 4 2 ++ tri 7 2 ++ tri 10 2 ++
  [cl 1 2 5 8; cl 0 2 4 7; eqv (cl 0 2 4 7) (v 14) (cyo 2 4 7 (v 6) (v 9) (v 13)); cl 1 2 8 11; cl 0 2 4 10; eqv (cl 0 2 4 10) (v 17) (cyo 2 4 10 (v 6) (v 12) (comp2 (v 1) (v 2) (v 5) (v 8) (v 13) (v 11) (v 16)))].
Definition wy := cyo 2 7 10 (v 9) (v 12) (v 16).
Definition mu_ l := under Dmu (cl 0 2 4 10) (comp2 (v 0) (v 2) (v 4) (v 7) (v 14) (v 10) wy) (v 17) l.
Lemma mu_ok : ok_tm name T (ctx_of Dmu) (mu_ (map v (seq 0 19))) (eqv (cl 0 2 4 10) (comp2 (v 0) (v 2) (v 4) (v 7) (v 14) (v 10) wy) (v 17)). Proof. apply ctm_sound. vmc. Qed.
(* κ : 0 W, 1 L, 2 E, 3 y, 4 X, 5 p, v 6, e 9, w_L 12, the cells of v ; p and e ; p at 13 and 15, k 17 *)
Definition xo' Z i := comp (v Z) (v 2) (v i) (v 4) (v 5).
Definition xq' n q : list (Ty name) := let H := eqv (ob 0 4) (xo' 0 n) (comp (v 0) (v 1) (v 3) (v 4) (xo' 1 (n + 1))) in
  [H; eqv H (v q) (after_c (v 0) (v 2) (v n) (v 1) (v 3) (v (n + 1)) (v 4) (v 5) (v (n + 2)))].
Definition Hk' := arr (ob 0 4) (xo' 0 6) (xo' 0 9).
Definition wy' := cyo 2 6 9 (v 8) (v 11) (v 12).
Definition pa' m := carry (v 0) (v 4) (xo' 0 6) (xo' 0 9) (comp (v 0) (v 1) (v 3) (v 4) (xo' 1 7)) (comp (v 0) (v 1) (v 3) (v 4) (xo' 1 10)) (v 13) (v 15)
  (lwhisker (v 0) (v 1) (v 3) (v 4) (xo' 1 7) (xo' 1 10) (whisker (v 1) (v 2) (v 7) (v 10) m (v 4) (v 5))).
Definition Dka : list (Ty name) := [star; star; star; ob 0 1; star; ob 2 4] ++ tri 6 2 ++ tri 9 2 ++ [cl 1 2 7 10] ++ xq' 6 13 ++ xq' 9 15 ++ [Hk'; eqv Hk' (v 17) (pa' (v 12))].
Definition wp' m := whisker (v 0) (v 2) (v 6) (v 9) m (v 4) (v 5).
Definition ka_ l := under Dka Hk' (wp' wy') (v 17) l.
Lemma ka_ok : ok_tm name T (ctx_of Dka) (ka_ (map v (seq 0 19))) (eqv Hk' (wp' wy') (v 17)). Proof. apply ctm_sound. vmc. Qed.
(* the same with m ≡ y ◃ m_L given: m 17, its cell 18 *)
Definition cM_ l := under (firstn 17 Dka ++ [cl 0 2 6 9; eqv (cl 0 2 6 9) (v 17) wy']) Hk' (wp' (v 17)) (pa' (v 12)) l.
Lemma cM_ok : ok_tm name T (ctx_of (firstn 17 Dka ++ [cl 0 2 6 9; eqv (cl 0 2 6 9) (v 17) wy'])) (cM_ (map v (seq 0 19))) (eqv Hk' (wp' (v 17)) (pa' (v 12))). Proof. apply ctm_sound. vmc. Qed.
(* r from μ and κ: W, E, X, p, n, u, e, A, w, m, μ, k, κ *)
Definition DRR : list (Ty name) := let P i := comp (v 0) (v 1) (v i) (v 2) (v 3) in let H i j := arr (ob 0 2) (P i) (P j) in
  [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; cl 0 1 4 5; cl 0 1 5 6; cl 0 1 4 6; eqv (cl 0 1 4 6) (cc 0 1 4 5 7 6 8) (v 9); H 5 6; eqv (H 5 6) (whisker (v 0) (v 1) (v 5) (v 6) (v 8) (v 2) (v 3)) (v 11)].
Definition BRR := let P i := comp (v 0) (v 1) (v i) (v 2) (v 3) in
  eqv (arr (ob 0 2) (P 4) (P 6)) (whisker (v 0) (v 1) (v 4) (v 6) (v 9) (v 2) (v 3)) (comp2 (v 0) (v 2) (P 4) (P 5) (whisker (v 0) (v 1) (v 4) (v 5) (v 7) (v 2) (v 3)) (P 6) (v 11)).
Definition RR l := match BRR with eqv B x y => coh_ n_cell (ctx_of DRR) (eqv B x y) (list_sub l) | _ => v 0 end.
Lemma RR_ok : ok_tm name T (ctx_of DRR) (RR (map v (seq 0 13))) BRR. Proof. apply ctm_sound. vmc. Qed.
(* r ≡ CR(y; …; chi_r) gives r ≡ RR: maps at 6, 9, 12, their cells after p at 15, 17, 19 *)
Section Rho.
Let xp Z i := comp (v Z) (v 2) (v i) (v 4) (v 5).
Let H i j := arr (ob 0 4) (xp 0 i) (xp 0 j).
Let hq n q := let Q := eqv (ob 0 4) (xp 0 n) (comp (v 0) (v 1) (v 3) (v 4) (xp 1 (n + 1))) in [Q; eqv Q (v q) (after_c (v 0) (v 2) (v n) (v 1) (v 3) (v (n + 1)) (v 4) (v 5) (v (n + 2)))].
Let wp Z i j m := whisker (v Z) (v 2) (v i) (v j) m (v 4) (v 5).
Let mL := comp2 (v 1) (v 2) (v 7) (v 10) (v 21) (v 13) (v 24).
Let cc_ i j qi qj m mL := cM_ [v 0; v 1; v 2; v 3; v 4; v 5; v i; v (i + 1); v (i + 2); v j; v (j + 1); v (j + 2); mL; v qi; v (qi + 1); v qj; v (qj + 1); v m; v (m + 1)].
Let pb i j qi qj mL := carry (v 0) (v 4) (xp 0 i) (xp 0 j) (comp (v 0) (v 1) (v 3) (v 4) (xp 1 (i + 1))) (comp (v 0) (v 1) (v 3) (v 4) (xp 1 (j + 1))) (v qi) (v qj) (lwhisker (v 0) (v 1) (v 3) (v 4) (xp 1 (i + 1)) (xp 1 (j + 1)) (wp 1 (i + 1) (j + 1) mL)).
Definition Brh := eqv (H 6 12) (wp 0 6 12 (v 25)) (comp2 (v 0) (v 4) (xp 0 6) (xp 0 9) (wp 0 6 9 (v 22)) (xp 0 12) (v 27)).
Definition Drh : list (Ty name) := [star; star; star; ob 0 1; star; ob 2 4] ++ tri 6 2 ++ tri 9 2 ++ tri 12 2 ++ hq 6 15 ++ hq 9 17 ++ hq 12 19 ++
  [cl 1 2 7 10; cl 0 2 6 9; eqv (cl 0 2 6 9) (v 22) (cyo 2 6 9 (v 8) (v 11) (v 21)); cl 1 2 10 13; cl 0 2 6 12; eqv (cl 0 2 6 12) (v 25) (cyo 2 6 12 (v 8) (v 14) mL);
   H 9 12; eqv (H 9 12) (v 27) (pb 9 12 17 19 (v 24)); Brh;
   eqv Brh (v 29) (CR [v 0; v 1; v 4; v 3; xp 0 6; xp 1 7; v 15; xp 0 9; xp 1 10; v 17; xp 0 12; xp 1 13; v 19; wp 0 6 12 (v 25); wp 1 7 13 mL; cc_ 6 12 15 19 25 mL; wp 0 6 9 (v 22); wp 1 7 10 (v 21); cc_ 6 9 15 17 22 (v 21); v 27; wp 1 10 13 (v 24); v 28;
      chi_r n_cell (v 1) (v 2) (v 7) (v 10) (v 21) (v 13) (v 24) (v 4) (v 5)])].
Definition wrh := cyo 2 9 12 (v 11) (v 14) (v 24).
Definition Rrh := RR [v 0; v 2; v 4; v 5; v 6; v 9; v 12; v 22; wrh; v 25; mu_ [v 0; v 1; v 2; v 3; v 6; v 7; v 8; v 9; v 10; v 11; v 12; v 13; v 14; v 21; v 22; v 23; v 24; v 25; v 26];
   v 27; ka_ [v 0; v 1; v 2; v 3; v 4; v 5; v 9; v 10; v 11; v 12; v 13; v 14; v 24; v 17; v 18; v 19; v 20; v 27; v 28]].
Definition rh_ l := under Drh Brh (v 29) Rrh l.
End Rho.
Lemma Drh_ok : ok_ctx name T (ctx_of Drh). Proof. apply closed_sound. vmc. Qed.
Lemma Rrh_ok : ok_tm name T (ctx_of Drh) Rrh Brh. Proof. apply ctm_sound. vmc. Qed.
Lemma rh_ok : ok_tm name T (ctx_of Drh) (rh_ (map v (seq 0 31))) (eqv Brh (v 29) Rrh). Proof. apply ctm_sound. vmc. Qed.
(* h4′ and f3′ after p *)
Definition D5' := D4' ++ [star; ob 7 13].
Definition pX3 Z i := comp (v Z) (v 7) (v i) (v 13) (v 14).
Definition h5l := h4' (g7 ++ [v 13; pX3 0 8; pX3 2 9; pX3 1 10; after_c (v 0) (v 7) (v 8) (v 2) (v 3) (v 9) (v 13) (v 14) (v 11); after_c (v 1) (v 7) (v 10) (v 2) (v 4) (v 9) (v 13) (v 14) (v 12)]).
Definition h5r := after_c (v 0) (v 7) (v 8) (v 1) hy (v 10) (v 13) (v 14) (h4at 8).
Definition h5t := eqv (ob 0 13) (pX3 0 8) (comp (v 0) (v 1) hy (v 13) (pX3 1 10)).
Definition h5' l := under D5' h5t h5l h5r l.
Lemma h5_ok : ok_tm name T (ctx_of D5') (h5' (map v (seq 0 15))) (eqv h5t h5l h5r). Proof. apply ctm_sound. vmc. Qed.
(* over 7 E, trips at 8 and 13, a cell at 18, then 23 X, 24 p *)
Definition D6' := D3' ++ [star; ob 7 23].
Definition pX Z i := comp (v Z) (v 7) (v i) (v 23) (v 24).
Definition trX n := [pX 0 n; pX 2 (n + 1); pX 1 (n + 2); after_c (v 0) (v 7) (v n) (v 2) (v 3) (v (n + 1)) (v 23) (v 24) (v (n + 3)); after_c (v 1) (v 7) (v (n + 2)) (v 2) (v 4) (v (n + 1)) (v 23) (v 24) (v (n + 4))].
Definition whX Z i j m := whisker (v Z) (v 7) (v i) (v j) (v m) (v 23) (v 24).
Definition cmX Z k o c := CM [v Z; v 2; v 7; v 23; v 24; v k; v (8 + o); v 9; v (11 + c); v (13 + o); v 14; v (16 + c); v (18 + o); v 19; v (21 + c)].
Definition f6l := f3' (g7 ++ [v 23] ++ trX 8 ++ trX 13 ++ [whX 0 8 13 18; whX 2 9 14 19; whX 1 10 15 20; cmX 0 3 0 0; cmX 1 4 2 1]).
Definition h4X n := h4' (g7 ++ [v 23] ++ trX n). 
Definition h5X n := h5' (g7 ++ [v 7] ++ map v (seq n 5) ++ [v 23; v 24]).
Definition f6r := cM_ [v 0; v 1; v 7; hy; v 23; v 24; v 8; v 10; h4at 8; v 13; v 15; h4at 13; v 20; h4X 8; h5X 8; h4X 13; h5X 13; v 18; f3at 8 13 18].
Definition f6t := eqv (arr (ob 0 23) (pX 0 8) (pX 0 13)) (whX 0 8 13 18) (carry (v 0) (v 23) (pX 0 8) (pX 0 13) (comp (v 0) (v 1) hy (v 23) (pX 1 10)) (comp (v 0) (v 1) hy (v 23) (pX 1 15)) (h4X 8) (h4X 13)
  (lwhisker (v 0) (v 1) hy (v 23) (pX 1 10) (pX 1 15) (whX 1 10 15 20))).
Definition f6' l := under D6' f6t f6l f6r l.
Lemma f6l_ok : ok_tm name T (ctx_of D6') f6l f6t. Proof. apply ctm_sound. vmc. Qed.
Lemma f6r_ok : ok_tm name T (ctx_of D6') f6r f6t. Proof. apply ctm_sound. vmc. Qed.
Lemma f6_ok : ok_tm name T (ctx_of D6') (f6' (map v (seq 0 25))) (eqv f6t f6l f6r). Proof. apply ctm_sound. vmc. Qed.
(* CR when two of its cells change *)
Definition crT := eqv (cl 0 2 4 10) (v 13) (comp2 (v 0) (v 2) (v 4) (v 7) (v 16) (v 10) (v 19)).
Definition Drr : list (Ty name) := let a := nth 15 Dr star in let b := nth 18 Dr star in Dr ++ [a; eqv a (v 15) (v 23); b; eqv b (v 18) (v 25)].
Definition cR2 := CR (map v (seq 0 15) ++ [v 23; v 16; v 17; v 25] ++ map v (seq 19 4)).
Definition rr_ l := under Drr crT (CR (map v (seq 0 23))) cR2 l.
Lemma rr_ok : ok_tm name T (ctx_of Drr) (rr_ (map v (seq 0 27))) (eqv crT (CR (map v (seq 0 23))) cR2). Proof. apply ctm_sound. vmc. Qed.
(* x ≡ y ≡ z ≡ w for x … : M ≡ N *)
Definition Dt3 : list (Ty name) := let B := eqv (cl 0 1 2 3) (v 4) (v 5) in [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; B; B; eqv B (v 6) (v 7); B; eqv B (v 7) (v 9); B; eqv B (v 9) (v 11)].
Definition tr3 l := under Dt3 (eqv (cl 0 1 2 3) (v 4) (v 5)) (v 6) (v 11) l.
