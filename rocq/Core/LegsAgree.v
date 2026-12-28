(* The legs of the glued object agree over A, and after can.

   E_B = ι_B*E and E_C = ι_C*E over a square j ; ι_B ≡ k ; ι_C, U = j*E_B, and X is E over j ; ι_B, with b_B : X → E_B
   and b_C : X → E_C over E and A. For the map r : X → U:
     [zpf_ok]        b_C and r followed by U → E_C have equal components, over S, so they are equal
     [ypB_ok, ypC_ok] with the glued cell this gives b_B ; leg_B ≡ b_C ; leg_C, and after can it is the
                     composite of the cells to E
     [gvt_ok]        the glued cell of a pushout after a map out of it is the cell of the cocone *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover.
From CaTTExp Require Import Core.PullUnit Core.PieceMaps Core.PushFuseAt Core.CanOverBase Core.DoublePull.
(* 0 U, 1 E_B, 2 E_C, 3 E, 4 S, 5 B, 6 C, 7 A, 8 E over j ; ι_B; the maps 9-25, the cells 26-40 and the conditions *)
Definition xup := mpv 0 1 9. Definition xeB := mpv 1 3 10. Definition xp := mpv 3 4 11. Definition xpB := mpv 1 5 12. Definition xiB := mpv 5 4 13. Definition xdn := mpv 0 7 14. Definition xj := mpv 7 5 15. Definition xk := mpv 7 6 16. Definition xiC := mpv 6 4 17. Definition xeC := mpv 2 3 18. Definition xpC := mpv 2 6 19. Definition xl := mpv 0 2 20. Definition zbB := mpv 8 1 21. Definition zbC := mpv 8 2 22. Definition zuA := mpv 8 3 23. Definition zdA := mpv 8 7 24. Definition zr := mpv 8 0 25.
Definition xaB : eq_ (K := name) := eqn (dom (cmp xeB xp)) (cod_ (cmp xeB xp)) (tm (cmp xeB xp)) (tm (cmp xpB xiB)) (v 26). Definition xaC : eq_ (K := name) := eqn (dom (cmp xeC xp)) (cod_ (cmp xeC xp)) (tm (cmp xeC xp)) (tm (cmp xpC xiC)) (v 27). Definition xcU : eq_ (K := name) := eqn (dom (cmp xup xpB)) (cod_ (cmp xup xpB)) (tm (cmp xup xpB)) (tm (cmp xdn xj)) (v 28). Definition xcS : eq_ (K := name) := eqn (dom (cmp xj xiB)) (cod_ (cmp xj xiB)) (tm (cmp xj xiB)) (tm (cmp xk xiC)) (v 29). Definition xlo : eq_ (K := name) := eqn (dom (cmp xl xpC)) (cod_ (cmp xl xpC)) (tm (cmp xl xpC)) (tm (cmp xdn xk)) (v 30). Definition zcc : eq_ (K := name) := eqn (dom (cmp xup xeB)) (cod_ (cmp xup xeB)) (tm (cmp xup xeB)) (tm (cmp xl xeC)) (v 31). Definition zcX : eq_ (K := name) := eqn (dom (cmp zuA xp)) (cod_ (cmp zuA xp)) (tm (cmp zuA xp)) (tm (cmp zdA (cmp xj xiB))) (v 32). Definition zb6 : eq_ (K := name) := eqn (dom zuA) (cod_ zuA) (tm zuA) (tm (cmp zbB xeB)) (v 33). Definition zb7 : eq_ (K := name) := eqn (dom (cmp zdA xj)) (cod_ (cmp zdA xj)) (tm (cmp zdA xj)) (tm (cmp zbB xpB)) (v 34). Definition zc6 : eq_ (K := name) := eqn (dom zuA) (cod_ zuA) (tm zuA) (tm (cmp zbC xeC)) (v 35). Definition zc7 : eq_ (K := name) := eqn (dom (cmp zdA xk)) (cod_ (cmp zdA xk)) (tm (cmp zdA xk)) (tm (cmp zbC xpC)) (v 36). Definition zr6 : eq_ (K := name) := eqn (dom zbB) (cod_ zbB) (tm zbB) (tm (cmp zr xup)) (v 37). Definition zr7 : eq_ (K := name) := eqn (dom zdA) (cod_ zdA) (tm zdA) (tm (cmp zr xdn)) (v 38). Definition zhB : eq_ (K := name) := eqn (dom (cmp xj xiB)) (cod_ (cmp xj xiB)) (tm (cmp xj xiB)) (tm (cmp xj xiB)) (v 39). Definition zhC : eq_ (K := name) := eqn (dom (cmp xj xiB)) (cod_ (cmp xj xiB)) (tm (cmp xj xiB)) (tm (cmp xk xiC)) (v 40).
Definition LAl : list (Ty name) := [star; star; star; star; star; star; star; star; star; ob 0 1; ob 1 3; ob 3 4; ob 1 5; ob 5 4; ob 0 7; ob 7 5; ob 7 6; ob 6 4; ob 2 3; ob 2 6; ob 0 2; ob 8 1; ob 8 2; ob 8 3; ob 8 7; ob 8 0; eq_ty xaB; eq_ty xaC; eq_ty xcU; eq_ty xcS; eq_ty xlo; eq_ty zcc; eq_ty zcX; eq_ty zb6; eq_ty zb7; eq_ty zc6; eq_ty zc7; eq_ty zr6; eq_ty zr7; eq_ty zhB; eq_ty zhC;
  eqt_ zhB (rfl (dom (cmp xj xiB)) (cod_ (cmp xj xiB)) (tm (cmp xj xiB)));
  eqt_ zhC xcS;
  eqt_ (path zcX [(pre_ zdA zhB); (turn (assoc zdA xj xiB))]) (path (post_ zb6 xp) [(assoc zbB xeB xp); (pre_ zbB xaB); (turn (assoc zbB xpB xiB)); (turn (post_ zb7 xiB))]);
  eqt_ (path zcX [(pre_ zdA zhC); (turn (assoc zdA xk xiC))]) (path (post_ zc6 xp) [(assoc zbC xeC xp); (pre_ zbC xaC); (turn (assoc zbC xpC xiC)); (turn (post_ zc7 xiC))]);
  eqt_ (turn zb7) (path (post_ zr6 xpB) [(assoc zr xup xpB); (pre_ zr xcU); (turn (assoc zr xdn xj)); (turn (post_ zr7 xj))]);
  eqt_ (path (turn (assoc xup xpB xiB)) [(post_ xcU xiB); (assoc xdn xj xiB); (pre_ xdn xcS); (turn (assoc xdn xk xiC)); (post_ (turn xlo) xiC); (assoc xl xpC xiC)]) (path (turn (pre_ xup xaB)) [(turn (assoc xup xeB xp)); (post_ zcc xp); (assoc xl xeC xp); (pre_ xl xaC)])].
Definition mvK (x b a c d t : eq_ (K := name)) (q : Tm name) : Tm name := let e i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 5) (v 7); ob 0 1; eqv (ob 0 1) (v 3) (v 9); ob 0 1; eqv (ob 0 1) (v 9) (v 11); eqv (ob 0 1) (v 7) (v 11);
      eqv (eqv (ob 0 1) (v 7) (v 11)) (v 13) (pf (path (turn (e 5 7 8)) [turn (e 2 5 6); e 2 3 4; e 3 9 10; e 9 11 12]))]
    (eqv (ob 0 1) (v 2) (v 3)) (v 4) (pf (path (e 2 5 6) [e 5 7 8; e 7 11 13; turn (e 9 11 12); turn (e 3 9 10)]))
   [from x; to x; lhs x; rhs x; pf x; rhs a; pf a; rhs b; pf b; rhs c; pf c; rhs d; pf d; pf t; q].
Definition prr (h : map_ (K := name)) (e : eq_ (K := name)) : Tm name := let H := mpv 0 1 3 in let E0 := pre_ H (eqn (v 1) (v 2) (v 4) (v 5) (v 6)) in
  under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5)] (eq_ty (pre_ H (rfl (v 1) (v 2) (v 4)))) (pf (pre_ H (rfl (v 1) (v 2) (v 4)))) (pf (path E0 [turn E0])) [dom h; cod_ h; to e; tm h; lhs e; rhs e; pf e].
Definition zdu := (path (turn zc6) [zb6; (post_ zr6 xeB); (assoc zr xup xeB); (pre_ zr zcc); (turn (assoc zr xl xeC))]). Definition zdd := (path (turn zc7) [(post_ zr7 xk); (assoc zr xdn xk); (pre_ zr (turn xlo)); (turn (assoc zr xl xpC))]).
Definition zpf : Tm name := calc [(0, true, (assoc zbC xeC xp)); (1, true, (pre_ zbC xaC)); (2, false, (assoc zbC xpC xiC)); (3, false, (post_ zc7 xiC)); (4, true, (assoc zdA xk xiC)); (5, false, (pre_ zdA xcS)); (6, false, (assoc zdA xj xiB)); (7, true, (post_ zb7 xiB)); (8, true, (assoc zbB xpB xiB)); (9, false, (pre_ zbB xaB)); (10, false, (assoc zbB xeB xp)); (6, false, zcX); (5, true, (post_ zr7 (cmp xk xiC))); (13, true, (assoc zr xdn (cmp xk xiC))); (14, false, (pre_ zr (pre_ xdn xcS))); (15, false, (pre_ zr (assoc xdn xj xiB))); (16, false, (pre_ zr (post_ xcU xiB))); (17, true, (pre_ zr (assoc xup xpB xiB))); (18, false, (pre_ zr (pre_ xup xaB))); (19, false, (pre_ zr (assoc xup xeB xp))); (14, false, (pre_ zr (assoc xdn xk xiC))); (21, true, (pre_ zr (post_ (turn xlo) xiC))); (22, true, (pre_ zr (assoc xl xpC xiC))); (23, false, (pre_ zr (pre_ xl xaC))); (24, false, (pre_ zr (assoc xl xeC xp))); (19, false, (assoc zr xup (cmp xeB xp))); (18, false, (assoc zr xup (cmp xpB xiB))); (20, false, (assoc zr (cmp xup xeB) xp)); (28, false, (post_ (assoc zr xup xeB) xp)); (17, false, (assoc zr (cmp xup xpB) xiB)); (30, false, (post_ (assoc zr xup xpB) xiB)); (15, false, (assoc zr xdn (cmp xj xiB))); (16, false, (assoc zr (cmp xdn xj) xiB)); (33, false, (post_ (assoc zr xdn xj) xiB)); (21, false, (assoc zr (cmp xdn xk) xiC)); (35, false, (post_ (assoc zr xdn xk) xiC)); (24, false, (assoc zr xl (cmp xeC xp))); (23, false, (assoc zr xl (cmp xpC xiC))); (25, false, (assoc zr (cmp xl xeC) xp)); (39, false, (post_ (assoc zr xl xeC) xp)); (22, false, (assoc zr (cmp xl xpC) xiC)); (41, false, (post_ (assoc zr xl xpC) xiC))]
  [(29, 26, (assoc (cmp zr xup) xeB xp), (fun g s => path (g 28) [g 27; g 19; turn (g 25)]), pentC zr xup xeB xp);
   (31, 27, (assoc (cmp zr xup) xpB xiB), (fun g s => path (g 30) [g 29; g 17; turn (g 26)]), pentC zr xup xpB xiB);
   (34, 32, (assoc (cmp zr xdn) xj xiB), (fun g s => path (g 33) [g 32; g 15; turn (g 31)]), pentC zr xdn xj xiB);
   (36, 13, (assoc (cmp zr xdn) xk xiC), (fun g s => path (g 35) [g 34; g 20; turn (g 13)]), pentC zr xdn xk xiC);
   (40, 37, (assoc (cmp zr xl) xeC xp), (fun g s => path (g 39) [g 38; g 24; turn (g 36)]), pentC zr xl xeC xp);
   (42, 38, (assoc (cmp zr xl) xpC xiC), (fun g s => path (g 41) [g 40; g 22; turn (g 37)]), pentC zr xl xpC xiC);
   (26, 27, (pre_ (cmp zr xup) xaB), (fun g s => path (g 25) [g 18; turn (g 26)]), prpr true zr xup xaB);
   (37, 38, (pre_ (cmp zr xl) xaC), (fun g s => path (g 36) [g 23; turn (g 37)]), prpr true zr xl xaC);
   (32, 13, (pre_ (cmp zr xdn) xcS), (fun g s => path (g 31) [g 14; turn (g 13)]), prpr true zr xdn xcS);
   (30, 33, (post_ (pre_ zr xcU) xiB), (fun g s => path (g 29) [g 16; turn (g 32)]), popre zr xcU xiB);
   (35, 41, (post_ (pre_ zr (turn xlo)) xiC), (fun g s => path (g 34) [g 21; turn (g 40)]), popre zr (turn xlo) xiC);
   (6, 6, (pre_ zdA (rfl (dom (cmp xj xiB)) (cod_ (cmp xj xiB)) (tm (cmp xj xiB)))), (fun g s => path (g 5) [turn (g 5)]), prr zdA xcS);
   (6, 6, (pre_ zdA zhB), (fun g s => s 11), pr2 zdA zhB (rfl (dom (cmp xj xiB)) (cod_ (cmp xj xiB)) (tm (cmp xj xiB))) (v 41));
   (6, 5, (pre_ zdA zhC), (fun g s => g 5), pr2 zdA zhC xcS (v 42));
   (12, 7, (path zcX [(pre_ zdA zhB); (turn (assoc zdA xj xiB))]), (fun g s => path (g 11) [s 12; turn (g 6)]), rfl2 (path zcX [(pre_ zdA zhB); (turn (assoc zdA xj xiB))]));
   (12, 4, (path zcX [(pre_ zdA zhC); (turn (assoc zdA xk xiC))]), (fun g s => path (g 11) [s 13; turn (g 4)]), rfl2 (path zcX [(pre_ zdA zhC); (turn (assoc zdA xk xiC))]));
   (12, 11, (post_ zb6 xp), (fun g s => path (s 14) [g 7; g 8; turn (g 9); turn (g 10)]), mv5 (post_ zb6 xp) (assoc zbB xeB xp) (pre_ zbB xaB) (assoc zbB xpB xiB) (post_ zb7 xiB) (path zcX [(pre_ zdA zhB); (turn (assoc zdA xj xiB))]) (v 43));
   (12, 0, (post_ zc6 xp), (fun g s => path (s 15) [g 3; g 2; turn (g 1); turn (g 0)]), mv5 (post_ zc6 xp) (assoc zbC xeC xp) (pre_ zbC xaC) (assoc zbC xpC xiC) (post_ zc7 xiC) (path zcX [(pre_ zdA zhC); (turn (assoc zdA xk xiC))]) (v 44));
   (6, 32, (post_ zr7 (cmp xj xiB)), (fun g s => path (g 5) [g 12; turn (s 8)]), inter' zr7 xcS);
   (7, 34, (post_ (post_ zr7 xj) xiB), (fun g s => path (g 6) [s 18; turn (s 2)]), popo zr7 xj xiB);
   (4, 36, (post_ (post_ zr7 xk) xiC), (fun g s => path (g 4) [g 12; turn (s 3)]), popo zr7 xk xiC);
   (8, 7, (post_ (turn zb7) xiB), (fun g s => turn (g 7)), pstT zb7 xiB);
   (33, 30, (post_ (turn (pre_ zr xcU)) xiB), (fun g s => turn (s 9)), pstT (pre_ zr xcU) xiB);
   (30, 31, (post_ (turn (assoc zr xup xpB)) xiB), (fun g s => turn (g 30)), pstT (assoc zr xup xpB) xiB);
   (8, 31, (post_ (path (turn zb7) [(post_ zr7 xj); (assoc zr xdn xj); (turn (pre_ zr xcU)); (turn (assoc zr xup xpB))]) xiB), (fun g s => path (s 21) [s 19; g 33; s 22; s 23]), postN [(turn zb7); (post_ zr7 xj); (assoc zr xdn xj); (turn (pre_ zr xcU)); (turn (assoc zr xup xpB))] xiB);
   (8, 31, (post_ (post_ zr6 xpB) xiB), (fun g s => s 24), po2 (post_ zr6 xpB) (path (turn zb7) [(post_ zr7 xj); (assoc zr xdn xj); (turn (pre_ zr xcU)); (turn (assoc zr xup xpB))]) (mv5 (post_ zr6 xpB) (assoc zr xup xpB) (pre_ zr xcU) (assoc zr xdn xj) (post_ zr7 xj) (turn zb7) (v 45)) xiB);
   (9, 27, (post_ zr6 (cmp xpB xiB)), (fun g s => path (turn (g 8)) [s 25; s 1]), pas zr6 xpB xiB);
   (10, 26, (post_ zr6 (cmp xeB xp)), (fun g s => path (g 9) [s 26; turn (s 6)]), inter' zr6 xaB);
   (11, 29, (post_ (post_ zr6 xeB) xp), (fun g s => path (g 10) [s 27; turn (s 0)]), popo zr6 xeB xp);
   (18, 17, (pre_ zr (turn (assoc xup xpB xiB))), (fun g s => turn (g 17)), preT zr (assoc xup xpB xiB));
   (14, 21, (pre_ zr (turn (assoc xdn xk xiC))), (fun g s => turn (g 20)), preT zr (assoc xdn xk xiC));
   (18, 23, (pre_ zr (path (turn (assoc xup xpB xiB)) [(post_ xcU xiB); (assoc xdn xj xiB); (pre_ xdn xcS); (turn (assoc xdn xk xiC)); (post_ (turn xlo) xiC); (assoc xl xpC xiC)])), (fun g s => path (s 29) [g 16; g 15; g 14; s 30; g 21; g 22]), preN zr [(turn (assoc xup xpB xiB)); (post_ xcU xiB); (assoc xdn xj xiB); (pre_ xdn xcS); (turn (assoc xdn xk xiC)); (post_ (turn xlo) xiC); (assoc xl xpC xiC)]);
   (23, 24, (pre_ zr (turn (pre_ xl xaC))), (fun g s => turn (g 23)), preT zr (pre_ xl xaC));
   (24, 25, (pre_ zr (turn (assoc xl xeC xp))), (fun g s => turn (g 24)), preT zr (assoc xl xeC xp));
   (20, 25, (pre_ zr (path (assoc xup xeB xp) [(pre_ xup xaB); (path (turn (assoc xup xpB xiB)) [(post_ xcU xiB); (assoc xdn xj xiB); (pre_ xdn xcS); (turn (assoc xdn xk xiC)); (post_ (turn xlo) xiC); (assoc xl xpC xiC)]); (turn (pre_ xl xaC)); (turn (assoc xl xeC xp))])), (fun g s => path (g 19) [g 18; s 31; s 32; s 33]), preN zr [(assoc xup xeB xp); (pre_ xup xaB); (path (turn (assoc xup xpB xiB)) [(post_ xcU xiB); (assoc xdn xj xiB); (pre_ xdn xcS); (turn (assoc xdn xk xiC)); (post_ (turn xlo) xiC); (assoc xl xpC xiC)]); (turn (pre_ xl xaC)); (turn (assoc xl xeC xp))]);
   (20, 25, (pre_ zr (post_ zcc xp)), (fun g s => s 34), pr2 zr (post_ zcc xp) (path (assoc xup xeB xp) [(pre_ xup xaB); (path (turn (assoc xup xpB xiB)) [(post_ xcU xiB); (assoc xdn xj xiB); (pre_ xdn xcS); (turn (assoc xdn xk xiC)); (post_ (turn xlo) xiC); (assoc xl xpC xiC)]); (turn (pre_ xl xaC)); (turn (assoc xl xeC xp))]) (mvK (post_ zcc xp) (pre_ xup xaB) (assoc xup xeB xp) (assoc xl xeC xp) (pre_ xl xaC) (path (turn (assoc xup xpB xiB)) [(post_ xcU xiB); (assoc xdn xj xiB); (pre_ xdn xcS); (turn (assoc xdn xk xiC)); (post_ (turn xlo) xiC); (assoc xl xpC xiC)]) (v 46)));
   (28, 39, (post_ (pre_ zr zcc) xp), (fun g s => path (g 27) [s 35; turn (g 38)]), popre zr zcc xp);
   (0, 12, (post_ (turn zc6) xp), (fun g s => turn (s 17)), pstT zc6 xp);
   (39, 40, (post_ (turn (assoc zr xl xeC)) xp), (fun g s => turn (g 39)), pstT (assoc zr xl xeC) xp);
   (0, 40, (post_ (path (turn zc6) [zb6; (post_ zr6 xeB); (assoc zr xup xeB); (pre_ zr zcc); (turn (assoc zr xl xeC))]) xp), (fun g s => path (s 37) [s 16; s 28; g 28; s 36; s 38]), postN [(turn zc6); zb6; (post_ zr6 xeB); (assoc zr xup xeB); (pre_ zr zcc); (turn (assoc zr xl xeC))] xp);
   (3, 4, (post_ (turn zc7) xiC), (fun g s => turn (g 3)), pstT zc7 xiC);
   (41, 42, (post_ (turn (assoc zr xl xpC)) xiC), (fun g s => turn (g 41)), pstT (assoc zr xl xpC) xiC);
   (3, 42, (post_ (path (turn zc7) [(post_ zr7 xk); (assoc zr xdn xk); (pre_ zr (turn xlo)); (turn (assoc zr xl xpC))]) xiC), (fun g s => path (s 40) [s 20; g 35; s 10; s 41]), postN [(turn zc7); (post_ zr7 xk); (assoc zr xdn xk); (pre_ zr (turn xlo)); (turn (assoc zr xl xpC))] xiC)]
  (fun g s => path (g 0) [g 1; turn (g 2)]) (fun g s => path (s 39) [s 4; s 7; turn (s 5); turn (s 42)]).
Definition zL := (path (assoc zbC xeC xp) [(pre_ zbC xaC); (turn (assoc zbC xpC xiC))]). Definition zR := (path (post_ (path (turn zc6) [zb6; (post_ zr6 xeB); (assoc zr xup xeB); (pre_ zr zcc); (turn (assoc zr xl xeC))]) xp) [(assoc (cmp zr xl) xeC xp); (pre_ (cmp zr xl) xaC); (turn (assoc (cmp zr xl) xpC xiC)); (turn (post_ (path (turn zc7) [(post_ zr7 xk); (assoc zr xdn xk); (pre_ zr (turn xlo)); (turn (assoc zr xl xpC))]) xiC))]).
(* the two legs of the glued object agree over A, and after can. After the entries of LAl: 47 L, 48 49 the legs, 50 can, 51 the glued cell, 52 53 the legs after can, 54 E over j ; ι_B → E_C in two ways, 55 the glued cell after can, 56 54 after e_C *)
Definition ylB := mpv 1 47 48. Definition ylC := mpv 2 47 49. Definition ycn := mpv 47 3 50.
Definition yG : eq_ (K := name) := eqn (dom (cmp xup ylB)) (cod_ (cmp xup ylB)) (tm (cmp xup ylB)) (tm (cmp xl ylC)) (v 51). Definition yqB : eq_ (K := name) := eqn (dom (cmp ylB ycn)) (cod_ (cmp ylB ycn)) (tm (cmp ylB ycn)) (tm xeB) (v 52). Definition yqC : eq_ (K := name) := eqn (dom (cmp ylC ycn)) (cod_ (cmp ylC ycn)) (tm (cmp ylC ycn)) (tm xeC) (v 53). Definition yth : eq_ (K := name) := eqn (dom zbC) (cod_ zbC) (tm zbC) (tm (cmp zr xl)) (v 54).
Definition LBl : list (Ty name) := LAl ++ [star; hom (v 1) (v 47); hom (v 2) (v 47); hom (v 47) (v 3); eq_ty yG; eq_ty yqB; eq_ty yqC; eq_ty yth; eqt_ (post_ yG ycn) (path (assoc xup ylB ycn) [(pre_ xup yqB); zcc; (turn (pre_ xl yqC)); (turn (assoc xl ylC ycn))]); eqt_ (post_ yth xeC) zdu].
Definition yqA := (path (assoc zbB ylB ycn) [(pre_ zbB yqB); (turn zb6)]). Definition yfC := (path (post_ zr6 ylB) [(assoc zr xup ylB); (pre_ zr yG); (turn (assoc zr xl ylC)); (turn (post_ yth ylC))]).
Definition por (E0 : eq_ (K := name)) (x h : map_ (K := name)) : Tm name := let X := mpv 0 1 3 in let H := mpv 1 2 4 in let e := eqn (v 0) (v 2) (tm (cmp X H)) (v 5) (v 6) in
  under [star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5)] (eq_ty (post_ (rfl (v 0) (v 1) (v 3)) H)) (pf (post_ (rfl (v 0) (v 1) (v 3)) H)) (pf (path e [turn e])) [dom x; cod_ x; cod_ h; tm x; tm h; rhs E0; pf E0].
Definition ypC : Tm name := calc [(0, true, zb6); (1, false, (pre_ zbB yqB)); (2, false, (assoc zbB ylB ycn)); (0, true, zc6); (4, false, (pre_ zbC yqC)); (5, false, (assoc zbC ylC ycn)); (1, true, (post_ zr6 xeB)); (7, true, (assoc zr xup xeB)); (8, true, (pre_ zr zcc)); (9, false, (assoc zr xl xeC)); (8, false, (pre_ zr (pre_ xup yqB))); (11, false, (pre_ zr (assoc xup ylB ycn))); (9, false, (pre_ zr (pre_ xl yqC))); (13, false, (pre_ zr (assoc xl ylC ycn))); (12, false, (assoc zr (cmp xup ylB) ycn)); (15, false, (post_ (assoc zr xup ylB) ycn)); (14, false, (assoc zr (cmp xl ylC) ycn)); (17, false, (post_ (assoc zr xl ylC) ycn)); (11, false, (assoc zr xup (cmp ylB ycn))); (13, false, (assoc zr xl (cmp ylC ycn)))]
  [(3, 0, (path (assoc zbB ylB ycn) [(pre_ zbB yqB); (turn zb6)]), (fun g s => path (g 2) [g 1; turn (g 0)]), rfl2 (path (assoc zbB ylB ycn) [(pre_ zbB yqB); (turn zb6)]));
   (16, 19, (assoc (cmp zr xup) ylB ycn), (fun g s => path (g 15) [g 14; g 11; turn (g 18)]), pentC zr xup ylB ycn);
   (18, 20, (assoc (cmp zr xl) ylC ycn), (fun g s => path (g 17) [g 16; g 13; turn (g 19)]), pentC zr xl ylC ycn);
   (19, 7, (pre_ (cmp zr xup) yqB), (fun g s => path (g 18) [g 10; turn (g 7)]), prpr true zr xup yqB);
   (20, 10, (pre_ (cmp zr xl) yqC), (fun g s => path (g 19) [g 12; turn (g 9)]), prpr true zr xl yqC);
   (2, 19, (post_ zr6 (cmp ylB ycn)), (fun g s => path (g 1) [g 6; turn (s 3)]), inter' zr6 yqB);
   (3, 16, (post_ (post_ zr6 ylB) ycn), (fun g s => path (g 2) [s 5; turn (s 1)]), popo zr6 ylB ycn);
   (9, 13, (pre_ zr (turn (pre_ xl yqC))), (fun g s => turn (g 12)), preT zr (pre_ xl yqC));
   (13, 14, (pre_ zr (turn (assoc xl ylC ycn))), (fun g s => turn (g 13)), preT zr (assoc xl ylC ycn));
   (12, 14, (pre_ zr (path (assoc xup ylB ycn) [(pre_ xup yqB); zcc; (turn (pre_ xl yqC)); (turn (assoc xl ylC ycn))])), (fun g s => path (g 11) [g 10; g 8; s 7; s 8]), preN zr [(assoc xup ylB ycn); (pre_ xup yqB); zcc; (turn (pre_ xl yqC)); (turn (assoc xl ylC ycn))]);
   (12, 14, (pre_ zr (post_ yG ycn)), (fun g s => s 9), pr2 zr (post_ yG ycn) (path (assoc xup ylB ycn) [(pre_ xup yqB); zcc; (turn (pre_ xl yqC)); (turn (assoc xl ylC ycn))]) (v 55));
   (15, 17, (post_ (pre_ zr yG) ycn), (fun g s => path (g 14) [s 10; turn (g 16)]), popre zr yG ycn);
   (4, 10, (path (turn zc6) [zb6; (post_ zr6 xeB); (assoc zr xup xeB); (pre_ zr zcc); (turn (assoc zr xl xeC))]), (fun g s => path (turn (g 3)) [g 0; g 6; g 7; g 8; turn (g 9)]), rfl2 (path (turn zc6) [zb6; (post_ zr6 xeB); (assoc zr xup xeB); (pre_ zr zcc); (turn (assoc zr xl xeC))]));
   (4, 10, (post_ yth xeC), (fun g s => s 12), (v 56));
   (5, 20, (post_ yth (cmp ylC ycn)), (fun g s => path (g 4) [s 13; turn (s 4)]), inter' yth yqC);
   (6, 18, (post_ (post_ yth ylC) ycn), (fun g s => path (g 5) [s 14; turn (s 2)]), popo yth ylC ycn);
   (17, 18, (post_ (turn (assoc zr xl ylC)) ycn), (fun g s => turn (g 17)), pstT (assoc zr xl ylC) ycn);
   (18, 6, (post_ (turn (post_ yth ylC)) ycn), (fun g s => turn (s 15)), pstT (post_ yth ylC) ycn);
   (3, 6, (post_ (path (post_ zr6 ylB) [(assoc zr xup ylB); (pre_ zr yG); (turn (assoc zr xl ylC)); (turn (post_ yth ylC))]) ycn), (fun g s => path (s 6) [g 15; s 11; s 16; s 17]), postN [(post_ zr6 ylB); (assoc zr xup ylB); (pre_ zr yG); (turn (assoc zr xl ylC)); (turn (post_ yth ylC))] ycn)]
  (fun g s => g 3) (fun g s => path (turn (s 0)) [s 18; g 5; g 4]).
Definition ypB : Tm name := calc [(0, true, zb6); (1, false, (pre_ zbB yqB)); (2, false, (assoc zbB ylB ycn))]
  [(3, 0, (path (assoc zbB ylB ycn) [(pre_ zbB yqB); (turn zb6)]), (fun g s => path (g 2) [g 1; turn (g 0)]), rfl2 (path (assoc zbB ylB ycn) [(pre_ zbB yqB); (turn zb6)]));
   (3, 3, (post_ (rfl (dom (cmp zbB ylB)) (cod_ (cmp zbB ylB)) (tm (cmp zbB ylB))) ycn), (fun g s => path (g 2) [turn (g 2)]), por (assoc zbB ylB ycn) (cmp zbB ylB) ycn)]
  (fun g s => g 0) (fun g s => path (turn (s 0)) [s 1; g 2; g 1]).
Definition yRC := (path (turn (path (assoc zbB ylB ycn) [(pre_ zbB yqB); (turn zb6)])) [(post_ (path (post_ zr6 ylB) [(assoc zr xup ylB); (pre_ zr yG); (turn (assoc zr xl ylC)); (turn (post_ yth ylC))]) ycn); (assoc zbC ylC ycn); (pre_ zbC yqC)]). Definition yRB := (path (turn (path (assoc zbB ylB ycn) [(pre_ zbB yqB); (turn zb6)])) [(post_ (rfl (dom (cmp zbB ylB)) (cod_ (cmp zbB ylB)) (tm (cmp zbB ylB))) ycn); (assoc zbB ylB ycn); (pre_ zbB yqB)]).
(* the glued cell after a map out of the pushout: 0 A, 1 B, 2 C, 3 X, 4 j, 5 k, 6 7 the legs of a cocone, 8 its cell *)
Definition gcc : eq_ (K := name) := eqn (v 0) (v 3) (tm (cmp (mpv 0 1 4) (mpv 1 3 6))) (tm (cmp (mpv 0 2 5) (mpv 2 3 7))) (v 8).
Definition GVl : list (Ty name) := [star; star; star; star; ob 0 1; ob 0 2; ob 1 3; ob 2 3; eq_ty gcc]. Definition GV := ctx_of GVl.
Definition gvp := [v 0; v 1; v 2; v 4; v 5]. Definition gvs := [v 3; v 6; v 7; v 8].
Definition gvn := recm gvp gvs. Definition gvG : eq_ (K := name) := PushMaps.ce gvp (upsS gvp). Definition gvq i := lkS gvp gvs i.
Definition gvA i := sidf gvp (upsS gvp) gvs (lcS gvp gvs) (lkS gvp gvs) i. Definition gvN := nicef gvp (upsS gvp) gvs (lcS gvp gvs) (lkS gvp gvs).
Definition gvc := post_ gvG gvn.
Definition yl_ i := lgS gvp i.
Definition gvt : Tm name := let u := mpv 0 1 4 in let l := mpv 0 2 5 in
  calc [(0, true, assoc u (yl_ 0) gvn); (1, true, pre_ u (gvq 0)); (0, true, gvc); (3, true, assoc l (yl_ 1) gvn); (4, true, pre_ l (gvq 1))]
  [(0, 2, gvA 0, (fun g s => path (g 0) [g 1]), rfl2 (gvA 0)); (3, 5, gvA 1, (fun g s => path (g 3) [g 4]), rfl2 (gvA 1)); (2, 5, gvN, (fun g s => path (turn (s 0)) [g 2; s 1]), cvp gvc (gvA 0) (gvA 1)); (2, 5, gcc, (fun g s => s 2), csy gvN gcc (lkcS gvp gvs))]
  (fun g s => g 2) (fun g s => path (g 0) [g 1; s 3; turn (g 4); turn (g 3)]).
Definition gvR := path (assoc (mpv 0 1 4) (yl_ 0) gvn) [pre_ (mpv 0 1 4) (gvq 0); gcc; turn (pre_ (mpv 0 2 5) (gvq 1)); turn (assoc (mpv 0 2 5) (yl_ 1) gvn)].

Lemma LA_ok : ok_ctx name T (ctx_of LAl). Proof. apply closed_sound. vmc. Qed.
Theorem zpf_ok : ok_tm name T (ctx_of LAl) zpf (eqt_ zL zR). Proof. apply ctm_sound. vmc. Qed.
Lemma LB_ok : ok_ctx name T (ctx_of LBl). Proof. apply closed_sound. vmc. Qed.
Theorem ypB_ok : ok_tm name T (ctx_of LBl) ypB (eqt_ zb6 yRB). Proof. apply ctm_sound. vmc. Qed.
Theorem ypC_ok : ok_tm name T (ctx_of LBl) ypC (eqt_ zc6 yRC). Proof. apply ctm_sound. vmc. Qed.
Lemma yqA_ok : ok_tm name T (ctx_of LBl) (pf yqA) (eq_ty yqA). Proof. apply ctm_sound. vmc. Qed.
Lemma yfC_ok : ok_tm name T (ctx_of LBl) (pf yfC) (eq_ty yfC). Proof. apply ctm_sound. vmc. Qed.
Lemma GV_ok : ok_ctx name T GV. Proof. apply closed_sound. vmc. Qed.
Lemma gvq_ok : ok_tm name T GV (pf (gvq 0)) (eq_ty (gvq 0)) * ok_tm name T GV (pf (gvq 1)) (eq_ty (gvq 1)). Proof. split; apply ctm_sound; vmc. Qed.
Theorem gvt_ok : ok_tm name T GV gvt (eqt_ gvc gvR). Proof. apply ctm_sound. vmc. Qed.
Print Assumptions zpf_ok. Print Assumptions ypB_ok. Print Assumptions ypC_ok. Print Assumptions gvt_ok.
