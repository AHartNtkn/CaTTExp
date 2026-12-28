(* The same for a pullback of a pullback, and when two maps between such are inverse.

   Let P = ι*E for p : E → S and ι : B → S, and U = j*P for j : A → B. Two maps f, g : W → U are equal when their
   composites to E and to A are, by cells that agree over S ([same_over_base]). So a map h : U → V over E and A, where
   V also has maps to E and A over S, has h ; h′ ≡ 1 for every h′ : V → U over E and A ([round_trip]). *)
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
From CaTTExp Require Import Core.PullUnit Core.PieceMaps Core.CanOverBase Core.PointIsLift.
(* 0 W, 1 U, 2 P, 3 E, 4 S, 5 B, 6 A; 7 f, 8 g : W → U, 9 up : U → P, 10 e_B, 11 p, 12 p_B, 13 ι, 14 dn, 15 j, 16 e_B ; p ≡ p_B ; ι, 17 up ; p_B ≡ dn ; j, 18 f ; (up ; e_B) ≡ g ; (up ; e_B), 19 f ; dn ≡ g ; dn, 20 the condition over S *)
Definition wf := mpv 0 1 7. Definition wg := mpv 0 1 8. Definition wup := mpv 1 2 9. Definition weB := mpv 2 3 10. Definition wp := mpv 3 4 11. Definition wpB := mpv 2 5 12. Definition wio := mpv 5 4 13. Definition wdn := mpv 1 6 14. Definition wj := mpv 6 5 15.
Definition wcl a b (x y : map_ (K := name)) n : eq_ (K := name) := eqn a b (tm x) (tm y) (v n).
Definition waB := wcl (v 2) (v 4) (cmp weB wp) (cmp wpB wio) 16. Definition wcU := wcl (v 1) (v 5) (cmp wup wpB) (cmp wdn wj) 17.
Definition wdu := wcl (v 0) (v 3) (cmp wf (cmp wup weB)) (cmp wg (cmp wup weB)) 18. Definition wdd := wcl (v 0) (v 6) (cmp wf wdn) (cmp wg wdn) 19.
Definition wcu := (path (assoc wup weB wp) [(pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)]).
Definition wce (h : map_ (K := name)) := path (assoc h (cmp wup weB) wp) [pre_ h wcu; turn (assoc h wdn (cmp wj wio))].
Definition wcd := path (post_ wdu wp) [assoc wg (cmp wup weB) wp; pre_ wg wcu; turn (assoc wg wdn (cmp wj wio)); turn (post_ wdd (cmp wj wio))].
Definition ABl : list (Ty name) := [star; star; star; star; star; star; star; ob 0 1; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 2 5; ob 5 4; ob 1 6; ob 6 5; eq_ty waB; eq_ty wcU; eq_ty wdu; eq_ty wdd; eqt_ (wce wf) wcd].
Definition wd1 := (path (assoc wf wup weB) [wdu; (turn (assoc wg wup weB))]). Definition wd2 := (path (assoc wf wup wpB) [(pre_ wf wcU); (turn (assoc wf wdn wj)); (post_ wdd wj); (assoc wg wdn wj); (turn (pre_ wg wcU)); (turn (assoc wg wup wpB))]).
Definition pentC (a b c d : map_ (K := name)) : Tm name := let A := mpv 0 1 5 in let B := mpv 1 2 6 in let C := mpv 2 3 7 in let D := mpv 3 4 8 in let l := assoc (cmp A B) C D in let r := path (post_ (assoc A B C) D) [assoc A (cmp B C) D; pre_ A (assoc B C D); turn (assoc A B (cmp C D))] in
  under [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4] (eq_ty l) (pf l) (pf r) [dom a; cod_ a; cod_ b; cod_ c; cod_ d; tm a; tm b; tm c; tm d].
Definition wk1 : Tm name := calc [(0, true, (post_ (assoc wf wup weB) wp)); (1, true, (assoc wf (cmp wup weB) wp)); (2, true, (pre_ wf (assoc wup weB wp))); (3, true, (pre_ wf (pre_ wup waB))); (4, false, (pre_ wf (assoc wup wpB wio))); (5, true, (pre_ wf (post_ wcU wio))); (6, true, (pre_ wf (assoc wdn wj wio))); (7, false, (assoc wf wdn (cmp wj wio))); (8, true, (post_ wdd (cmp wj wio))); (9, true, (assoc wg wdn (cmp wj wio))); (10, false, (pre_ wg (assoc wdn wj wio))); (11, false, (pre_ wg (post_ wcU wio))); (12, true, (pre_ wg (assoc wup wpB wio))); (13, false, (pre_ wg (pre_ wup waB))); (14, false, (pre_ wg (assoc wup weB wp))); (15, false, (assoc wg (cmp wup weB) wp)); (16, false, (post_ (assoc wg wup weB) wp)); (3, false, (assoc wf wup (cmp weB wp))); (4, false, (assoc wf wup (cmp wpB wio))); (5, false, (assoc wf (cmp wup wpB) wio)); (20, false, (post_ (assoc wf wup wpB) wio)); (6, false, (assoc wf (cmp wdn wj) wio)); (22, false, (post_ (assoc wf wdn wj) wio)); (14, false, (assoc wg wup (cmp weB wp))); (13, false, (assoc wg wup (cmp wpB wio))); (12, false, (assoc wg (cmp wup wpB) wio)); (26, false, (post_ (assoc wg wup wpB) wio)); (11, false, (assoc wg (cmp wdn wj) wio)); (28, false, (post_ (assoc wg wdn wj) wio))]
  [(0, 18, (assoc (cmp wf wup) weB wp), (fun g s => path (g 0) [g 1; g 2; turn (g 17)]), pentC wf wup weB wp);
   (18, 19, (pre_ (cmp wf wup) waB), (fun g s => path (g 17) [g 3; turn (g 18)]), prpr true wf wup waB);
   (21, 19, (assoc (cmp wf wup) wpB wio), (fun g s => path (g 20) [g 19; g 4; turn (g 18)]), pentC wf wup wpB wio);
   (20, 22, (post_ (pre_ wf wcU) wio), (fun g s => path (g 19) [g 5; turn (g 21)]), popre wf wcU wio);
   (23, 8, (assoc (cmp wf wdn) wj wio), (fun g s => path (g 22) [g 21; g 6; turn (g 7)]), pentC wf wdn wj wio);
   (4, 5, (pre_ wf (turn (assoc wup wpB wio))), (fun g s => turn (g 4)), preT wf (assoc wup wpB wio));
   (2, 7, (pre_ wf (path (assoc wup weB wp) [(pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)])), (fun g s => path (g 2) [g 3; s 5; g 5; g 6]), preN wf [(assoc wup weB wp); (pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)]);
   (17, 24, (assoc (cmp wg wup) weB wp), (fun g s => path (g 16) [g 15; g 14; turn (g 23)]), pentC wg wup weB wp);
   (24, 25, (pre_ (cmp wg wup) waB), (fun g s => path (g 23) [g 13; turn (g 24)]), prpr true wg wup waB);
   (27, 25, (assoc (cmp wg wup) wpB wio), (fun g s => path (g 26) [g 25; g 12; turn (g 24)]), pentC wg wup wpB wio);
   (26, 28, (post_ (pre_ wg wcU) wio), (fun g s => path (g 25) [g 11; turn (g 27)]), popre wg wcU wio);
   (29, 9, (assoc (cmp wg wdn) wj wio), (fun g s => path (g 28) [g 27; g 10; turn (g 9)]), pentC wg wdn wj wio);
   (13, 12, (pre_ wg (turn (assoc wup wpB wio))), (fun g s => turn (g 12)), preT wg (assoc wup wpB wio));
   (15, 10, (pre_ wg (path (assoc wup weB wp) [(pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)])), (fun g s => path (g 14) [g 13; s 12; g 11; g 10]), preN wg [(assoc wup weB wp); (pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)]);
   (1, 8, (path (assoc wf (cmp wup weB) wp) [(pre_ wf (path (assoc wup weB wp) [(pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)])); (turn (assoc wf wdn (cmp wj wio)))]), (fun g s => path (g 1) [s 6; turn (g 7)]), rfl2 (path (assoc wf (cmp wup weB) wp) [(pre_ wf (path (assoc wup weB wp) [(pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)])); (turn (assoc wf wdn (cmp wj wio)))]));
   (1, 16, (post_ wdu wp), (fun g s => path (s 14) [g 8; g 9; turn (s 13); turn (g 15)]), mv5 (post_ wdu wp) (assoc wg (cmp wup weB) wp) (pre_ wg (path (assoc wup weB wp) [(pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)])) (assoc wg wdn (cmp wj wio)) (post_ wdd (cmp wj wio)) (path (assoc wf (cmp wup weB) wp) [(pre_ wf (path (assoc wup weB wp) [(pre_ wup waB); (turn (assoc wup wpB wio)); (post_ wcU wio); (assoc wdn wj wio)])); (turn (assoc wf wdn (cmp wj wio)))]) (v 20));
   (16, 17, (post_ (turn (assoc wg wup weB)) wp), (fun g s => turn (g 16)), pstT (assoc wg wup weB) wp);
   (0, 17, (post_ (path (assoc wf wup weB) [wdu; (turn (assoc wg wup weB))]) wp), (fun g s => path (g 0) [s 15; s 16]), postN [(assoc wf wup weB); wdu; (turn (assoc wg wup weB))] wp);
   (23, 29, (post_ (post_ wdd wj) wio), (fun g s => path (s 4) [g 8; turn (s 11)]), popo wdd wj wio);
   (22, 23, (post_ (turn (assoc wf wdn wj)) wio), (fun g s => turn (g 22)), pstT (assoc wf wdn wj) wio);
   (28, 26, (post_ (turn (pre_ wg wcU)) wio), (fun g s => turn (s 10)), pstT (pre_ wg wcU) wio);
   (26, 27, (post_ (turn (assoc wg wup wpB)) wio), (fun g s => turn (g 26)), pstT (assoc wg wup wpB) wio);
   (21, 27, (post_ (path (assoc wf wup wpB) [(pre_ wf wcU); (turn (assoc wf wdn wj)); (post_ wdd wj); (assoc wg wdn wj); (turn (pre_ wg wcU)); (turn (assoc wg wup wpB))]) wio), (fun g s => path (g 20) [s 3; s 19; s 18; g 28; s 20; s 21]), postN [(assoc wf wup wpB); (pre_ wf wcU); (turn (assoc wf wdn wj)); (post_ wdd wj); (assoc wg wdn wj); (turn (pre_ wg wcU)); (turn (assoc wg wup wpB))] wio)]
  (fun g s => path (s 0) [s 1; turn (s 2)]) (fun g s => path (s 17) [s 7; s 8; turn (s 9); turn (s 22)]).
Definition wc1L := (path (assoc (cmp wf wup) weB wp) [(pre_ (cmp wf wup) waB); (turn (assoc (cmp wf wup) wpB wio))]). Definition wc1R := path (post_ wd1 wp) [assoc (cmp wg wup) weB wp; pre_ (cmp wg wup) waB; turn (assoc (cmp wg wup) wpB wio); turn (post_ wd2 wio)].
(* 21 f ; up ≡ g ; up, 22 its composite with p_B *)
Definition wgm := wcl (v 0) (v 2) (cmp wf wup) (cmp wg wup) 21.
Definition AB2l := ABl ++ [eq_ty wgm; eqv (eq_ty (post_ wgm wpB)) (pf (post_ wgm wpB)) (pf wd2)].
Definition wk2 : Tm name := calc [(0, true, (assoc wf wup wpB)); (1, true, (pre_ wf wcU)); (2, false, (assoc wf wdn wj)); (3, true, (post_ wdd wj)); (4, true, (assoc wg wdn wj)); (5, false, (pre_ wg wcU)); (6, false, (assoc wg wup wpB))]
  [(0, 7, (post_ wgm wpB), (fun g s => path (g 0) [g 1; turn (g 2); g 3; g 4; turn (g 5); turn (g 6)]), (v 22))]
  (fun g s => path (g 0) [g 1; turn (g 2)]) (fun g s => path (s 0) [g 6; g 5; turn (g 4); turn (g 3)]).
Definition wc2L := (path (assoc wf wup wpB) [(pre_ wf wcU); (turn (assoc wf wdn wj))]). Definition wc2R := path (post_ wgm wpB) [assoc wg wup wpB; pre_ wg wcU; turn (assoc wg wdn wj); turn (post_ wdd wj)].
(* over E, S, p, B, ι, A, j: 0 E, 1 S, 2 p, 3 B, 4 ι : B → S, 5 A, 6 j : A → B; P = ι*E, U = j*P; 7 W, 8 f, 9 g : W → U, 10 on E, 11 on A, 12 over S; 13 the cell f ; up ≡ g ; up, 14 its composite with p_B *)
Definition dP := Uo 5 PS (Row 0 5). Definition dgP k := gn 5 PS (Row 0 5) k.
Definition dps := [dP; v 3; dgP 7; v 5; v 6]. Definition dU := Uo 5 PS dps. Definition dgU k := gn 5 PS dps k.
Definition dab := [v 7; dU; dP; v 0; v 1; v 3; v 5; v 8; v 9; dgU 6; dgP 6; v 2; dgP 7; v 4; dgU 7; v 6; dgP 8; dgU 8; v 10; v 11; v 12].
Definition dw (e : eq_ (K := name)) := LoopOverCover.esb e dab.
Definition DPl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star; ob 5 3; star; hom (v 7) dU; hom (v 7) dU] ++ map (fun i => typ (ctx_of ABl) i dab) [18; 19; 20].
Definition DP := ctx_of DPl.
Definition ds1 := Row 0 5 ++ [v 7; tm (cmp (mp (v 7) dU (v 8)) (mp dU dP (dgU 6))); tm (cmp (mp (v 7) dU (v 9)) (mp dU dP (dgU 6))); pf (dw wd1); pf (dw wd2); sub_ wk1 dab].
Definition dab2 := dab ++ [v 13; v 14].
Definition DQl := DPl ++ map (fun i => typ (ctx_of AB2l) i dab2) [21; 22]. Definition DQ := ctx_of DQl.
Definition ds2 := dps ++ [v 7; v 8; v 9; v 13; v 11; sub_ wk2 dab2].
Lemma AB_ok : ok_ctx name T (ctx_of ABl). Proof. apply closed_sound. vmc. Qed.
Lemma AB2_ok : ok_ctx name T (ctx_of AB2l). Proof. apply closed_sound. vmc. Qed.
Lemma wk1_ok : ok_tm name T (ctx_of ABl) wk1 (eqt_ wc1L wc1R). Proof. apply ctm_sound. vmc. Qed.
Lemma wk2_ok : ok_tm name T (ctx_of AB2l) wk2 (eqt_ wc2L wc2R). Proof. apply ctm_sound. vmc. Qed.
Theorem DP_ok : ok_ctx name T DP. Proof. apply closed_sound. vmc. Qed.
Lemma DQ_ok : ok_ctx name T DQ. Proof. apply closed_sound. vmc. Qed.
Lemma dab_ok : ok_sub name T DP (list_sub dab) (ctx_of ABl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma dab2_ok : ok_sub name T DQ (list_sub dab2) (ctx_of AB2l). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma ds1_10 : ok_tm name T DP (sub_ wk1 dab) (typ S0 10 ds1). Proof. refine (put _ _ _ _ _ _ AB_ok dab_ok wk1_ok _). vm_compute. reflexivity. Qed.
Lemma ds1_ok : ok_sub name T DP (list_sub ds1) S0. Proof. apply (args_known _ _ [10]); [vmc|exact (ds1_10, tt)]. Qed.
Lemma ds2_10 : ok_tm name T DQ (sub_ wk2 dab2) (typ S0 10 ds2). Proof. refine (put _ _ _ _ _ _ AB2_ok dab2_ok wk2_ok _). vm_compute. reflexivity. Qed.
Lemma ds2_ok : ok_sub name T DQ (list_sub ds2) S0. Proof. apply (args_known _ _ [10]); [vmc|exact (ds2_10, tt)]. Qed.
Lemma puts G D l t A B : ok_ctx name T D -> ok_sub name T G (list_sub l) D -> ok_tm name T D t A -> subst_ty A (list_sub l) = B -> ok_tm name T G (sub_ t l) B.
Proof. intros w s d <-. exact (Kernel.kernel_subst _ _ D G _ _ _ w s d). Qed.
(* the cells of Core/PointIsLift.v are large terms, so this is done for any terms c, q of their types *)
Section Fill.
Variables c q : Tm name.
Hypotheses (dc : ok_tm name T S0 c (eqv (hom (v 5) jP) (v 6) (v 7))) (dq : ok_tm name T S0 q (eqt_ (post_ (eqn (v 5) jP (v 6) (v 7) c) jdn) mdd)).
Definition dqa := Row 0 13 ++ [sub_ c ds1; sub_ q ds1].
Definition d2x := sub_ (sub_ c ds2) dqa.
Lemma dqa_ok : ok_sub name T DP (list_sub dqa) DQ.
Proof. apply (args_known _ _ [13; 14]); [vmc|]. split; [|split; [|exact tt]].
  - refine (puts _ S0 _ _ _ _ S0_ok ds1_ok dc _). vm_compute. reflexivity.
  - refine (puts _ S0 _ _ _ _ S0_ok ds1_ok dq _). vm_compute. reflexivity. Qed.
Lemma d2x_ok : ok_tm name T DP d2x (eqv (hom (v 7) dU) (v 8) (v 9)).
Proof. refine (puts _ DQ _ _ _ _ DQ_ok dqa_ok (puts _ S0 _ _ _ _ S0_ok ds2_ok dc eq_refl) _). vm_compute. reflexivity. Qed.
End Fill.
Definition d2 := d2x (pf mth0) mdn0.
Theorem same_over_base : ok_tm name T DP d2 (eqv (hom (v 7) dU) (v 8) (v 9)). Proof. exact (d2x_ok _ _ (fst (fst same_components)) (snd same_components)). Qed.
(* 0 U, 1 V, 2 E, 3 S, 4 A; 5 u, 6 d on U, 7 v, 8 d′ on V, 9 p, 10 s, 11 s' : A → S, 12 s ≡ s', 13 s' ≡ s, 14 u ; p ≡ d ; s, 15 v ; p ≡ d' ; s', 16 h : U → V, 17 h' : V → U *)
Definition k1_ := mp (v 0) (v 0) (unit_ star (v 0)). Definition ku := mpv 0 2 5. Definition kd := mpv 0 4 6. Definition kv := mpv 1 2 7. Definition kd' := mpv 1 4 8. Definition kp := mpv 2 3 9. Definition ks := mpv 4 3 10. Definition ks' := mpv 4 3 11. Definition kh := mpv 0 1 16. Definition kh' := mpv 1 0 17.
Definition kcs : eq_ (K := name) := eqn (v 4) (v 3) (v 10) (v 11) (v 12). Definition kcs' : eq_ (K := name) := eqn (v 4) (v 3) (v 11) (v 10) (v 13).
Definition kcu : eq_ (K := name) := eqn (v 0) (v 3) (tm (cmp ku kp)) (tm (cmp kd ks)) (v 14). Definition kcv : eq_ (K := name) := eqn (v 1) (v 3) (tm (cmp kv kp)) (tm (cmp kd' ks')) (v 15).
(* 18 u ≡ h ; v, 19 d ≡ h ; d′, 20 v ≡ h′ ; u, 21 d′ ≡ h′ ; d, 22 23 the conditions over S, 24 *)
Definition kH1 : eq_ (K := name) := eqn (v 0) (v 2) (v 5) (tm (cmp kh kv)) (v 18). Definition kH2 : eq_ (K := name) := eqn (v 0) (v 4) (v 6) (tm (cmp kh kd')) (v 19).
Definition kG1 : eq_ (K := name) := eqn (v 1) (v 2) (v 7) (tm (cmp kh' ku)) (v 20). Definition kG2 : eq_ (K := name) := eqn (v 1) (v 4) (v 8) (tm (cmp kh' kd)) (v 21).
Definition kc1 := path (post_ kH1 kp) [assoc kh kv kp; pre_ kh kcv; turn (assoc kh kd' ks'); turn (post_ kH2 ks')].
Definition kc2 := path (post_ kG1 kp) [assoc kh' ku kp; pre_ kh' kcu; turn (assoc kh' kd ks); turn (post_ kG2 ks)].
Definition CCl : list (Ty name) := [star; star; star; star; star; ob 0 2; ob 0 4; ob 1 2; ob 1 4; ob 2 3; ob 4 3; ob 4 3; eq_ty kcs; eq_ty kcs'; eq_ty kcu; eq_ty kcv; ob 0 1; ob 1 0; eq_ty kH1; eq_ty kH2; eq_ty kG1; eq_ty kG2;
  eqt_ (path kcu [pre_ kd kcs]) kc1; eqt_ (path kcv [pre_ kd' kcs']) kc2; eqt_ kcs' (turn kcs)].
Definition tr1 (a b : map_ (K := name)) : Tm name := let A := mpv 0 1 3 in let B := mpv 1 2 4 in let i := mp (v 0) (v 0) (unit_ star (v 0)) in let l := assoc i A B in let r := path (post_ (one_l A) B) [turn (one_l (cmp A B))] in
  under [star; star; star; ob 0 1; ob 1 2] (eq_ty l) (pf l) (pf r) [dom a; cod_ a; cod_ b; tm a; tm b].
Definition nat1 (e : eq_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in let i := mp (v 0) (v 0) (unit_ star (v 0)) in let l := pre_ i E0 in let r := path (one_l (mpv 0 1 2)) [E0; turn (one_l (mpv 0 1 3))] in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (eq_ty l) (pf l) (pf r) [from e; to e; lhs e; rhs e; pf e].
Definition kdu := (path (one_l ku) [kH1; (pre_ kh kG1); (turn (assoc kh kh' ku))]). Definition kdd := (path (one_l kd) [kH2; (pre_ kh kG2); (turn (assoc kh kh' kd))]).
Definition kpf : Tm name := calc [(0, true, (post_ (one_l ku) kp)); (1, true, kcu); (2, false, (post_ (one_l kd) ks)); (1, false, (one_l (cmp ku kp))); (2, false, (one_l (cmp kd ks))); (2, true, (pre_ kd kcs)); (6, true, (post_ kH2 ks')); (7, true, (assoc kh kd' ks')); (8, false, (pre_ kh kcv)); (9, false, (assoc kh kv kp)); (8, false, (pre_ kh (pre_ kd' kcs))); (11, false, (assoc kh kd' ks)); (11, true, (pre_ kh (post_ kG2 ks))); (13, true, (pre_ kh (assoc kh' kd ks))); (14, false, (pre_ kh (pre_ kh' kcu))); (15, false, (pre_ kh (assoc kh' ku kp))); (16, false, (assoc kh (cmp kh' ku) kp)); (17, false, (post_ (assoc kh kh' ku) kp)); (15, false, (assoc kh kh' (cmp ku kp))); (14, false, (assoc kh kh' (cmp kd ks))); (13, false, (assoc kh (cmp kh' kd) ks)); (21, false, (post_ (assoc kh kh' kd) ks))]
  [(0, 4, (assoc k1_ ku kp), (fun g s => path (g 0) [turn (g 3)]), tr1 ku kp);
   (3, 5, (assoc k1_ kd ks), (fun g s => path (g 2) [turn (g 4)]), tr1 kd ks);
   (4, 5, (pre_ k1_ kcu), (fun g s => path (g 3) [g 1; turn (g 4)]), nat1 kcu);
   (1, 6, (path kcu [(pre_ kd kcs)]), (fun g s => path (g 1) [g 5]), rfl2 (path kcu [(pre_ kd kcs)]));
   (1, 10, (post_ kH1 kp), (fun g s => path (s 3) [g 6; g 7; turn (g 8); turn (g 9)]), mv5 (post_ kH1 kp) (assoc kh kv kp) (pre_ kh kcv) (assoc kh kd' ks') (post_ kH2 ks') (path kcu [(pre_ kd kcs)]) (v 22));
   (12, 7, (pre_ (cmp kh kd') kcs), (fun g s => path (g 11) [g 10; turn (g 7)]), prpr true kh kd' kcs);
   (2, 12, (post_ kH2 ks), (fun g s => path (g 5) [g 6; turn (s 5)]), inter' kH2 kcs);
   (8, 11, (pre_ kh (turn (pre_ kd' kcs))), (fun g s => turn (g 10)), preT kh (pre_ kd' kcs));
   (8, 11, (pre_ kh (pre_ kd' (turn kcs))), (fun g s => s 7), pr2 kh (pre_ kd' (turn kcs)) (turn (pre_ kd' kcs)) (preT kd' kcs));
   (8, 11, (pre_ kh (pre_ kd' kcs')), (fun g s => s 8), pr2 kh (pre_ kd' kcs') (pre_ kd' (turn kcs)) (pr2 kd' kcs' (turn kcs) (v 24)));
   (9, 11, (pre_ kh (path kcv [(pre_ kd' kcs')])), (fun g s => path (g 8) [s 9]), preN kh [kcv; (pre_ kd' kcs')]);
   (14, 15, (pre_ kh (turn (pre_ kh' kcu))), (fun g s => turn (g 14)), preT kh (pre_ kh' kcu));
   (15, 16, (pre_ kh (turn (assoc kh' ku kp))), (fun g s => turn (g 15)), preT kh (assoc kh' ku kp));
   (9, 16, (pre_ kh (path (path kcv [(pre_ kd' kcs')]) [(post_ kG2 ks); (assoc kh' kd ks); (turn (pre_ kh' kcu)); (turn (assoc kh' ku kp))])), (fun g s => path (s 10) [g 12; g 13; s 11; s 12]), preN kh [(path kcv [(pre_ kd' kcs')]); (post_ kG2 ks); (assoc kh' kd ks); (turn (pre_ kh' kcu)); (turn (assoc kh' ku kp))]);
   (9, 16, (pre_ kh (post_ kG1 kp)), (fun g s => s 13), pr2 kh (post_ kG1 kp) (path (path kcv [(pre_ kd' kcs')]) [(post_ kG2 ks); (assoc kh' kd ks); (turn (pre_ kh' kcu)); (turn (assoc kh' ku kp))]) (mv5 (post_ kG1 kp) (assoc kh' ku kp) (pre_ kh' kcu) (assoc kh' kd ks) (post_ kG2 ks) (path kcv [(pre_ kd' kcs')]) (v 23)));
   (10, 17, (post_ (pre_ kh kG1) kp), (fun g s => path (g 9) [s 14; turn (g 16)]), popre kh kG1 kp);
   (12, 21, (post_ (pre_ kh kG2) ks), (fun g s => path (g 11) [g 12; turn (g 20)]), popre kh kG2 ks);
   (17, 18, (post_ (turn (assoc kh kh' ku)) kp), (fun g s => turn (g 17)), pstT (assoc kh kh' ku) kp);
   (0, 18, (post_ (path (one_l ku) [kH1; (pre_ kh kG1); (turn (assoc kh kh' ku))]) kp), (fun g s => path (g 0) [s 4; s 15; s 17]), postN [(one_l ku); kH1; (pre_ kh kG1); (turn (assoc kh kh' ku))] kp);
   (21, 22, (post_ (turn (assoc kh kh' kd)) ks), (fun g s => turn (g 21)), pstT (assoc kh kh' kd) ks);
   (3, 22, (post_ (path (one_l kd) [kH2; (pre_ kh kG2); (turn (assoc kh kh' kd))]) ks), (fun g s => path (g 2) [s 6; s 16; s 19]), postN [(one_l kd); kH2; (pre_ kh kG2); (turn (assoc kh kh' kd))] ks);
   (18, 19, (assoc (cmp kh kh') ku kp), (fun g s => path (g 17) [g 16; g 15; turn (g 18)]), pentC kh kh' ku kp);
   (22, 20, (assoc (cmp kh kh') kd ks), (fun g s => path (g 21) [g 20; g 13; turn (g 19)]), pentC kh kh' kd ks);
   (19, 20, (pre_ (cmp kh kh') kcu), (fun g s => path (g 18) [g 14; turn (g 19)]), prpr true kh kh' kcu)]
  (fun g s => path (s 0) [s 2; turn (s 1)]) (fun g s => path (s 18) [s 21; s 23; turn (s 22); turn (s 20)]).
Definition kL := path (assoc k1_ ku kp) [pre_ k1_ kcu; turn (assoc k1_ kd ks)].
Definition kw := cmp kh kh'. Definition kR := path (post_ kdu kp) [assoc kw ku kp; pre_ kw kcu; turn (assoc kw kd ks); turn (post_ kdd ks)].
(* 0-6 as before; 7 V, 8 v : V → E, 9 d′ : V → A, 10 s′ : A → S, 11 j ; ι ≡ s′, 12 s′ ≡ j ; ι, 13 v ; p ≡ d′ ; s′, 14 h : U → V, 15 h′ : V → U, 16-22 as 18-24 above *)
Definition tkk := [dU; v 7; v 0; v 1; v 5; tm (cmp (mp dU dP (dgU 6)) (mp dP (v 0) (dgP 6))); dgU 7; v 8; v 9; v 2; tm (cmp (mpv 5 3 6) (mpv 3 1 4)); v 10; v 11; v 12; pf (dw wcu); v 13; v 14; v 15; v 16; v 17; v 18; v 19; v 20; v 21; v 22].
Definition RTl : list (Ty name) := firstn 7 DPl ++ [star; ob 7 0; ob 7 5; ob 5 1] ++ map (fun i => typ (ctx_of CCl) i tkk) [12; 13; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24]. Definition RT := ctx_of RTl.
Definition tdp := Row 0 7 ++ [dU; unit_ star dU; tm (cmp (mp dU (v 7) (v 14)) (mp (v 7) dU (v 15))); sub_ (pf kdu) tkk; sub_ (pf kdd) tkk; sub_ kpf tkk].
Lemma CC_ok : ok_ctx name T (ctx_of CCl). Proof. apply closed_sound. vmc. Qed.
Lemma kpf_ok : ok_tm name T (ctx_of CCl) kpf (eqt_ kL kR). Proof. apply ctm_sound. vmc. Qed.
Theorem RT_ok : ok_ctx name T RT. Proof. apply closed_sound. vmc. Qed.
Lemma tkk_ok : ok_sub name T RT (list_sub tkk) (ctx_of CCl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma tdp12 : ok_tm name T RT (sub_ kpf tkk) (typ DP 12 tdp). Proof. refine (put _ _ _ _ _ _ CC_ok tkk_ok kpf_ok _). vm_compute. reflexivity. Qed.
Lemma tdp_ok : ok_sub name T RT (list_sub tdp) DP. Proof. apply (args_known _ _ [12]); [vmc|exact (tdp12, tt)]. Qed.
Definition rt_ := sub_ d2 tdp.
Theorem round_trip : ok_tm name T RT rt_ (eqv (hom dU dU) (unit_ star dU) (tm (cmp (mp dU (v 7) (v 14)) (mp (v 7) dU (v 15))))).
Proof. refine (puts _ DP _ _ _ _ DP_ok tdp_ok same_over_base _). vm_compute. reflexivity. Qed.
Print Assumptions same_over_base. Print Assumptions round_trip.
