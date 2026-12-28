(* The comparison of the two restrictions over A is invertible.

   Let p : E → S with S = B ⊔_A C, or any square j ; ι_B ≡ k ; ι_C. The map h : j*ι_B*E → k*ι_C*E of
   Core/RestrictedCan.v and the same map with B and C exchanged are inverse to each other
   ([comparison_round], [comparison_back]).

   Proof. h is over E and over A, by cells that agree over S ([qpf_ok], from the conditions of the two lifts), and so is the
   other map. So Core/DoublePull.v applies. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover Core.UsualForms.
From CaTTExp Require Import Core.PullUnit Core.PieceMaps Core.CanOverBase Core.RestrictedCan Core.PointIsLift Core.DoublePull.
(* 0 U, 1 E_B, 2 E_C, 3 E, 4 S, 5 B, 6 C, 7 A, 8 V; 9 up, 10 e_B, 11 p, 12 p_B, 13 ι_B, 14 dn, 15 j, 16 k, 17 ι_C, 18 e_C, 19 p_C, 20 t : U → E_C, 21 up : V → E_C, 22 dn : V → A, 23 h : U → V; 24-32 the cells, 33 34 the conditions of the two lifts *)
Definition qup := mpv 0 1 9. Definition qeB := mpv 1 3 10. Definition qp := mpv 3 4 11. Definition qpB := mpv 1 5 12. Definition qiB := mpv 5 4 13. Definition qdn := mpv 0 7 14. Definition qj := mpv 7 5 15. Definition qk := mpv 7 6 16. Definition qiC := mpv 6 4 17.
Definition qeC := mpv 2 3 18. Definition qpC := mpv 2 6 19. Definition qt := mpv 0 2 20. Definition qur := mpv 8 2 21. Definition qdr := mpv 8 7 22. Definition qh := mpv 0 8 23.
Definition qe (f g : map_ (K := name)) n : eq_ (K := name) := eqn (dom f) (cod_ f) (tm f) (tm g) (v n).
Definition qaB := qe (cmp qeB qp) (cmp qpB qiB) 24. Definition qaC := qe (cmp qeC qp) (cmp qpC qiC) 25. Definition qcU := qe (cmp qup qpB) (cmp qdn qj) 26. Definition qcS := qe (cmp qj qiB) (cmp qk qiC) 27. Definition qcV := qe (cmp qur qpC) (cmp qdr qk) 28.
Definition qa1 := qe (cmp qup qeB) (cmp qt qeC) 29. Definition qa1' := qe (cmp qdn qk) (cmp qt qpC) 30. Definition qa2 := qe qt (cmp qh qur) 31. Definition qa3 := qe qdn (cmp qh qdr) 32.
Definition qsU := (path (assoc qup qeB qp) [(pre_ qup qaB); (turn (assoc qup qpB qiB)); (post_ qcU qiB); (assoc qdn qj qiB)]). Definition qsV := (path (assoc qur qeC qp) [(pre_ qur qaC); (turn (assoc qur qpC qiC)); (post_ qcV qiC); (assoc qdr qk qiC)]).
Definition qH1 := (path qa1 [(post_ qa2 qeC); (assoc qh qur qeC)]).
Definition KBl : list (Ty name) := [star; star; star; star; star; star; star; star; star; ob 0 1; ob 1 3; ob 3 4; ob 1 5; ob 5 4; ob 0 7; ob 7 5; ob 7 6; ob 6 4; ob 2 3; ob 2 6; ob 0 2; ob 8 2; ob 8 7; ob 0 8; eq_ty qaB; eq_ty qaC; eq_ty qcU; eq_ty qcS; eq_ty qcV; eq_ty qa1; eq_ty qa1'; eq_ty qa2; eq_ty qa3;
  eqt_ (path (assoc qup qeB qp) [(pre_ qup qaB); (turn (assoc qup qpB qiB)); (post_ qcU qiB); (assoc qdn qj qiB); (pre_ qdn qcS); (turn (assoc qdn qk qiC))]) (path (post_ qa1 qp) [(assoc qt qeC qp); (pre_ qt qaC); (turn (assoc qt qpC qiC)); (turn (post_ qa1' qiC))]); eqt_ (turn qa1') (path (post_ qa2 qpC) [(assoc qh qur qpC); (pre_ qh qcV); (turn (assoc qh qdr qk)); (turn (post_ qa3 qk))])].
Definition qpf : Tm name := calc [(0, true, (assoc qup qeB qp)); (1, true, (pre_ qup qaB)); (2, false, (assoc qup qpB qiB)); (3, true, (post_ qcU qiB)); (4, true, (assoc qdn qj qiB)); (5, true, (pre_ qdn qcS)); (6, false, (assoc qdn qk qiC)); (6, true, (post_ qa3 (cmp qk qiC))); (8, true, (assoc qh qdr (cmp qk qiC))); (9, false, (pre_ qh (assoc qdr qk qiC))); (10, false, (pre_ qh (post_ qcV qiC))); (11, true, (pre_ qh (assoc qur qpC qiC))); (12, false, (pre_ qh (pre_ qur qaC))); (13, false, (pre_ qh (assoc qur qeC qp))); (14, false, (assoc qh (cmp qur qeC) qp)); (15, false, (post_ (assoc qh qur qeC) qp)); (7, true, (post_ qa1' qiC)); (17, true, (assoc qt qpC qiC)); (18, false, (pre_ qt qaC)); (19, false, (assoc qt qeC qp)); (13, false, (assoc qh qur (cmp qeC qp))); (12, false, (assoc qh qur (cmp qpC qiC))); (11, false, (assoc qh (cmp qur qpC) qiC)); (23, false, (post_ (assoc qh qur qpC) qiC)); (10, false, (assoc qh (cmp qdr qk) qiC)); (25, false, (post_ (assoc qh qdr qk) qiC))]
  [(0, 7, (path (assoc qup qeB qp) [(pre_ qup qaB); (turn (assoc qup qpB qiB)); (post_ qcU qiB); (assoc qdn qj qiB); (pre_ qdn qcS); (turn (assoc qdn qk qiC))]), (fun g s => path (g 0) [g 1; turn (g 2); g 3; g 4; g 5; turn (g 6)]), rfl2 (path (assoc qup qeB qp) [(pre_ qup qaB); (turn (assoc qup qpB qiB)); (post_ qcU qiB); (assoc qdn qj qiB); (pre_ qdn qcS); (turn (assoc qdn qk qiC))]));
   (0, 20, (post_ qa1 qp), (fun g s => path (s 0) [g 16; g 17; turn (g 18); turn (g 19)]), mv5 (post_ qa1 qp) (assoc qt qeC qp) (pre_ qt qaC) (assoc qt qpC qiC) (post_ qa1' qiC) (path (assoc qup qeB qp) [(pre_ qup qaB); (turn (assoc qup qpB qiB)); (post_ qcU qiB); (assoc qdn qj qiB); (pre_ qdn qcS); (turn (assoc qdn qk qiC))]) (v 33));
   (16, 21, (assoc (cmp qh qur) qeC qp), (fun g s => path (g 15) [g 14; g 13; turn (g 20)]), pentC qh qur qeC qp);
   (21, 22, (pre_ (cmp qh qur) qaC), (fun g s => path (g 20) [g 12; turn (g 21)]), prpr true qh qur qaC);
   (24, 22, (assoc (cmp qh qur) qpC qiC), (fun g s => path (g 23) [g 22; g 11; turn (g 21)]), pentC qh qur qpC qiC);
   (23, 25, (post_ (pre_ qh qcV) qiC), (fun g s => path (g 22) [g 10; turn (g 24)]), popre qh qcV qiC);
   (26, 8, (assoc (cmp qh qdr) qk qiC), (fun g s => path (g 25) [g 24; g 9; turn (g 8)]), pentC qh qdr qk qiC);
   (7, 26, (post_ (post_ qa3 qk) qiC), (fun g s => path (g 6) [g 7; turn (s 6)]), popo qa3 qk qiC);
   (17, 7, (post_ (turn qa1') qiC), (fun g s => turn (g 16)), pstT qa1' qiC);
   (25, 23, (post_ (turn (pre_ qh qcV)) qiC), (fun g s => turn (s 5)), pstT (pre_ qh qcV) qiC);
   (23, 24, (post_ (turn (assoc qh qur qpC)) qiC), (fun g s => turn (g 23)), pstT (assoc qh qur qpC) qiC);
   (17, 24, (post_ (path (turn qa1') [(post_ qa3 qk); (assoc qh qdr qk); (turn (pre_ qh qcV)); (turn (assoc qh qur qpC))]) qiC), (fun g s => path (s 8) [s 7; g 25; s 9; s 10]), postN [(turn qa1'); (post_ qa3 qk); (assoc qh qdr qk); (turn (pre_ qh qcV)); (turn (assoc qh qur qpC))] qiC);
   (17, 24, (post_ (post_ qa2 qpC) qiC), (fun g s => s 11), po2 (post_ qa2 qpC) (path (turn qa1') [(post_ qa3 qk); (assoc qh qdr qk); (turn (pre_ qh qcV)); (turn (assoc qh qur qpC))]) (mv5 (post_ qa2 qpC) (assoc qh qur qpC) (pre_ qh qcV) (assoc qh qdr qk) (post_ qa3 qk) (turn qa1') (v 34)) qiC);
   (18, 22, (post_ qa2 (cmp qpC qiC)), (fun g s => path (turn (g 17)) [s 12; s 4]), pas qa2 qpC qiC);
   (19, 21, (post_ qa2 (cmp qeC qp)), (fun g s => path (g 18) [s 13; turn (s 3)]), inter' qa2 qaC);
   (20, 16, (post_ (post_ qa2 qeC) qp), (fun g s => path (g 19) [s 14; turn (s 2)]), popo qa2 qeC qp);
   (0, 15, (post_ (path qa1 [(post_ qa2 qeC); (assoc qh qur qeC)]) qp), (fun g s => path (s 1) [s 15; g 15]), postN [qa1; (post_ qa2 qeC); (assoc qh qur qeC)] qp);
   (12, 11, (pre_ qh (turn (assoc qur qpC qiC))), (fun g s => turn (g 11)), preT qh (assoc qur qpC qiC));
   (14, 9, (pre_ qh (path (assoc qur qeC qp) [(pre_ qur qaC); (turn (assoc qur qpC qiC)); (post_ qcV qiC); (assoc qdr qk qiC)])), (fun g s => path (g 13) [g 12; s 17; g 10; g 9]), preN qh [(assoc qur qeC qp); (pre_ qur qaC); (turn (assoc qur qpC qiC)); (post_ qcV qiC); (assoc qdr qk qiC)])]
  (fun g s => path (g 0) [g 1; turn (g 2); g 3; g 4; g 5]) (fun g s => path (s 16) [g 14; s 18; turn (g 8); turn (g 7)]).
Definition qL := path qsU [pre_ qdn qcS]. Definition qR := path (post_ qH1 qp) [assoc qh (cmp qur qeC) qp; pre_ qh qsV; turn (assoc qh qdr (cmp qk qiC)); turn (post_ qa3 (cmp qk qiC))].
Lemma KB_ok : ok_ctx name T (ctx_of KBl). Proof. apply closed_sound. vmc. Qed.
Lemma qpf_ok : ok_tm name T (ctx_of KBl) qpf (eqt_ qL qR). Proof. apply ctm_sound. vmc. Qed.
(* over the context IC of Core/RestrictedCan.v *)
Definition cqb := [iU; v 11; iEC; v 0; v 1; v 6; v 3; v 5; iV; v 16; v 12; v 2; v 13; v 9; v 17; v 7; v 8; v 4; tm ieC; tm ipC; tm itE; tm iur; tm idr; tm ih; v 14; gC 8; v 18; v 10; gV 8; pf ia1; pf ia1'; pf ia2; pf ia3; UsualForms.lsd ibC isE; UsualForms.lsd ibV ish].
Lemma cqb_ok : ok_sub name T IC (list_sub cqb) (ctx_of KBl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition cqq (e : eq_ (K := name)) := LoopOverCover.esb e cqb.
Lemma cq_ok : ok_tm name T IC (sub_ qpf cqb) (eqt_ (cqq qL) (cqq qR)). Proof. refine (put _ _ _ _ _ _ KB_ok cqb_ok qpf_ok _). vm_compute. reflexivity. Qed.
(* 0 E, 1 S, 2 p, 3 C, 4 ι_C, 5 A, 6 B, 7 j, 8 k, 9 ι_B, 10 j ; ι_B ≡ k ; ι_C *)
Definition CI := ctx_of (firstn 11 ICl).
Definition cB := [v 0; v 1; v 2; v 6; v 9]. Definition cEB := Uo 5 PS cB. Definition cU := [cEB; v 6; gn 5 PS cB 7; v 5; v 7].
Definition ica := Row 0 11 ++ [cEB; gn 5 PS cB 6; gn 5 PS cB 7; gn 5 PS cB 8; Uo 5 PS cU; gn 5 PS cU 6; gn 5 PS cU 7; gn 5 PS cU 8].
Definition csS : eq_ (K := name) := icS.
Definition csw := [v 0; v 1; v 2; v 6; v 9; v 5; v 3; v 8; v 7; v 4; pf (turn csS)].
Theorem CI_ok : ok_ctx name T CI. Proof. apply closed_sound. vmc. Qed.
Lemma ica_ok : ok_sub name T CI (list_sub ica) IC. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma csw_ok : ok_sub name T CI (list_sub csw) CI. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition icb := map (fun t => sub_ t csw) ica.
Lemma icb_ok : ok_sub name T CI (list_sub icb) IC. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
(* h, its cells to E and to A, and the condition over S; the same with B and C exchanged *)
Definition cx l t := sub_ t l.
Definition csT (e : eq_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (eq_ty E0) (v 4) (pf (turn (turn E0))) [from e; to e; lhs e; rhs e; pf e].
Definition crt l l' (c c' : eq_ (K := name)) w y y' := let q := cx l in firstn 5 (map q [v 0; v 1; v 2; v 6; v 9]) ++ map q [v 5; v 7; iV; tm (cmp iur ieC); tm idr; tm (cmp ik imC)] ++ [pf c; pf c'; q (sub_ (pf qsV) cqb); q (tm ih); cx l' (tm ih); q (sub_ (pf qH1) cqb); q (pf ia3); cx l' (sub_ (pf qH1) cqb); cx l' (pf ia3); y; y'; w].
Definition crt1 := crt ica icb csS (turn csS) (rfl2 (turn csS)).
Definition crt2 := crt icb ica (turn csS) csS (csT csS).
Definition cU_ := Uo 5 PS cU. Definition cV_ := sub_ iV ica. Definition ch := sub_ (tm ih) ica. Definition ch' := sub_ (tm ih) icb.
(* qpf is a large term, so this is done for any term y of its type *)
Section Fill.
Variable y : Tm name.
Hypothesis dy : ok_tm name T IC y (eqt_ (cqq qL) (cqq qR)).
Let r := crt1 (sub_ y ica) (sub_ y icb). Let r' := crt2 (sub_ y icb) (sub_ y ica).
Lemma q1a : ok_tm name T CI (sub_ y ica) (typ RT 20 r). Proof. refine (put CI IC ica y _ _ IC_ok ica_ok dy _). vm_compute. reflexivity. Qed.
Lemma q1b : ok_tm name T CI (sub_ y icb) (typ RT 21 r). Proof. refine (put CI IC icb y _ _ IC_ok icb_ok dy _). vm_compute. reflexivity. Qed.
Lemma q2a : ok_tm name T CI (sub_ y icb) (typ RT 20 r'). Proof. refine (put CI IC icb y _ _ IC_ok icb_ok dy _). vm_compute. reflexivity. Qed.
Lemma q2b : ok_tm name T CI (sub_ y ica) (typ RT 21 r'). Proof. refine (put CI IC ica y _ _ IC_ok ica_ok dy _). vm_compute. reflexivity. Qed.
Lemma crt1_ok : ok_sub name T CI (list_sub r) RT. Proof. apply (args_known _ _ [20; 21]); [vmc|exact (q1a, (q1b, tt))]. Qed.
Lemma crt2_ok : ok_sub name T CI (list_sub r') RT. Proof. apply (args_known _ _ [20; 21]); [vmc|exact (q2a, (q2b, tt))]. Qed.
Variable z : Tm name.
Hypothesis dz : ok_tm name T RT z (eqv (hom dU dU) (unit_ star dU) (tm (cmp (mp dU (v 7) (v 14)) (mp (v 7) dU (v 15))))).
Lemma both_ways : ok_tm name T CI (sub_ z r) (eqv (hom cU_ cU_) (unit_ star cU_) (comp cU_ cV_ ch cU_ ch')) * ok_tm name T CI (sub_ z r') (eqv (hom cV_ cV_) (unit_ star cV_) (comp cV_ cU_ ch' cV_ ch)).
Proof. split; [refine (put CI RT r z _ _ RT_ok crt1_ok dz _)|refine (put CI RT r' z _ _ RT_ok crt2_ok dz _)]; vm_compute; reflexivity. Qed.
End Fill.
Definition cq := sub_ qpf cqb.
Definition ch_ := sub_ rt_ (crt1 (sub_ cq ica) (sub_ cq icb)). Definition ch_' := sub_ rt_ (crt2 (sub_ cq icb) (sub_ cq ica)).
Lemma ch_ok : ok_tm name T CI ch (hom cU_ cV_). Proof. apply ctm_sound. vmc. Qed.
Lemma ch'_ok : ok_tm name T CI ch' (hom cV_ cU_). Proof. apply ctm_sound. vmc. Qed.
Theorem comparison_round : ok_tm name T CI ch_ (eqv (hom cU_ cU_) (unit_ star cU_) (comp cU_ cV_ ch cU_ ch')). Proof. exact (fst (both_ways cq cq_ok rt_ round_trip)). Qed.
Theorem comparison_back : ok_tm name T CI ch_' (eqv (hom cV_ cV_) (unit_ star cV_) (comp cV_ cU_ ch' cV_ ch)). Proof. exact (snd (both_ways cq cq_ok rt_ round_trip)). Qed.
Print Assumptions comparison_round. Print Assumptions comparison_back.
