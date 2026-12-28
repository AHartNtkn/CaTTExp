(* Uniqueness: two arrows of the base change with the same components are equal (`same_arrows` in SameArrows.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA Core.BaseChange.Cylinder2L.
From CaTTExp Require Import Core.BaseChange.Cylinder2F Core.BaseChange.TwoArrowsB Core.BaseChange.TwoArrowsC.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
Lemma stp_ok3 G es ss L R l r : gchk es ss L R = true -> args_but G (ctx_of (lctx es ss)) (buts es ss) (largs es ss) = true -> known G (ctx_of (lctx es ss)) (largs es ss) (buts es ss) ->
  gsub es ss (lsa (gside es ss L) (gside es ss R)) = lsa l r -> gsub es ss (lsb (gside es ss L) (gside es ss R)) = lsb l r ->
  (forall x y, gsub es ss (lsw (gside es ss L) (gside es ss R) x y) = lsw l r (sub_ x (largs es ss)) (sub_ y (largs es ss))) -> tok G l r (stp es ss L R).
Proof. intros h1 h2 h3 h4 h5 h6. apply stp_ok'; try assumption. rewrite h6. unfold stp, fst3, snd3. now destruct (gtr es ss L R) as [[? ?] ?]. Qed.
Lemma stp_ok4 b G es ss L R l r : gchk es ss L R = true -> args_but G (ctx_of (lctx es ss)) b (largs es ss) = true -> known G (ctx_of (lctx es ss)) (largs es ss) b ->
  gsub es ss (lsa (gside es ss L) (gside es ss R)) = lsa l r -> gsub es ss (lsb (gside es ss L) (gside es ss R)) = lsb l r ->
  (forall x y, gsub es ss (lsw (gside es ss L) (gside es ss R) x y) = lsw l r (sub_ x (largs es ss)) (sub_ y (largs es ss))) -> tok G l r (stp es ss L R).
Proof.
  unfold gchk, stp, gsub, fst3, snd3. destruct (gtr es ss L R) as [[x y] z]. cbn [fst snd]. intros h ha hk t1 t2 t3. specialize (t3 x y). apply andb_prop in h as [h h3]. apply andb_prop in h as [h h2]. apply andb_prop in h as [h h1].
  pose proof (args_known _ _ _ _ ha hk) as s. pose proof (closed_sound _ h) as w.
  exact (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ w s (ctm_sound _ _ _ h1)) t1, ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ w s (ctm_sound _ _ _ h2)) t2, ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ _ _ _ _ w s (ctm_sound _ _ _ h3)) t3).
Qed.
(* the three cells of a ladder liv (jw a) e, for e = E C with C a cell of the type of E *)
Lemma liv3 (E : Tm name -> eq_ (K := name)) a C : ok_ctx name T (extend U2 (eq_ty (E (v 0)))) -> (let x := liv (jw a) (E (v 21)) in ctm (extend U2 (eq_ty (E (v 0)))) (pf (ls x)) (eq_ty (ls x)) && ctm (extend U2 (eq_ty (E (v 0)))) (pf (lt_ x)) (eq_ty (lt_ x)) && ctm (extend U2 (eq_ty (E (v 0)))) (lw x) (lty x) = true) ->
  (let x := liv (jw a) (E (v 21)) in let y := liv (jw a) (E C) in let f t := at_last U2 t C in (f (pf (ls x)) = pf (ls y) /\ f (pf (lt_ x)) = pf (lt_ y) /\ f (lw x) = lw y) /\
    (let g A := subst_ty A (sub_extend (ids (len U2)) C) in g (eq_ty (ls x)) = eq_ty (ls y) /\ g (eq_ty (lt_ x)) = eq_ty (lt_ y) /\ g (lty x) = lty y)) ->
  ok_tm name T U2 C (eq_ty (E (v 0))) -> let y := liv (jw a) (E C) in ok_tm name T U2 (pf (ls y)) (eq_ty (ls y)) * ok_tm name T U2 (pf (lt_ y)) (eq_ty (lt_ y)) * ok_tm name T U2 (lw y) (lty y).
Proof.
  cbv zeta. intros w h [[e1 [e2 e3]] [g1 [g2 g3]]] d. apply andb_prop in h as [h h3]. apply andb_prop in h as [h1 h2]. rewrite <- e1, <- e2, <- e3.
  repeat split; [refine (put_last _ _ _ _ _ _ U2_ok d w (ctm_sound _ _ _ h1) g1)|refine (put_last _ _ _ _ _ _ U2_ok d w (ctm_sound _ _ _ h2) g2)|refine (put_last _ _ _ _ _ _ U2_ok d w (ctm_sound _ _ _ h3) g3)].
Qed.
(* what K ; up ≡ (α, α) and K ; down ≡ (β, β) are along the arrow a *)
Definition g3s a (s : list (Tm name)) : trip := (sub_ (fst3 (cyd_ladder a)) s, sub_ (snd3 (cyd_ladder a)) s, sub_ (snd (cyd_ladder a)) s).
Definition t1_ a := tn (las (jw a) dH jup). Definition t2_ a := lpo (LH a) jup. Definition w1_ a := tn (las (jw a) dH jdn). Definition w2_ a := lpo (LH a) jdn.
Definition fEa a := liv (jw a) (dE' gE). Definition fXa a := liv (jw a) (dX' gX).
Lemma gaE a (ha : a < 2) x y c : ok_tm name T MD x (lsa (zyf a) (zyR4 a)) -> ok_tm name T MD y (lsb (zyf a) (zyR4 a)) -> ok_tm name T MD c (lsw (zyf a) (zyR4 a) x y) -> tok U2 (fEa a) (lp (t1_ a) [t2_ a; cu a; tn (LE a)]) (sub_ x dgE, sub_ y dgE, sub_ c dgE).
Proof. intros da db dc. refine (puts _ _ _ _ _ _ MD_ok dgE_ok da _, puts _ _ _ _ _ _ MD_ok dgE_ok db _, puts _ _ _ _ _ _ MD_ok dgE_ok dc _); clear da db dc; two; veq. Qed.
Lemma gaX a (ha : a < 2) x y c : ok_tm name T MD x (lsa (zyf a) (zyR4 a)) -> ok_tm name T MD y (lsb (zyf a) (zyR4 a)) -> ok_tm name T MD c (lsw (zyf a) (zyR4 a) x y) -> tok U2 (fXa a) (lp (w1_ a) [w2_ a; cw a; tn (LX a)]) (sub_ x dgX, sub_ y dgX, sub_ c dgX).
Proof. intros da db dc. refine (puts _ _ _ _ _ _ MD_ok dgX_ok da _, puts _ _ _ _ _ _ MD_ok dgX_ok db _, puts _ _ _ _ _ _ MD_ok dgX_ok dc _); clear da db dc; two; veq. Qed.
Lemma qE_ok a (ha : a < 2) : tok U2 (fEa a) (lp (t1_ a) [t2_ a; cu a; tn (LE a)]) (g3s a dgE). Proof. destruct (cyd3 a ha) as [[x y] z]. exact (gaE a ha _ _ _ x y z). Qed.
Lemma qX_ok a (ha : a < 2) : tok U2 (fXa a) (lp (w1_ a) [w2_ a; cw a; tn (LX a)]) (g3s a dgX). Proof. destruct (cyd3 a ha) as [[x y] z]. exact (gaX a ha _ _ _ x y z). Qed.
Lemma p_tcu a (ha : a < 2) : tok U2 (tn (cu a)) (tn (cu a)) (lrf (tn (cu a))). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Lemma p_tcw a (ha : a < 2) : tok U2 (tn (cw a)) (tn (cw a)) (lrf (tn (cw a))). Proof. two; repeat split; apply ctm_sound; vmc. Qed.
Definition fEav (C : Tm name) a := liv (jw a) (dE' C).
Definition m1' (C : Tm name) (a : nat) (q0_ q1_ q2_ q3_ q4_ : trip) := stp [(0, t1_ a); (1, t2_ a); (2, cu a); (3, tn (LE a))]
  [mk 4 3 (LE a) (fun g s => tn (g 3)) q0_; mk 3 2 (tn (cu a)) (fun g s => tn (g 2)) q1_; mk 4 2 (zE a) (fun g s => lthn (s 0) (s 1)) q2_; mk 2 4 (tn (zE a)) (fun g s => tn (s 2)) q3_; mk 0 4 (fEav C a) (fun g s => lp (g 0) [g 1; g 2; g 3]) q4_]
  (fun g s => s 4) (fun g s => lp (g 0) [g 1; s 3]).
Lemma fEa3 C a : a < 2 -> ok_tm name T U2 C (eq_ty (dE' (v 0))) -> let y := liv (jw a) (dE' C) in ok_tm name T U2 (pf (ls y)) (eq_ty (ls y)) * ok_tm name T U2 (pf (lt_ y)) (eq_ty (lt_ y)) * ok_tm name T U2 (lw y) (lty y).
Proof. intros ha. two; (apply liv3; [apply closed_sound; vmc|vmc|repeat split; vmr]). Qed.
Lemma m1'_ok C a (ha : a < 2) (hC : ok_tm name T U2 C (eq_ty (dE' (v 0)))) q0_ q1_ q2_ q3_ q4_ : tok U2 (LE a) (tn ((tn (LE a)))) q0_ -> tok U2 (tn (cu a)) (tn ((cu a))) q1_ -> tok U2 (zE a) (lthn ((LE a)) ((tn (cu a)))) q2_ -> tok U2 (tn (zE a)) (tn ((zE a))) q3_ -> tok U2 (fEav C a) (lp ((t1_ a)) [(t2_ a); (cu a); (tn (LE a))]) q4_ -> tok U2 (fEav C a) (lp (t1_ a) [t2_ a; tn (zE a)]) (m1' C a q0_ q1_ q2_ q3_ q4_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?]. intros [[x0 y0] z0] [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3] [[x4 y4] z4]. destruct (fEa3 C a ha hC) as [[u1 u2] u3]. unfold m1'.
  two; (apply (stp_ok4 [30; 32; 34; 36; 38; 40; 42; 44; 46; 48; 50; 52; 53; 54; 55; 56; 57; 58]); [vmr|vmr| |vmr|vmr|intros ? ?; vmr];
    refine (ok_eq _ _ _ _ x0 _, (ok_eq _ _ _ _ y0 _, (ok_eq _ _ _ _ z0 _, (ok_eq _ _ _ _ x1 _, (ok_eq _ _ _ _ y1 _, (ok_eq _ _ _ _ z1 _, (ok_eq _ _ _ _ x2 _, (ok_eq _ _ _ _ y2 _, (ok_eq _ _ _ _ z2 _, (ok_eq _ _ _ _ x3 _, (ok_eq _ _ _ _ y3 _, (ok_eq _ _ _ _ z3 _, (ok_eq _ _ _ _ u1 _, (ok_eq _ _ _ _ x4 _, (ok_eq _ _ _ _ u2 _, (ok_eq _ _ _ _ y4 _, (ok_eq _ _ _ _ u3 _, (ok_eq _ _ _ _ z4 _, tt)))))))))))))))))); vmr). Qed.
Definition m1 a := m1' (pf (dE' gE)) a (r11 (LE a)) (lrf (tn (cu a))) (lrf (zE a)) (lrf (tn (zE a))) (g3s a dgE).
Lemma m1_ok a (ha : a < 2) : tok U2 (fEa a) (lp (t1_ a) [t2_ a; tn (zE a)]) (m1 a). Proof. exact (m1'_ok (pf (dE' gE)) a ha gE_ok _ _ _ _ _ (p_LE a ha) (p_tcu a ha) (p_zE a ha) (p_tzE a ha) (qE_ok a ha)). Qed.
Definition fXav (C : Tm name) a := liv (jw a) (dX' C).
Definition m2' (C : Tm name) (a : nat) (q0_ q1_ q2_ q3_ q4_ : trip) := stp [(0, w1_ a); (1, w2_ a); (2, cw a); (3, tn (LX a))]
  [mk 4 3 (LX a) (fun g s => tn (g 3)) q0_; mk 3 2 (tn (cw a)) (fun g s => tn (g 2)) q1_; mk 4 2 (zY a) (fun g s => lthn (s 0) (s 1)) q2_; mk 2 4 (tn (zY a)) (fun g s => tn (s 2)) q3_; mk 0 4 (fXav C a) (fun g s => lp (g 0) [g 1; g 2; g 3]) q4_]
  (fun g s => s 4) (fun g s => lp (g 0) [g 1; s 3]).
Lemma fXa3 C a : a < 2 -> ok_tm name T U2 C (eq_ty (dX' (v 0))) -> let y := liv (jw a) (dX' C) in ok_tm name T U2 (pf (ls y)) (eq_ty (ls y)) * ok_tm name T U2 (pf (lt_ y)) (eq_ty (lt_ y)) * ok_tm name T U2 (lw y) (lty y).
Proof. intros ha. two; (apply liv3; [apply closed_sound; vmc|vmc|repeat split; vmr]). Qed.
Lemma m2'_ok C a (ha : a < 2) (hC : ok_tm name T U2 C (eq_ty (dX' (v 0)))) q0_ q1_ q2_ q3_ q4_ : tok U2 (LX a) (tn ((tn (LX a)))) q0_ -> tok U2 (tn (cw a)) (tn ((cw a))) q1_ -> tok U2 (zY a) (lthn ((LX a)) ((tn (cw a)))) q2_ -> tok U2 (tn (zY a)) (tn ((zY a))) q3_ -> tok U2 (fXav C a) (lp ((w1_ a)) [(w2_ a); (cw a); (tn (LX a))]) q4_ -> tok U2 (fXav C a) (lp (w1_ a) [w2_ a; tn (zY a)]) (m2' C a q0_ q1_ q2_ q3_ q4_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?], q4_ as [[? ?] ?]. intros [[x0 y0] z0] [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3] [[x4 y4] z4]. destruct (fXa3 C a ha hC) as [[u1 u2] u3]. unfold m2'.
  two; (apply (stp_ok4 [30; 32; 34; 36; 38; 40; 42; 44; 46; 48; 50; 52; 53; 54; 55; 56; 57; 58]); [vmr|vmr| |vmr|vmr|intros ? ?; vmr];
    refine (ok_eq _ _ _ _ x0 _, (ok_eq _ _ _ _ y0 _, (ok_eq _ _ _ _ z0 _, (ok_eq _ _ _ _ x1 _, (ok_eq _ _ _ _ y1 _, (ok_eq _ _ _ _ z1 _, (ok_eq _ _ _ _ x2 _, (ok_eq _ _ _ _ y2 _, (ok_eq _ _ _ _ z2 _, (ok_eq _ _ _ _ x3 _, (ok_eq _ _ _ _ y3 _, (ok_eq _ _ _ _ z3 _, (ok_eq _ _ _ _ u1 _, (ok_eq _ _ _ _ x4 _, (ok_eq _ _ _ _ u2 _, (ok_eq _ _ _ _ y4 _, (ok_eq _ _ _ _ u3 _, (ok_eq _ _ _ _ z4 _, tt)))))))))))))))))); vmr). Qed.
Definition m2 a := m2' (pf (dX' gX)) a (r11 (LX a)) (lrf (tn (cw a))) (lrf (zY a)) (lrf (tn (zY a))) (g3s a dgX).
Lemma m2_ok a (ha : a < 2) : tok U2 (fXa a) (lp (w1_ a) [w2_ a; tn (zY a)]) (m2 a). Proof. exact (m2'_ok (pf (dX' gX)) a ha gX_ok _ _ _ _ _ (p_LX a ha) (p_tcw a ha) (p_zY a ha) (p_tzY a ha) (qX_ok a ha)). Qed.
