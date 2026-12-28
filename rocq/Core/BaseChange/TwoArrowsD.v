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
(* from AL to U2 *)
Fixpoint exts (G : Ctx name) l := match l with [] => G | A :: l => exts (extend G A) l end.
Lemma exts_ok l : forall G, ok_ctx name T (exts G l) -> ok_ctx name T G.
Proof. induction l as [|A l IH]; intros G w; [exact w|]. exact (ctx_tail _ _ (IH _ w)). Qed.
Lemma up_exts l : forall G t A, ok_ctx name T (exts G l) -> ok_tm name T G t A -> ok_tm name T (exts G l) t A.
Proof. induction l as [|B l IH]; intros G t A w d; [exact d|]. exact (IH _ _ _ w (weak1 G B _ _ (exts_ok (B :: l) G w) d)). Qed.
Lemma toU2 t A : ok_tm name T AL t A -> ok_tm name T U2 t A.
Proof. intros d. assert (e : U2 = exts AL (skipn 11 U2l)) by reflexivity. rewrite e. apply up_exts; [rewrite <- e; exact U2_ok|exact d]. Qed.
Definition xDU a := xD a.
Lemma xDU_ok a (ha : a < 2) : tok U2 (liv (jw a) C2) (zoD a) (xDU a).
Proof. pose proof (xD_ok a ha) as h. unfold xDU. destruct (xD a) as [[x y] z]. destruct h as [[h1 h2] h3]. exact (toU2 _ _ h1, toU2 _ _ h2, toU2 _ _ h3). Qed.
Ltac two := match goal with ha : ?a < 2 |- _ => destruct a as [|[|?]]; [| |exfalso; lia] end.
Definition f1_ a := tn (las (jw a) (mp D5 (v 0) dEE) dp). Definition f2_ a := las (jw a) (mp D5 (v 3) dXX) di.
Definition dCv c : eq_ (K := name) := eqn D5 (v 1) (tm (cmp (mp D5 (v 0) dEE) dp)) (tm (cmp (mp D5 (v 3) dXX) di)) c.
Definition c1' (C : Tm name) (a : nat) (q0_ q1_ q2_ q3_ : trip) := stp [(0, f1_ a); (1, LEp a); (2, tn (Cu a)); (3, tn (zk a)); (4, Cw a); (5, tn (LXi a)); (6, f2_ a)]
  [mk 2 5 (tn AK) (fun g s => lp (g 2) [g 3; g 4]) q0_; mk 0 7 (liv (jw a) (dCv C)) (fun g s => lp (g 0) [g 1; lp (s 0) [g 5; g 6]]) q1_; mk 1 3 (zEp a) (fun g s => lthn (g 1) (g 2)) q2_; mk 4 6 (tn (zYi a)) (fun g s => lthn (g 4) (g 5)) q3_]
  (fun g s => s 1) (fun g s => lp (g 0) [s 2; lp (g 3) [s 3; g 6]]).
Lemma dCv3 C a : a < 2 -> ok_tm name T U2 C (eq_ty (dCv (v 0))) -> let y := liv (jw a) (dCv C) in ok_tm name T U2 (pf (ls y)) (eq_ty (ls y)) * ok_tm name T U2 (pf (lt_ y)) (eq_ty (lt_ y)) * ok_tm name T U2 (lw y) (lty y).
Proof. intros ha. two; (apply liv3; [apply closed_sound; vmc|vmc|repeat split; vmr]). Qed.
Lemma c1'_ok C a (ha : a < 2) (hC : ok_tm name T U2 C (eq_ty (dCv (v 0)))) q0_ q1_ q2_ q3_ : tok U2 (tn AK) (lp ((tn (Cu a))) [(tn (zk a)); (Cw a)]) q0_ -> tok U2 (liv (jw a) (dCv C)) (lp ((f1_ a)) [(LEp a); lp ((tn AK)) [(tn (LXi a)); (f2_ a)]]) q1_ -> tok U2 (zEp a) (lthn ((LEp a)) ((tn (Cu a)))) q2_ -> tok U2 (tn (zYi a)) (lthn ((Cw a)) ((tn (LXi a)))) q3_ -> tok U2 (liv (jw a) (dCv C)) (lp (f1_ a) [zEp a; lp (tn (zk a)) [tn (zYi a); f2_ a]]) (c1' C a q0_ q1_ q2_ q3_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?], q2_ as [[? ?] ?], q3_ as [[? ?] ?]. intros [[x0 y0] z0] [[x1 y1] z1] [[x2 y2] z2] [[x3 y3] z3]. destruct (dCv3 C a ha hC) as [[u1 u2] u3]. unfold c1'.
  two; (apply (stp_ok4 [48; 50; 52; 53; 54; 55; 56; 57; 58; 60; 62; 64; 66; 68; 70]); [vmr|vmr| |vmr|vmr|intros ? ?; vmr];
    refine (ok_eq _ _ _ _ x0 _, (ok_eq _ _ _ _ y0 _, (ok_eq _ _ _ _ z0 _, (ok_eq _ _ _ _ u1 _, (ok_eq _ _ _ _ x1 _, (ok_eq _ _ _ _ u2 _, (ok_eq _ _ _ _ y1 _, (ok_eq _ _ _ _ u3 _, (ok_eq _ _ _ _ z1 _, (ok_eq _ _ _ _ x2 _, (ok_eq _ _ _ _ y2 _, (ok_eq _ _ _ _ z2 _, (ok_eq _ _ _ _ x3 _, (ok_eq _ _ _ _ y3 _, (ok_eq _ _ _ _ z3 _, tt))))))))))))))); vmr). Qed.
Definition c1 a := c1' (pf C2) a (a3 a) (xDU a) (b1 a) (b2 a).
Lemma c1_ok a (ha : a < 2) : tok U2 (liv (jw a) C2) (lp (f1_ a) [zEp a; lp (tn (zk a)) [tn (zYi a); f2_ a]]) (c1 a). Proof. exact (c1'_ok (pf C2) a ha (toU2 _ _ C2_ty) _ _ _ _ (a3_ok a ha) (xDU_ok a ha) (b1_ok a ha) (b2_ok a ha)). Qed.
