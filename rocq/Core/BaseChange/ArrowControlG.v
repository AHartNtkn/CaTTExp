(* Uniqueness with control: the cell between two arrows with the same components can be chosen with a given image in X (ArrowControlU.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.MoveArrowA.
Ltac veq := match goal with |- ?A = _ => vm_cast_no_check (@eq_refl _ A) end.
Ltac vmr ::= vm_compute; reflexivity.
From CaTTExp Require Import Core.CircleLoops Core.CellsByPoints Core.BaseChange.ThirdValue Core.BaseChange.ThirdValueAt Core.BaseChangeArrow Core.BaseChange.ThirdChoice Core.BaseChange.MoveArrowA Core.BaseChange.MoveArrow.
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC Core.BaseChange.ExactArrowA Core.BaseChange.ExactArrowB Core.BaseChange.EndsOnly Core.BaseChange.ExactArrowC Core.BaseChange.MoveArrowEnds.
From CaTTExp Require Import Core.BaseChange.ExactArrowD Core.BaseChange.ExactArrowE Core.BaseChange.ExactArrowF Core.BaseChange.ExactArrowG Core.BaseChange.ExactArrowH Core.BaseChange.ExactArrowI Core.BaseChange.ExactArrowJ Core.BaseChange.LaterInduction.
From CaTTExp Require Import Core.ContractPair Core.ContractLater Core.BaseChange.ExactArrow Core.BaseChange.ArrowControlA Core.BaseChange.ArrowControlB Core.BaseChange.ArrowControlC Core.BaseChange.ArrowControlD Core.BaseChange.ArrowControlE.
From CaTTExp Require Import Core.BaseChange.ArrowControlF.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Section Gen2.
Context (G : Ctx name) (W S s t r s' t' r' : Tm name).
Let L i j w := lde W S r r' (eqn W S s s' i) (eqn W S t t' j) w.
Context (dW : ok_tm name T G W star) (dS : ok_tm name T G S star) (ds : ok_tm name T G s (hom W S)) (dt : ok_tm name T G t (hom W S)) (dr : ok_tm name T G r (arr (hom W S) s t))
  (ds' : ok_tm name T G s' (hom W S)) (dt' : ok_tm name T G t' (hom W S)) (dr' : ok_tm name T G r' (arr (hom W S) s' t')).
Local Notation okl := (okl G W S s t r s' t' r').
Local Notation fr_ := (fr_ W S s t r s' t' r').
Definition jnl_ i j w i1 j1 w1 i2 j2 w2 a b c a' b' c' := fr_ i j w ++ [i1; a; j1; b; w1; c; i2; a'; j2; b'; w2; c'].
Lemma tcx i j w i1 j1 w1 i2 j2 w2 a b c a' b' c' : okl i j w -> okl i1 j1 w1 -> okl i2 j2 w2 -> tok G (L i j w) (L i1 j1 w1) (a, b, c) -> tok G (L i1 j1 w1) (L i2 j2 w2) (a', b', c') ->
  let l := jnl_ i j w i1 j1 w1 i2 j2 w2 a b c a' b' c' in tok G (L i j w) (L i2 j2 w2) (sub_ (jnE (v 6) (v 11) (v 17) (v 12) (v 18)) l, sub_ (jnF (v 8) (v 13) (v 19) (v 14) (v 20)) l, sub_ tcw l).
Proof.
  intros [[h1 h2] h3] [[k1 k2] k3] [[l1 l2] l3] [[da db] dc] [[da' db'] dc']. intros l.
  assert (o : ok_sub name T G (list_sub l) (ctx_of Dtc)).
  { apply (args_known _ _ (seq 0 23)); [vmr|]. unfold l, jnl_, fr_. kn (dW, (dS, (ds, (dt, (dr, (ds', (h1, (dt', (h2, (dr', (h3, (k1, (da, (k2, (db, (k3, (dc, (l1, (da', (l2, (db', (l3, (dc', tt))))))))))))))))))))))). }
  assert (q : ok_tm name T (ctx_of Dtc) (jnE (v 6) (v 11) (v 17) (v 12) (v 18)) (lsa lK (lR 17 19 21)) * ok_tm name T (ctx_of Dtc) (jnF (v 8) (v 13) (v 19) (v 14) (v 20)) (lsb lK (lR 17 19 21))) by (split; apply ctm_sound; vmc).
  destruct q as [qa qb].  repeat split.
  - refine (puts _ _ _ _ _ _ Dtc_ok o qa _). vmr.
  - refine (puts _ _ _ _ _ _ Dtc_ok o qb _). vmr.
  - refine (puts _ _ _ _ _ _ Dtc_ok o tcw_ok _). vmr.
Qed.
End Gen2.
Definition Dsy : list (Ty name) := let C := arr (ob 0 1) (v 2) (v 3) in [star; star; ob 0 1; ob 0 1; C; C; eqv C (v 4) (v 5); eqv C (v 4) (v 5); eqv (eqv C (v 4) (v 5)) (v 6) (v 7)].
Definition kR := Rga (v 11) (v 12) (v 13). Definition kR' := AR (v 11) su sd.
Definition sy := let k := ltr AK kR (A0f (v 6)) (A0f (v 7)) in under Dsy (eqv (arr (ob 0 1) (v 2) (v 3)) (v 4) (v 5)) (v 7) (v 6)
  [v 5; v 1; rhs (ls AK); rhs (lt_ AK); cdt (lW AK) (lS AK) (lr AK) (ls AK) (lt_ AK); lr' AK; k; v 10; v 14].
Lemma sy_ok : tok CA AK kR (A0f (v 6), A0f (v 7), sy). Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition okC (R : led) := okl CA (v 5) (v 1) (lhs (ls AK)) (lhs (lt_ AK)) (lr AK) (rhs (ls AK)) (rhs (lt_ AK)) (lr' AK) (p1_ R) (p2_ R) (lw R).
Lemma okC_ : okC AK * okC kR * okC kR'. Proof. split; [split|]; (split; [split|]); apply ctm_sound; vmc. Qed.
Lemma frC : ok_tm name T CA (v 5) star * ok_tm name T CA (v 1) star * ok_tm name T CA (lhs (ls AK)) (hom (v 5) (v 1)) * ok_tm name T CA (lhs (lt_ AK)) (hom (v 5) (v 1)) * ok_tm name T CA (lr AK) (arr (hom (v 5) (v 1)) (lhs (ls AK)) (lhs (lt_ AK))) *
  ok_tm name T CA (rhs (ls AK)) (hom (v 5) (v 1)) * ok_tm name T CA (rhs (lt_ AK)) (hom (v 5) (v 1)) * ok_tm name T CA (lr' AK) (arr (hom (v 5) (v 1)) (rhs (ls AK)) (rhs (lt_ AK))).
Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition frK R := fr_ (v 5) (v 1) (lhs (ls AK)) (lhs (lt_ AK)) (lr AK) (rhs (ls AK)) (rhs (lt_ AK)) (lr' AK) (p1_ R) (p2_ R) (lw R).
Definition cvb : trip := (inv2 (ls kR') (ls kR) (fst3 cvg), inv2 (lt_ kR') (lt_ kR) (snd3 cvg), sub_ rvw (frK kR' ++ [p1_ kR; fst3 cvg; p2_ kR; snd3 cvg; lw kR; snd cvg])).
Lemma cvb_ok : tok CA kR kR' cvb.
Proof.
  destruct okC_ as [[_ o1] o2]. destruct frC as [[[[[[[f1 f2] f3] f4] f5] f6] f7] f8]. pose proof cvg_ok as h. fold kR kR' in h. unfold cvb, fst3, snd3. destruct cvg as [[x y] z]. cbn [fst snd].
  assert (h' : tok CA (eta kR') (eta kR) (x, y, z)) by (unfold kR, kR' in *; rewrite <- eta_a, <- eta_R; exact h).
  pose proof (bk_ CA _ _ _ _ _ _ _ _ f1 f2 f3 f4 f5 f6 f7 f8 _ _ _ _ _ _ _ _ _ o2 o1 h') as b.
  change (tok CA (eta kR) (eta kR') (inv2 (ls (eta kR')) (ls (eta kR)) x, inv2 (lt_ (eta kR')) (lt_ (eta kR)) y, sub_ rvw (frK kR' ++ [p1_ kR; x; p2_ kR; y; lw kR; z]))) in b.
  unfold kR, kR' in *. rewrite <- eta_a, <- eta_R in b. exact b.
Qed.
Definition cvc : trip := let l := jnl_ (v 5) (v 1) (lhs (ls AK)) (lhs (lt_ AK)) (lr AK) (rhs (ls AK)) (rhs (lt_ AK)) (lr' AK) (p1_ AK) (p2_ AK) (lw AK) (p1_ kR) (p2_ kR) (lw kR) (p1_ kR') (p2_ kR') (lw kR') (A0f (v 6)) (A0f (v 7)) sy (fst3 cvb) (snd3 cvb) (snd cvb) in
  (sub_ (jnE (v 6) (v 11) (v 17) (v 12) (v 18)) l, sub_ (jnF (v 8) (v 13) (v 19) (v 14) (v 20)) l, sub_ tcw l).
Lemma cvc_ok : tok CA AK kR' cvc.
Proof.
  destruct okC_ as [[o0 o1] o2]. destruct frC as [[[[[[[f1 f2] f3] f4] f5] f6] f7] f8]. pose proof cvb_ok as h. pose proof sy_ok as k. unfold cvc, fst3, snd3. destruct cvb as [[x y] z]. cbn [fst snd].
  assert (h' : tok CA (eta kR) (eta kR') (x, y, z)) by (unfold kR, kR' in *; rewrite <- eta_a, <- eta_R; exact h).
  assert (k' : tok CA (eta AK) (eta kR) (A0f (v 6), A0f (v 7), sy)) by (unfold kR in *; rewrite <- eta_K, <- eta_a; exact k).
  pose proof (tcx CA _ _ _ _ _ _ _ _ f1 f2 f3 f4 f5 f6 f7 f8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o0 o1 o2 k' h') as b.
  cbv zeta in b. match type of b with tok CA ?a ?c ?q => change (tok CA (eta AK) (eta kR') q) in b end. unfold kR' in *. rewrite <- eta_K, <- eta_R in b. exact b.
Qed.
