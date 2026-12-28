(* Existence: an arrow of the base change with exactly the given components (`exact_arrow` in ExactArrow.v). *)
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
From CaTTExp Require Import Core.BaseChange.MoveArrowB Core.BaseChange.PointFor Core.BaseChange.MoveArrowC.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Lemma stp_ok3 G es ss L R l r : gchk es ss L R = true -> args_but G (ctx_of (lctx es ss)) (buts es ss) (largs es ss) = true -> known G (ctx_of (lctx es ss)) (largs es ss) (buts es ss) ->
  gsub es ss (lsa (gside es ss L) (gside es ss R)) = lsa l r -> gsub es ss (lsb (gside es ss L) (gside es ss R)) = lsb l r ->
  (forall x y, gsub es ss (lsw (gside es ss L) (gside es ss R) x y) = lsw l r (sub_ x (largs es ss)) (sub_ y (largs es ss))) -> tok G l r (stp es ss L R).
Proof. intros h1 h2 h3 h4 h5 h6. apply stp_ok'; try assumption. rewrite h6. unfold stp, fst3, snd3. now destruct (gtr es ss L R) as [[? ?] ?]. Qed.
(* L ≡ R backwards: over two ladders, 11 the ends, ... *)
Definition Eab i j k := eqn (v 0) (v 1) (v i) (v j) (v k).
(* 0-10 the ladder K; 11 12 13 14 the ends of R1 and how they are those of K, 15 R1, 16 *)
Definition lK := gl2 0.
Definition lR (a b w : nat) := lde (v 0) (v 1) (v 4) (v 9) (Eab 2 5 a) (Eab 3 7 b) (v w).
Definition inv2 (x y : eq_ (K := name)) p := csp (from x) (to x) (lhs x) (rhs x) (pf x) (pf y) p.
Definition Drv : list (Ty name) := let R := lR 11 13 15 in firstn 11 Dth ++ [eq_ty (Eab 2 5 11); eqt_ (Eab 2 5 6) (Eab 2 5 11); eq_ty (Eab 3 7 13); eqt_ (Eab 3 7 8) (Eab 3 7 13); lty R; lsw lK R (v 12) (v 14)].
Definition rvw := let R := lR 11 13 15 in cohp Drv [12; 14; 16] (lty R) (lw R) (ltr R lK (inv2 (ls lK) (ls R) (v 12)) (inv2 (lt_ lK) (lt_ R) (v 14))) (Row 0 17).
Lemma Drv_ok : ok_ctx name T (ctx_of Drv). Proof. apply closed_sound. vmc. Qed.
Lemma rvw_ok : ok_tm name T (ctx_of Drv) rvw (lsw (lR 11 13 15) lK (inv2 (ls lK) (ls (lR 11 13 15)) (v 12)) (inv2 (lt_ lK) (lt_ (lR 11 13 15)) (v 14))). Proof. apply ctm_sound. vmc. Qed.
(* K, R1, Rm, R0 as above: 11-16 R1; 17 Rm at s, 18 with K, 19 with R1, 20 they agree; 21-24 at t; 25 Rm, 26 ≡ R1; 27 R0 at s, 28 with K, 29 with Rm, 30; 31-34 at t; 35 R0, 36 ≡ Rm *)
Definition jnE x y z p q := ct3' (v 0) (v 1) (v 2) (v 5) x y z p q. Definition jnF x y z p q := ct3' (v 0) (v 1) (v 3) (v 7) x y z p q.
Definition Das : list (Ty name) := let R1 := lR 11 13 15 in let Rm := lR 17 21 25 in let R0 := lR 27 31 35 in
  firstn 11 Dth ++ [eq_ty (Eab 2 5 11); eqt_ (Eab 2 5 6) (Eab 2 5 11); eq_ty (Eab 3 7 13); eqt_ (Eab 3 7 8) (Eab 3 7 13); lty R1; lsw lK R1 (v 12) (v 14);
   eq_ty (Eab 2 5 17); eqt_ (Eab 2 5 17) (Eab 2 5 6); eqt_ (Eab 2 5 17) (Eab 2 5 11); eqv (eqt_ (Eab 2 5 17) (Eab 2 5 11)) (v 19) (jnE (v 17) (v 6) (v 11) (v 18) (v 12));
   eq_ty (Eab 3 7 21); eqt_ (Eab 3 7 21) (Eab 3 7 8); eqt_ (Eab 3 7 21) (Eab 3 7 13); eqv (eqt_ (Eab 3 7 21) (Eab 3 7 13)) (v 23) (jnF (v 21) (v 8) (v 13) (v 22) (v 14)); lty Rm; lsw Rm R1 (v 19) (v 23);
   eq_ty (Eab 2 5 27); eqt_ (Eab 2 5 6) (Eab 2 5 27); eqt_ (Eab 2 5 17) (Eab 2 5 27); eqv (eqt_ (Eab 2 5 17) (Eab 2 5 27)) (v 29) (jnE (v 17) (v 6) (v 27) (v 18) (v 28));
   eq_ty (Eab 3 7 31); eqt_ (Eab 3 7 8) (Eab 3 7 31); eqt_ (Eab 3 7 21) (Eab 3 7 31); eqv (eqt_ (Eab 3 7 21) (Eab 3 7 31)) (v 33) (jnF (v 21) (v 8) (v 31) (v 22) (v 32)); lty R0;
   lsw R0 Rm (inv2 (Eab 2 5 17) (Eab 2 5 27) (v 29)) (inv2 (Eab 3 7 21) (Eab 3 7 31) (v 33))].
Definition asw := let R0 := lR 27 31 35 in cohp Das (seq 11 26) (lty lK) (lw lK) (ltr lK R0 (v 28) (v 32)) (Row 0 37).
Lemma Das_ok : ok_ctx name T (ctx_of Das). Proof. apply closed_sound. vmc. Qed.
Lemma asw_ok : ok_tm name T (ctx_of Das) asw (lsw lK (lR 27 31 35) (v 28) (v 32)). Proof. apply ctm_sound. vmc. Qed.
(* From the form of arr_agree to ARg. 0-10 AL, 11 l : a → b, 12 13 its components *)
Definition ALul := ALl ++ [arr (hom (v 5) jP) (v 6) (v 7); TLu (v 11); TLd (v 11)].
Lemma ALu_ok : ok_ctx name T (ctx_of ALul). Proof. apply closed_sound. vmc. Qed.
Definition rup f := grf (cmp f jup). Definition rdn f := grf (cmp f jdn).
Definition Uof l w := lde (v 5) (v 0) (ai (wh (AA l) jup)) (v 8) (turn (rup la_)) (turn (rup lb_)) w. Definition Dof l w := lde (v 5) (v 3) (ai (wh (AA l) jdn)) (v 9) (turn (rdn la_)) (turn (rdn lb_)) w.
Definition cup l u := lce (wh (AA l) jup) Aal u. Definition cdn l d := lce (wh (AA l) jdn) Abe d.
Definition trf (m : map_ (K := name)) := under [star; star; ob 0 1] (eq_ty (grf (mpv 0 1 2))) (pf (turn (grf (mpv 0 1 2)))) (pf (grf (mpv 0 1 2))) [dom m; cod_ m; tm m].
Definition uw_ l u := ltr (Uof l (v 0)) (cup l u) (trf (cmp la_ jup)) (trf (cmp lb_ jup)). Definition dw_ l d := ltr (Dof l (v 0)) (cdn l d) (trf (cmp la_ jdn)) (trf (cmp lb_ jdn)).
Definition U1 := Uof (v 11) (uw_ (v 11) (v 12)). Definition D1 := Dof (v 11) (dw_ (v 11) (v 13)).
Definition eD_ := lpo D1 di. Definition eU_ := lpo U1 dp. Definition l1_ := las (AA (v 11)) jdn di. Definition l2_ := liv (AA (v 11)) (turn jcl). Definition l3_ := tn (las (AA (v 11)) jup dp).
Definition oD_ := lpo (cdn (v 11) (v 13)) di. Definition oU_ := lpo (cup (v 11) (v 12)) dp.
Lemma uw_ok : ok_tm name T (ctx_of ALul) (uw_ (v 11) (v 12)) (lty U1) * ok_tm name T (ctx_of ALul) (dw_ (v 11) (v 13)) (lty D1). Proof. split; apply ctm_sound; vmc. Qed.
Definition c1_ : trip := r10 D1 [cdn (v 11) (v 13)] di (trf (cmp la_ jdn), trf (cmp lb_ jdn), rf_ D1).
Lemma c1__ok : tok (ctx_of ALul) (eD_) (lp oD_ []) c1_. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition c2_ : trip := r10 U1 [cup (v 11) (v 12)] dp (trf (cmp la_ jup), trf (cmp lb_ jup), rf_ U1).
Lemma c2__ok : tok (ctx_of ALul) (eU_) (lp oU_ []) c2_. Proof. repeat split; apply ctm_sound; vmc. Qed.
Definition cv_' (q0_ q1_ : trip) := stp [(0, oD_); (0, l1_); (2, l2_); (3, l3_); (4, oU_)]
  [mk 0 1 (eD_) (fun g s => lp (g 0) []) q0_; mk 4 5 (eU_) (fun g s => lp (g 4) []) q1_]
  (fun g s => lp (tn (g 0)) [g 1; g 2; g 3; g 4]) (fun g s => lp (tn (s 0)) [g 1; g 2; g 3; s 1]).
Lemma cv_'_ok q0_ q1_ : tok (ctx_of ALul) (eD_) (lp ((oD_)) []) q0_ -> tok (ctx_of ALul) (eU_) (lp ((oU_)) []) q1_ -> tok (ctx_of ALul) (AR (v 11) (v 12) (v 13)) (ARg (AA (v 11)) U1 D1) (cv_' q0_ q1_).
Proof. destruct q0_ as [[? ?] ?], q1_ as [[? ?] ?]. intros h0_ h1_. unfold cv_'. apply stp_ok'; [vmr|vmr|knownv (h0_, (h1_, tt))|vmr|vmr|vmr]. Qed.
Definition cv_ := cv_' (c1_) (c2_).
Lemma cv__ok : tok (ctx_of ALul) (AR (v 11) (v 12) (v 13)) (ARg (AA (v 11)) U1 D1) cv_. Proof. exact (cv_'_ok _ _ (c1__ok) (c2__ok)). Qed.
(* composing: K ≡ R1 ≡ R2. 0-16 as in Drv; 17-20 the ends of R2, 21 R2, 22 *)
Definition Dtc : list (Ty name) := let R1 := lR 11 13 15 in let R2 := lR 17 19 21 in
  firstn 17 Drv ++ [eq_ty (Eab 2 5 17); eqt_ (Eab 2 5 11) (Eab 2 5 17); eq_ty (Eab 3 7 19); eqt_ (Eab 3 7 13) (Eab 3 7 19); lty R2; lsw R1 R2 (v 18) (v 20)].
Definition tcw := let R2 := lR 17 19 21 in cohp Dtc [12; 14; 16; 18; 20; 22] (lty lK) (lw lK) (ltr lK R2 (jnE (v 6) (v 11) (v 17) (v 12) (v 18)) (jnF (v 8) (v 13) (v 19) (v 14) (v 20))) (Row 0 23).
Lemma Dtc_ok : ok_ctx name T (ctx_of Dtc). Proof. apply closed_sound. vmc. Qed.
Lemma tcw_ok : ok_tm name T (ctx_of Dtc) tcw (lsw lK (lR 17 19 21) (jnE (v 6) (v 11) (v 17) (v 12) (v 18)) (jnF (v 8) (v 13) (v 19) (v 14) (v 20))). Proof. apply ctm_sound. vmc. Qed.
