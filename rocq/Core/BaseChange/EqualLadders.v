(* Two factorisations in the base change are equal when their images in E are joined by a cell with the right image in S (`same_factor_base` in SameFactorBase.v). *)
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
From CaTTExp Require Import Core.BaseChange.ArrowControlF Core.BaseChange.ArrowControlG Core.BaseChange.ArrowControlH Core.BaseChange.ArrowControlI Core.BaseChange.ArrowControlJ Core.BaseChange.ArrowControlK Core.BaseChange.ArrowControlL Core.BaseChange.ArrowControlM.
From CaTTExp Require Import Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT Core.BaseChange.ArrowControlU.
From CaTTExp Require Core.BaseChange.TwoArrowsA Core.BaseChange.SameArrows.
Import CaTTExp.Core.BaseChange.Cylinder CaTTExp.Core.BaseChange.AgreeAlong CaTTExp.Core.BaseChange.ArrowIntoA CaTTExp.Core.BaseChange.ArrowInto CaTTExp.Core.BaseChange.Ladders CaTTExp.Core.BaseChange.LadderSteps CaTTExp.Core.BaseChange.ArrowData CaTTExp.Core.BaseChange.ArrowMoves CaTTExp.Core.BaseChange.ThirdValue CaTTExp.Core.BaseChange.ThirdValueAt CaTTExp.Core.BaseChange.MoveArrowA CaTTExp.Core.BaseChange.MoveArrow CaTTExp.Core.BaseChange.MoveArrowB.
Import CaTTExp.Core.BaseChange.ArrowControlA CaTTExp.Core.BaseChange.ArrowControlB CaTTExp.Core.BaseChange.ArrowControlC CaTTExp.Core.BaseChange.ArrowControlI CaTTExp.Core.BaseChange.ArrowControlJ.
Import CaTTExp.Core.BaseChange.ArrowControlL CaTTExp.Core.BaseChange.ArrowControlM Core.BaseChange.ArrowControlN Core.BaseChange.ArrowControlO Core.BaseChange.ArrowControlP Core.BaseChange.ArrowControlQ Core.BaseChange.ArrowControlR Core.BaseChange.ArrowControlS Core.BaseChange.ArrowControlT Core.BaseChange.ArrowControlU.
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto.
(* Ladders of two equal arrows: 0 W 1 S; 2 a 3 c; 4 r : a → c; 5 a' 6, 7 c' 8; 9 r', 10; 11 q, 12 : q ≡ r; 13 q', 14 : q' ≡ r' *)
Definition ua_ := e01 2 5 6. Definition uc_ := e01 3 7 8.
Definition Duc : list (Ty name) := [star; star; ob 0 1; ob 0 1; cz 2 3; ob 0 1; eq_ty ua_; ob 0 1; eq_ty uc_; cz 5 7; lty (lde (v 0) (v 1) (v 4) (v 9) ua_ uc_ (v 10)); cz 2 3; eqv (cz 2 3) (v 11) (v 4); cz 5 7; eqv (cz 5 7) (v 13) (v 9)].
Definition ucg l := under Duc (cz 5 7) (cdt (v 0) (v 1) (v 11) ua_ uc_) (v 13) l.
Definition vargs (x z : led) f f' := [lW x; lS x; lhs (ls x); lhs (lt_ x); lr x; rhs (ls x); pf (ls x); rhs (lt_ x); pf (lt_ x); lr' x; lw x; lr z; f; lr' z; f'].
Definition Vof (x z : led) f f' := (lty z, lw z, ucg (vargs x z f f')).
Lemma ucg_ok : ok_ctx name T (ctx_of Duc) * ok_tm name T (ctx_of Duc) (ucg (Row 0 15)) (eqv (cz 5 7) (cdt (v 0) (v 1) (v 11) ua_ uc_) (v 13)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* f ▹ h *)
Definition D1a : list (Ty name) := [star; star; ob 0 1; ob 0 1; cz 2 3; cz 2 3; eqv (cz 2 3) (v 5) (v 4)].
Definition o1_ := vaw 0 1 2 3 4. Definition o2_ := vaw 0 1 2 3 5.
Definition Dwv := D1a ++ [star; ob 1 7].
Definition o3 (x z : arw) f := [aW x; aV x; as_ x; at_ x; ai x; ai z; f].
Definition wv (x z : arw) f h := let H := mpv 1 7 8 in under Dwv (arty (wh o2_ H)) (ai (wh o2_ H)) (ai (wh o1_ H)) (o3 x z f ++ [cod_ h; tm h]).
Definition vas_ (x z : arw) f (g h : map_ (K := name)) := Vof (las x g h) (las z g h) (wv (wh x g) (wh z g) (wv x z f g) h) (wv x z f (cmp g h)).
Definition Dvas := Dwv ++ [star; ob 7 9]. Definition vas0 := vas_ o1_ o2_ (v 6) (mpv 1 7 8) (mpv 7 9 10).
Definition viv_ (x z : arw) f (e : eq_ (K := name)) := Vof (liv x e) (liv z e) (wv x z f (mp (from e) (to e) (lhs e))) (wv x z f (mp (from e) (to e) (rhs e))).
Definition Dviv := D1a ++ [star; ob 1 7; ob 1 7; eqv (ob 1 7) (v 8) (v 9)]. Definition viv0 := viv_ o1_ o2_ (v 6) (eqn (v 1) (v 7) (v 8) (v 9) (v 10)).
Definition xv := lde (v 0) (v 1) (v 4) (v 9) ua_ uc_ (v 10). Definition zv := lde (v 0) (v 1) (v 11) (v 13) ua_ uc_ (v 15).
Definition Dv1 := Duc ++ [lty zv; let '(A, a, b) := Vof xv zv (v 12) (v 14) in eqv A a b].
Definition Dvpo := Dv1 ++ [star; ob 1 17].
Definition vpo_ (x z : led) f f' (h : map_ (K := name)) := Vof (lpo x h) (lpo z h) (wv (fr x) (fr z) f h) (wv (to_ x) (to_ z) f' h).
Definition vpo0 := vpo_ xv zv (v 12) (v 14) (mpv 1 17 18).
Definition vtn0 := Vof (tn xv) (tn zv) (v 14) (v 12).
Lemma vone_ok : ok_ctx name T (ctx_of Dvas) * ok_tm name T (ctx_of Dvas) (uH Dvas vas0 (Row 0 11)) (tH vas0) * ok_ctx name T (ctx_of Dviv) * ok_tm name T (ctx_of Dviv) (uH Dviv viv0 (Row 0 11)) (tH viv0) *
  ok_ctx name T (ctx_of Dvpo) * ok_tm name T (ctx_of Dvpo) (uH Dvpo vpo0 (Row 0 19)) (tH vpo0) * ok_ctx name T (ctx_of Dv1) * ok_tm name T (ctx_of Dv1) (uH Dv1 vtn0 (Row 0 17)) (tH vtn0).
Proof. repeat split; first [apply closed_sound; vmc | apply ctm_sound; vmc]. Qed.
(* one after the other: 17 a'' 18, 19 c'' 20, 21 r'' 22, 23 q'' 24, 25 26 *)
Definition ua2 := e01 5 17 18. Definition uc2 := e01 7 19 20.
Definition xv2 := lde (v 0) (v 1) (v 9) (v 21) ua2 uc2 (v 22). Definition zv2 := lde (v 0) (v 1) (v 13) (v 23) ua2 uc2 (v 25).
Definition Dv2 := Dv1 ++ [ob 0 1; eq_ty ua2; ob 0 1; eq_ty uc2; cz 17 19; lty xv2; cz 17 19; eqv (cz 17 19) (v 23) (v 21); lty zv2; let '(A, a, b) := Vof xv2 zv2 (v 14) (v 24) in eqv A a b].
Definition vth0 := Vof (lthn xv xv2) (lthn zv zv2) (v 12) (v 24).
Lemma vth_ok : ok_ctx name T (ctx_of Dv2) * ok_tm name T (ctx_of Dv2) (uH Dv2 vth0 (Row 0 27)) (tH vth0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition ua3 := e01 2 5 17. Definition uc3 := e01 3 7 19.
Definition xv3 := lde (v 0) (v 1) (v 4) (v 9) ua3 uc3 (v 0). Definition zv3 := lde (v 0) (v 1) (v 11) (v 13) ua3 uc3 (v 0).
Definition Dv3 := Dv1 ++ [eq_ty ua3; eqt_ ua3 ua_; eq_ty uc3; eqt_ uc3 uc_].
Definition vlt0 := Vof (seta xv3 (ltr xv3 xv (v 18) (v 20))) (seta zv3 (ltr zv3 zv (v 18) (v 20))) (v 12) (v 14).
Lemma vlt_ok : ok_ctx name T (ctx_of Dv3) * ok_tm name T (ctx_of Dv3) (uH Dv3 vlt0 (Row 0 21)) (tH vlt0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Record vq := { vX : led; vZ : led; vF : Tm name; vF' : Tm name; vP : Tm name }.
Definition vty_ q := let '(A, a, b) := Vof (vX q) (vZ q) (vF q) (vF' q) in eqv A a b.
Definition va q := vargs (vX q) (vZ q) (vF q) (vF' q) ++ [lw (vZ q); vP q].
Definition v_as x z f g h := Build_vq (las x g h) (las z g h) (wv (wh x g) (wh z g) (wv x z f g) h) (wv x z f (cmp g h)) (uH Dvas vas0 (o3 x z f ++ [cod_ g; tm g; cod_ h; tm h])).
Definition v_iv x z f (e : eq_ (K := name)) := Build_vq (liv x e) (liv z e) (wv x z f (mp (from e) (to e) (lhs e))) (wv x z f (mp (from e) (to e) (rhs e))) (uH Dviv viv0 (o3 x z f ++ [to e; lhs e; rhs e; pf e])).
Definition v_po q h := let '(Build_vq x z f f' p) := q in Build_vq (lpo x h) (lpo z h) (wv (fr x) (fr z) f h) (wv (to_ x) (to_ z) f' h) (uH Dvpo vpo0 (va q ++ [cod_ h; tm h])).
Definition v_tn q := let '(Build_vq x z f f' p) := q in Build_vq (tn x) (tn z) f' f (uH Dv1 vtn0 (va q)).
Definition v_th q r := let '(Build_vq x z f f' p) := q in let '(Build_vq x2 z2 f2 f2' p2) := r in Build_vq (lthn x x2) (lthn z z2) f f2'
  (uH Dv2 vth0 (va q ++ [rhs (ls x2); pf (ls x2); rhs (lt_ x2); pf (lt_ x2); lr' x2; lw x2; lr' z2; f2'; lw z2; p2])).
Definition v_ed q (X Z : led) wa wc := let '(Build_vq x z f f' p) := q in Build_vq (seta X (ltr X x wa wc)) (seta Z (ltr Z z wa wc)) f f' (uH Dv3 vlt0 (va q ++ [pf (ls X); wa; pf (lt_ X); wc])).
(* the cell at the bottom *)
Definition Dvs : list (Ty name) := firstn 13 Duc ++ [cz 5 7; lty (lde (v 0) (v 1) (v 11) (v 13) ua_ uc_ (v 14))].
Definition zvs := lde (v 0) (v 1) (v 11) (v 13) ua_ uc_ (v 14).
Definition vs0 := (cz 5 7, v 13, v 9). Definition vs1 := Vof xv zvs (v 12) (uH Dvs vs0 (Row 0 15)).
Lemma vs_ok : ok_ctx name T (ctx_of Dvs) * ok_tm name T (ctx_of Dvs) (uH Dvs vs0 (Row 0 15)) (tH vs0) * ok_tm name T (ctx_of Dvs) (uH Dvs vs1 (Row 0 15)) (tH vs1). Proof. split; [split|]; [apply closed_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
Definition v_so (x z : led) f := let l := firstn 12 (vargs x z f f) ++ [f; lr' z; lw z] in Build_vq x z f (uH Dvs vs0 l) (uH Dvs vs1 l).
(* the same arrow at the top and at the bottom: z ≡ κ from x ≡ κ *)
Definition xw_ w := lde (v 0) (v 1) (v 4) (v 9) ua_ uc_ w.
Definition Dvw : list (Ty name) := firstn 11 Duc ++ [eqv (cz 2 3) (v 4) (v 4); eqv (eqv (cz 2 3) (v 4) (v 4)) (v 11) (refl_ n_cell (cz 2 3) (v 4)); eqv (cz 5 7) (v 9) (v 9); eqv (eqv (cz 5 7) (v 9) (v 9)) (v 13) (refl_ n_cell (cz 5 7) (v 9));
  lty (xw_ (v 0)); eqv (lty (xw_ (v 0))) (v 10) (v 15); lty (xw_ (v 0)); let '(A, a, b) := Vof (xw_ (v 10)) (xw_ (v 17)) (v 11) (v 13) in eqv A a b].
Definition vw0 := (lty (xw_ (v 0)), v 17, v 15).
Lemma vw_ok : ok_ctx name T (ctx_of Dvw) * ok_tm name T (ctx_of Dvw) (uH Dvw vw0 (Row 0 19)) (tH vw0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition Drw : list (Ty name) := [star; star; ob 0 1; ob 0 1; cz 2 3; star; ob 1 5].
Definition rw0 := let H := mpv 1 5 6 in let x := wh o1_ H in let r := refl_ n_cell (cz 2 3) (v 4) in (eqv (arty x) (ai x) (ai x), wv o1_ o1_ r H, refl_ n_cell (arty x) (ai x)).
Lemma rw_ok : ok_ctx name T (ctx_of Drw) * ok_tm name T (ctx_of Drw) (uH Drw rw0 (Row 0 7)) (tH rw0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition rwc (x : arw) h := uH Drw rw0 [aW x; aV x; as_ x; at_ x; ai x; cod_ h; tm h].
Definition v_w q (kap w : Tm name) (x : arw) hx (y : arw) hy := (* top x ▹ hx, bottom y ▹ hy *) uH Dvw vw0 (firstn 11 (va q) ++ [vF q; rwc x hx; vF' q; rwc y hy; kap; w; lw (vZ q); vP q]).
