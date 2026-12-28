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
From CaTTExp Require Import Core.BaseChange.ArrowData Core.BaseChange.ArrowCylinder Core.BaseChange.ArrowMoves Core.BaseChange.Cylinder2 Core.BaseChange.Cylinder2A Core.BaseChange.ArrowFromPartsA Core.BaseChange.TwoArrowsA Core.BaseChange.Cylinder2C.
From CaTTExp Require Import Core.BaseChange.Cylinder2U.
(* From the ladders to K ≡ Θ2, where Θ2 depends on a, b, α, β, κ only. 21 22 two cells e, e′ : (K ; up) ; p ≡ (K ; down) ; i, 23-26 they agree at both ends and along both arrows *)
Definition Fd := tm (cmp (cmp dH jup) dp). Definition Gd := tm (cmp (cmp dH jdn) di).
Definition FGd := eqv (hom D5 (v 1)) Fd Gd.
Definition ld9 a n := liv (jw a) (eqn D5 (v 1) Fd Gd (v n)).
Definition U2cl := U2l ++ [FGd; FGd; lsa (ld9 0 21) (ld9 0 22); lsb (ld9 0 21) (ld9 0 22); lsw (ld9 0 21) (ld9 0 22) (v 23) (v 24); lsw (ld9 1 21) (ld9 1 22) (v 23) (v 24)].
Lemma U2c_ok : ok_ctx name T (ctx_of U2cl). Proof. apply closed_sound. vmc. Qed.
Definition Dcv := FuseCongruent.Dtr ++ [FuseCongruent.trT; eqv FuseCongruent.trT (v 15) (ltr (lde (v 0) (v 1) (v 4) (v 7) (eqn (v 0) (v 1) (v 2) (v 5) (v 8)) (eqn (v 0) (v 1) (v 3) (v 6) (v 9)) (v 0)) (lde (v 0) (v 1) (v 4) (v 7) (eqn (v 0) (v 1) (v 2) (v 5) (v 10)) (eqn (v 0) (v 1) (v 3) (v 6) (v 11)) (v 14)) (v 12) (v 13))].
Definition cvt := under Dcv FuseCongruent.trT (v 15) (FuseCongruent.tr_ (Row 0 15)).
Definition cvD a c := let i := jw a in let S1 := v 1 in let k (g : Tm name) H := comp (v 5) D5 g S1 H in let w H := whisker (v 5) D5 (as_ i) (at_ i) (ai i) S1 H in
  let p g e := pf (pre_ (mp (v 5) D5 g) (eqn D5 S1 Fd Gd e)) in
  [v 5; S1; k (as_ i) Fd; k (at_ i) Fd; w Fd; k (as_ i) Gd; k (at_ i) Gd; w Gd; p (as_ i) (v 21); p (at_ i) (v 21); p (as_ i) (v 22); p (at_ i) (v 22); v 23; v 24; lw (ld9 a 22); lw (ld9 a 21); c].
Definition duL := [v 5; v 1; Fd; Gd; v 21; v 22; v 23; v 24; cvt (cvD 0 (v 25)); cvt (cvD 1 (v 26))].
Lemma duL_ok : ok_sub name T (ctx_of U2cl) (list_sub duL) (ctx_of DUl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma same_along_both : { t & ok_tm name T (ctx_of U2cl) t (eqv FGd (v 21) (v 22)) }.
Proof. destruct out_of_two_arrows_unique as [t h]. exists (sub_ t duL). refine (puts _ _ _ _ _ _ DU_ok duL_ok h _). vmr. Qed.
(* 21 22 the cells of K ; up and K ; down, 23 C, 24 the condition over S *)
Definition lsT c := [D5; dEE; dXX; c]. Definition Th c := mp D5 jP (lft 5 PS (Row 0 5) (lsT c)).
Definition tUp c := eqn D5 (v 0) dEE (tm (cmp (Th c) jup)) (pf (lk 5 PS (Row 0 5) (lsT c) 6 (v 0))). Definition tDn c := eqn D5 (v 3) dXX (tm (cmp (Th c) jdn)) (pf (lk 5 PS (Row 0 5) (lsT c) 7 (v 3))).
Definition eDv c1 c2 C := path (post_ (dE' c1) dp) [eqn D5 (v 1) (tm (cmp (mp D5 (v 0) dEE) dp)) (tm (cmp (mp D5 (v 3) dXX) di)) C; turn (post_ (dX' c2) di)].
Definition U2gl := U2l ++ [eq_ty (dE' (v 0)); eq_ty (dX' (v 0)); eq_ty (eqn D5 (v 1) (tm (cmp (mp D5 (v 0) dEE) dp)) (tm (cmp (mp D5 (v 3) dXX) di)) (v 0)); eqt_ (mce dH) (eDv (v 21) (v 22) (v 23))].
Lemma U2g_ok : ok_ctx name T (ctx_of U2gl). Proof. apply closed_sound. vmc. Qed.
Definition gUp := path (dE' (v 21)) [tUp (v 23)]. Definition gDn := path (dX' (v 22)) [tDn (v 23)].
Definition cmpD : Tm name := let Z := Th (v 23) in calc [(0, true, post_ (dE' (v 21)) dp); (1, true, post_ (tUp (v 23)) dp); (2, true, assoc Z jup dp); (3, true, pre_ Z jcl); (4, false, assoc Z jdn di); (5, false, post_ (tDn (v 23)) di); (6, false, post_ (dX' (v 22)) di)]
  [(1, 6, eqn D5 (v 1) (tm (cmp (mp D5 (v 0) dEE) dp)) (tm (cmp (mp D5 (v 3) dXX) di)) (v 23), (fun g s => path (g 1) [g 2; g 3; turn (g 4); turn (g 5)]), ls_ (Row 0 5) (lsT (v 23)));
   (0, 7, mce dH, (fun g s => path (g 0) [s 0; turn (g 6)]), v 24);
   (0, 2, post_ gUp dp, (fun g s => path (g 0) [g 1]), postN [dE' (v 21); tUp (v 23)] dp);
   (7, 5, post_ gDn di, (fun g s => path (g 6) [g 5]), postN [dX' (v 22); tDn (v 23)] di)]
  (fun g s => s 1) (fun g s => path (s 2) [g 2; g 3; turn (g 4); turn (s 3)]).
Definition aSD := Row 0 5 ++ [D5; tm dH; tm (Th (v 23)); pf gUp; pf gDn; cmpD].
Lemma aSD_ok : ok_sub name T (ctx_of U2gl) (list_sub aSD) PointIsLift.S0. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma K_is_Th : { t & ok_tm name T (ctx_of U2gl) t (eqv (hom D5 jP) (tm dH) (tm (Th (v 23)))) }.
Proof. exists (sub_ (pf mth0) aSD). refine (puts _ _ _ _ _ _ PointIsLift.S0_ok aSD_ok (fst (fst same_components)) _). vmr. Qed.
(* 21 C, 22 K ≡ Θ, 23 the same for the map [a, b, λ1, λ1] *)
Definition s11 := Row 0 11 ++ [v 14; v 15; v 16; v 14; v 15; v 16; v 17; v 18; v 20; v 20].
Lemma s11_ok : ok_sub name T U2 (list_sub s11) U2. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Definition KT := eqv (hom D5 jP) (tm dH) (tm (Th (v 21))).
Definition U4l := U2l ++ [eq_ty (eqn D5 (v 1) (tm (cmp (mp D5 (v 0) dEE) dp)) (tm (cmp (mp D5 (v 3) dXX) di)) (v 0)); KT; subst_ty KT (list_sub (s11 ++ [v 21]))].
Lemma U4_ok : ok_ctx name T (ctx_of U4l). Proof. apply closed_sound. vmc. Qed.
(* X ≡ X′ and Y, Y′ : X, X′ carried along p, q; and the turned form *)
Definition Dcg : list (Ty name) := let c X := cd_ (v 0) (v 1) (v 2) (v 3) (v X) (v 7) (v 8) (v 9) (v 10) in [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 4) (v 5); ob 0 1; eqv (ob 0 1) (v 2) (v 7); ob 0 1; eqv (ob 0 1) (v 3) (v 9); cl 0 1 7 9; eqv (cl 0 1 7 9) (c 4) (v 11); cl 0 1 7 9; eqv (cl 0 1 7 9) (c 5) (v 13)].
Definition cgL := under Dcg (cl 0 1 7 9) (v 11) (v 13).
Definition Div : list (Ty name) := [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; eqv (ob 0 1) (v 2) (v 5); ob 0 1; eqv (ob 0 1) (v 3) (v 7); cl 0 1 5 7; eqv (cl 0 1 5 7) (cd_ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) (v 9)].
Definition ivL := under Div (cl 0 1 2 3) (cd_ (v 0) (v 1) (v 5) (v 7) (v 9) (v 2) (pf (turn (eqn (v 0) (v 1) (v 2) (v 5) (v 6)))) (v 3) (pf (turn (eqn (v 0) (v 1) (v 3) (v 7) (v 8))))) (v 4).
(* for ladders x, x′ with the same ends *)
Definition iv_ (x : led) := lde (lW x) (lS x) (lr' x) (lr x) (turn (ls x)) (turn (lt_ x)) (ivL [lW x; lS x; lhs (ls x); lhs (lt_ x); lr x; rhs (ls x); pf (ls x); rhs (lt_ x); pf (lt_ x); lr' x; lw x]).
Definition cg_ (x x' : led) z := cgL [lW x; lS x; lhs (ls x); lhs (lt_ x); lr x; lr x'; z; rhs (ls x); pf (ls x); rhs (lt_ x); pf (lt_ x); lr' x; lw x; lr' x'; lw x'].
Definition kth := eqn D5 jP (tm dH) (tm (Th (v 21))) (v 22). Definition kth' := let s := list_sub (s11 ++ [v 21]) in eqn D5 jP (subst_tm (tm dH) s) (tm (Th (v 21))) (v 23).
Definition LL a := liv (jw a) kth. Definition LL' a := liv (jw a) kth'. Definition LH' a := ldD a [jP; v 6; v 7; v 14; v 14] (v 14).
Definition z1_ := cg_ (iv_ (LH' 0)) (iv_ (LH' 1)) (refl_ n_cell (arr (hom (v 5) jP) (v 6) (v 7)) (v 14)).
Definition z2_ := cg_ (LL' 0) (LL' 1) z1_.
Definition z3_ := cg_ (iv_ (LL 0)) (iv_ (LL 1)) z2_.
Definition z4_ := cg_ (LH 0) (LH 1) z3_.
Lemma z4_ok : ok_tm name T (ctx_of U4l) z4_ (eqv (arr (hom (v 5) jP) (v 6) (v 7)) (v 11) (v 14)). Proof. apply ctm_sound. vmc. Qed.
