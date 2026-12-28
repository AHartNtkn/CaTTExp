(* The lift of the universal cell of the comma of the base change: the object, the arrow, that it lies over the cell, and that it is cocartesian. *)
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
From CaTTExp Require Import Core.BaseChange.ComposeLadders Core.BaseChange.CompositeExact Core.BaseChange.FactorInto Core.BaseChange.FactorBaseAt Core.BaseChange.FactorBaseTypes Core.BaseChange.FactorBaseAll Core.BaseChange.BaseFactorisation Core.BaseChange.EqualLadders.
From CaTTExp Require Import Core.BaseChange.ImageKappa Core.BaseChange.SwapLadder Core.BaseChange.ImageFactor Core.BaseChange.LaddersOver Core.BaseChange.FactorIntoOk Core.BaseChange.FactorIntoAt Core.BaseChange.LadderSquares Core.BaseChange.BaseTriangle.
From CaTTExp Require Import Core.BaseChange.FactorBase Core.BaseChange.SameFactor Core.BaseChange.BaseFactors Core.BaseChange.FactorProblem Core.BaseChange.SameFactorBase.
From CaTTExp Require Core.BaseChange.CocartFactorisations Core.BaseChange.CocartControlA.
Module CF := CaTTExp.Core.BaseChange.CocartFactorisations.
Module CA_ := CaTTExp.Core.BaseChange.CocartControlA.
Module CU := CaTTExp.Core.BaseChange.CocartUnique.
From CaTTExp Require Import Core.BaseChange.TwoFactors Core.BaseChange.ImageFactorOk Core.BaseChange.BaseFactorisation Core.BaseChange.TwoImages Core.BaseChange.TwoImagesA Core.BaseChange.TwoImagesB Core.PointIsLift Core.PointMorphisms.
(* The arrow of the lift, over the parts that it needs. 0-4 E S p X i; 5 W, 6 q : W → P, 7 d : W → X, 8 u : q ; dn → d;
   9 T_E, 10 pr, 11 cod, 12 uni : pr ; p → cod, 13 α, 14 o : α ; p ≡ cod, 15 ℓ : pr → α, 16 c;
   17 m : W → T_E, 18 q ; up ≡ m ; pr, 19 d ; i ≡ m ; cod, 20 the cell u over S is m ◃ uni along these; 21 α_P : W → P, 22 m ; α ≡ α_P ; up, 23 d ≡ α_P ; dn, 24 what these are over S *)
Definition WP := v 5. Definition qq := mp WP jP (v 6). Definition dd := mp WP (v 3) (v 7). Definition uu_ := v 8.
Definition TE := v 9. Definition prE := v 10. Definition cdE := v 11. Definition unE := v 12. Definition aE := v 13. Definition oE := v 14. Definition lE := v 15. Definition cE_ := v 16.
Definition Ep := mpv 0 1 2. Definition Ei := mpv 3 1 4.
Definition mm := mp WP TE (v 17). Definition mAl := mp TE (v 0) aE. Definition alP := mp WP jP (v 21).
Definition eo := eqn TE (v 1) (tm (cmp mAl Ep)) cdE oE.
Definition auu := aw WP (v 3) (tm (cmp qq jdn)) (tm dd) uu_.
Definition e2_ := let r := ai (wh auu Ei) in let a := turn (mce qq) in let b := grf (cmp dd Ei) in let x := cdt WP (v 1) r a b in lde WP (v 1) r x a b (refl_ n_cell (lsph WP (v 1) a b) x).
Definition cellm := lr' e2_.
Definition eq4 := eqn WP (v 0) (tm (cmp qq jup)) (tm (cmp mm (mp TE (v 0) prE))) (v 18).
Definition eq5 := eqn WP (v 1) (tm (cmp dd Ei)) (tm (cmp mm (mp TE (v 1) cdE))) (v 19).
Definition Aa := eqn WP (v 1) (tm (cmp (cmp qq jup) Ep)) (tm (cmp mm (cmp (mp TE (v 0) prE) Ep))) (after_c WP (v 0) (tm (cmp qq jup)) TE (tm mm) prE (v 1) (v 2) (pf eq4)).
Definition muni := lwhisker WP TE (tm mm) (v 1) (tm (cmp (mp TE (v 0) prE) Ep)) cdE unE.
Definition cvlT := eqv (arr (hom WP (v 1)) (lhs Aa) (lhs eq5)) cellm (carry WP (v 1) (lhs Aa) (lhs eq5) (rhs Aa) (rhs eq5) (pf Aa) (pf eq5) muni).
Definition cvl := v 20.
Definition zP := path (assoc mm mAl Ep) [pre_ mm eo; turn eq5].
Definition eU := eqn WP (v 0) (tm (cmp mm mAl)) (tm (cmp alP jup)) (v 22). Definition eD := eqn WP (v 3) (tm dd) (tm (cmp alP jdn)) (v 23).
Definition zv := v 24. Definition zvT := eqv (eq_ty zP) (pf zP) (pf (path (post_ eU Ep) [assoc alP jup Ep; pre_ alP jcl; turn (assoc alP jdn Ei); turn (post_ eD Ei)])).
Definition Fgl : list (Ty name) := firstn 5 ALl ++ [star; hom (v 5) jP; hom (v 5) (v 3); arr (hom (v 5) (v 3)) (tm (cmp qq jdn)) (v 7); star; hom (v 9) (v 0); hom (v 9) (v 1); arr (hom (v 9) (v 1)) (tm (cmp (mp TE (v 0) prE) Ep)) cdE;
  hom (v 9) (v 0); eq_ty eo; arr (hom (v 9) (v 0)) prE aE; lift_over n_cell (v 0) (v 1) (v 2) TE prE cdE unE aE oE lE;
  hom (v 5) (v 9); eq_ty eq4; eq_ty eq5; cvlT; hom (v 5) jP; eq_ty eU; eq_ty eD; zvT].
Definition Fg := ctx_of Fgl.
Lemma Fg_ok : ok_ctx name T Fg. Proof. apply closed_sound. vmc. Qed.
(* αc, β: the components of the lifted arrow *)
Definition ell := aw TE (v 0) prE aE lE.
Definition mell := aw WP (v 0) (tm (cmp mm (mp TE (v 0) prE))) (tm (cmp mm mAl)) (lwhisker WP TE (tm mm) (v 0) prE aE lE).
Definition mkc (i : arw) (a b : eq_ (K := name)) := let x := cdt (aW i) (aV i) (ai i) a b in lde (aW i) (aV i) (ai i) x a b (refl_ n_cell (lsph (aW i) (aV i) a b) x).
Definition e6_ := mkc mell (turn eq4) eU. Definition e1_ := mkc auu (grf (cmp qq jdn)) eD.
Definition alc := lr' e6_. Definition bec := lr' e1_.
(* mm ◃ uni ≡ the cell that defines mm *)
Definition after_g := after_c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8).
Definition D3 : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 4); eqv (ob 0 1) (v 3) (v 5); cl 0 1 4 5; cl 0 1 2 3; eqv (cl 0 1 2 3) (v 9) (carry (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))].
Definition e3g := let a := turn (eqn (v 0) (v 1) (v 2) (v 4) (v 6)) in let b := turn (eqn (v 0) (v 1) (v 3) (v 5) (v 7)) in lde (v 0) (v 1) (v 8) (v 9) a b (under D3 (cl 0 1 2 3) (cdt (v 0) (v 1) (v 8) a b) (v 9) (Row 0 11)).
Definition e3_ := let l := [WP; v 1; lhs Aa; lhs eq5; rhs Aa; rhs eq5; pf Aa; pf eq5; muni; cellm; cvl] in lde WP (v 1) muni cellm (turn Aa) (turn eq5) (subst_tm (lw e3g) (list_sub l)).
(* c, as a ladder from ℓ ▹ p to uni *)
Definition D4 : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; cl 0 1 2 3; eqv (ob 0 1) (v 3) (v 4); cl 0 1 2 4; eqv (cl 0 1 2 4) (comp2 (v 0) (v 1) (v 2) (v 3) (v 5) (v 4) (arrow_of n_cell (ob 0 1) (v 3) (v 4) (v 6))) (v 7)].
Definition e4g := let a := grf (mpv 0 1 2) in let b := eqn (v 0) (v 1) (v 3) (v 4) (v 6) in lde (v 0) (v 1) (v 5) (v 7) a b (under D4 (cl 0 1 2 4) (cdt (v 0) (v 1) (v 5) a b) (v 7) (Row 0 9)).
Definition ellp := wh ell Ep.
Definition e4_ := lde TE (v 1) (ai ellp) unE (grf (mp TE (v 1) (as_ ellp))) eo (subst_tm (lw e4g) (list_sub [TE; v 1; as_ ellp; at_ ellp; cdE; ai ellp; oE; unE; cE_])).
(* (t ◃ a) ▹ h to t ◃ (a ▹ h) *)
Definition lwl (t : map_ (K := name)) (a : arw) := aw (dom t) (aV a) (tm (cmp t (a_s a))) (tm (cmp t (a_t a))) (lwhisker (dom t) (cod_ t) (tm t) (aV a) (as_ a) (at_ a) (ai a)).
Definition lwp0 t a h w := lde (dom t) (cod_ h) (ai (wh (lwl t a) h)) (ai (lwl t (wh a h))) (assoc t (a_s a) h) (assoc t (a_t a) h) w.
Definition lwp t a h := let y := lwp0 (mpv 0 1 2) (vaw 1 3 4 5 6) (mpv 3 7 8) (v 0) in lwp0 t a h (under Dat (lsph (v 0) (v 7) (ls y) (lt_ y)) (cdt (v 0) (v 7) (lr y) (ls y) (lt_ y)) (lr' y) [dom t; cod_ t; tm t; aV a; as_ a; at_ a; ai a; cod_ h; tm h]).
Definition e5_ := lwp mm ell Ep.
Definition ktot := lpath (ltrn (lpo e1_ Ei)) [e2_; ltrn e3_; ltrn (lpr mm e4_); ltrn e5_; lpo e6_ Ep].
Definition okl (x : led) := (ctm Fg (lw x) (lty x)).
Definition X_ a b f g c := eqn (K := name) (v a) (v b) (v f) (v g) (v c).
(* a composite with refl ▹ i *)
Definition rfi (f g : map_ (K := name)) := let e := turn (post_ (grf (mpv 0 1 3)) (mpv 1 2 4)) in under [star; star; star; ob 0 1; ob 1 2] (eq_ty e) (pf e) (refl_ n_cell (hom (v 0) (v 2)) (lhs e)) [dom f; cod_ f; cod_ g; tm f; tm g].
(* the first ends *)
Definition Da : list (Ty name) := [star; star; star; star; ob 2 1; ob 0 3; ob 3 2; ob 0 2; eqv (ob 0 2) (v 7) (tm (cmp (mpv 0 3 5) (mpv 3 2 6))); ob 0 1; eqv (ob 0 1) (v 9) (tm (cmp (mpv 0 2 7) (mpv 2 1 4))); eqv (ob 0 1) (v 9) (v 9); eqv (eqv (ob 0 1) (v 9) (v 9)) (v 11) (refl_ n_cell (ob 0 1) (v 9))].
Definition waL := eqn (v 0) (v 1) (v 9) (tm (cmp (mpv 0 2 7) (mpv 2 1 4))) (v 10).
Definition waR := let h := mpv 0 3 5 in let r := mpv 3 2 6 in let p := mpv 2 1 4 in let e4 := eqn (v 0) (v 2) (v 7) (tm (cmp h r)) (v 8) in let A := eqn (v 0) (v 1) (tm (cmp (mpv 0 2 7) p)) (tm (cmp h (cmp r p))) (after_c (v 0) (v 2) (v 7) (v 3) (v 5) (v 6) (v 1) (v 4) (v 8)) in
  path (X_ 0 1 9 9 11) [waL; turn (turn A); turn (pre_ h (grf (cmp r p))); turn (assoc h r p); post_ (turn e4) p].
Definition wa_ := under Da (eq_ty waL) (pf waL) (pf waR) [WP; v 1; v 0; TE; v 2; tm mm; prE; tm (cmp qq jup); pf eq4; tm (cmp (cmp qq jdn) Ei); pf (turn (mce qq)); pf (turn (post_ (grf (cmp qq jdn)) Ei)); rfi (cmp qq jdn) Ei].
(* the second ends *)
Definition Db : list (Ty name) := let h := mpv 0 2 4 in let a := mpv 2 3 5 in let p := mpv 3 1 6 in let o := eqn (v 2) (v 1) (tm (cmp a p)) (v 7) (v 8) in let e5 := eqn (v 0) (v 1) (v 9) (tm (cmp h (mpv 2 1 7))) (v 10) in let U := eqn (v 0) (v 3) (tm (cmp h a)) (v 11) (v 12) in
  let M := path (turn (post_ U p)) [path (assoc h a p) [pre_ h o; turn e5]; X_ 0 1 9 13 14] in
  [star; star; star; star; ob 0 2; ob 2 3; ob 3 1; ob 2 1; eq_ty o; ob 0 1; eq_ty e5; ob 0 3; eq_ty U; ob 0 1; eqv (ob 0 1) (v 9) (v 13); eqv (ob 0 1) (tm (cmp (mpv 0 3 11) p)) (v 13); eqv (eq_ty M) (v 15) (pf M); eqv (ob 0 1) (v 9) (v 9); eqv (eqv (ob 0 1) (v 9) (v 9)) (v 17) (refl_ n_cell (ob 0 1) (v 9))].
Definition wbL := turn (eqn (v 0) (v 1) (tm (cmp (mpv 0 3 11) (mpv 3 1 6))) (v 13) (v 15)).
Definition wbR := let h := mpv 0 2 4 in let a := mpv 2 3 5 in let p := mpv 3 1 6 in let o := eqn (v 2) (v 1) (tm (cmp a p)) (v 7) (v 8) in let e5 := eqn (v 0) (v 1) (v 9) (tm (cmp h (mpv 2 1 7))) (v 10) in let U := eqn (v 0) (v 3) (tm (cmp h a)) (v 11) (v 12) in
  path (turn (X_ 0 1 9 13 14)) [X_ 0 1 9 9 17; turn (turn e5); turn (pre_ h o); turn (assoc h a p); post_ U p].
Definition Dm : list (Ty name) := let X := X_ 0 1 in let R := path (X 2 3 4) [X 3 5 6; X 5 7 8; X 7 9 10; turn (X 11 9 12)] in let e i j := eqv (ob 0 1) (v i) (v j) in
  [star; star; ob 0 1; ob 0 1; e 2 3; ob 0 1; e 3 5; ob 0 1; e 5 7; ob 0 1; e 7 9; ob 0 1; e 11 9; e 2 11; eqv (eq_ty R) (v 13) (pf R)].
Definition wMg := let X := X_ 0 1 in let L := path (X 3 5 6) [X 5 7 8; X 7 9 10] in let R := path (turn (X 2 3 4)) [X 2 11 13; X 11 9 12] in under Dm (eq_ty L) (pf L) (pf R) (Row 0 15).
Definition wM_ := let U := post_ eU Ep in let D := post_ eD Ei in let m1 := assoc alP jup Ep in let m2 := pre_ alP jcl in let m3 := turn (assoc alP jdn Ei) in
  subst_tm wMg (list_sub [WP; v 1; lhs U; rhs U; pf U; rhs m1; pf m1; rhs m2; pf m2; rhs m3; pf m3; lhs D; pf D; pf zP; zv]).
Definition wb_ := under Db (eq_ty wbL) (pf wbL) (pf wbR) [WP; v 1; TE; v 0; tm mm; aE; v 2; cdE; oE; tm (cmp dd Ei); pf eq5; tm (cmp alP jup); pf eU; tm (cmp (cmp alP jdn) Ei); pf (post_ eD Ei); pf (mce alP); wM_; pf (grf (cmp dd Ei)); refl_ n_cell (eqv (hom WP (v 1)) (tm (cmp dd Ei)) (tm (cmp dd Ei))) (pf (grf (cmp dd Ei)))].
Definition Dl : list (Ty name) := let e i j := eqv (ob 0 1) (v i) (v j) in [star; star; ob 0 1; ob 0 1; cl 0 1 2 3; ob 0 1; e 2 5; ob 0 1; e 3 7; cl 0 1 5 7; e 2 5; e 3 7; lty (lde (v 0) (v 1) (v 4) (v 9) (X_ 0 1 2 5 10) (X_ 0 1 3 7 11) (v 0)); eqv (e 2 5) (v 6) (v 10); eqv (e 3 7) (v 8) (v 11)].
Definition lg1 := lde (v 0) (v 1) (v 4) (v 9) (X_ 0 1 2 5 6) (X_ 0 1 3 7 8) (v 0). Definition lg2 := lde (v 0) (v 1) (v 4) (v 9) (X_ 0 1 2 5 10) (X_ 0 1 3 7 11) (v 12).
Lemma Dl_ok : ok_ctx name T (ctx_of Dl) * ok_tm name T (ctx_of Dl) (ltr lg1 lg2 (v 13) (v 14)) (lty lg1). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition tK := lde WP (v 1) (ai (wh (aw WP (v 3) (tm (cmp qq jdn)) (tm (cmp alP jdn)) bec) Ei)) (ai (wh (aw WP (v 0) (tm (cmp qq jup)) (tm (cmp alP jup)) alc) Ep)) (turn (mce qq)) (turn (mce alP)) (v 0).
Definition kap := ltr tK ktot wa_ wb_.
Definition sQ := Row 0 6 ++ [v 6; v 21; alc; bec; kap].
Lemma sQ_ok : ok_sub name T Fg (list_sub sQ) AL. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
