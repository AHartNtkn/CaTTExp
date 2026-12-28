(* A factorisation of the image in E gives a factorisation in the base change (`factor_base` in FactorBaseAll.v). *)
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
From CaTTExp Require Import Core.BaseChange.ComposeLadders.
(* the cell at the bottom from the one at the top *)
Definition Dso : list (Ty name) := firstn 19 Dhc ++ [cz 7 11; lty (lde (v 0) (v 1) (v 17) (v 19) (e01 2 7 8) (e01 4 11 12) (v 20))].
Definition zso := lde (v 0) (v 1) (v 17) (v 19) (e01 2 7 8) (e01 4 11 12) (v 20).
Definition so0 := (cz 7 11, v 19, c3 7 9 11 13 15).
Definition so1 := (lty zso, v 20, hcg (hargs xh yh zso (v 18) (uH Dso so0 (Row 0 21)))).
Lemma so_ok : ok_ctx name T (ctx_of Dso) * ok_tm name T (ctx_of Dso) (uH Dso so0 (Row 0 21)) (tH so0) * ok_tm name T (ctx_of Dso) (uH Dso so1 (Row 0 21)) (tH so1). Proof. split; [split|]; [apply closed_sound|apply ctm_sound|apply ctm_sound]; vmc. Qed.
Definition q_so (x y z : led) f := let l := firstn 18 (hargs x y z f f) ++ [f; lr' z; lw z] in Build_hq x y z f (uH Dso so0 l) (uH Dso so1 l).
(* w ≡ hcg κ1 κ2 from other forms of the three *)
Definition Dhv := Dh1 ++ [lty xh; eqv (lty xh) (v 14) (v 23); lty yh; eqv (lty yh) (v 16) (v 25); lty zh; eqv (lty zh) (v 21) (v 27)].
Definition hv0 := (lty zh, v 27, hcg (hargs (seta xh (v 23)) (seta yh (v 25)) zh (v 18) (v 20))).
Lemma hv_ok : ok_ctx name T (ctx_of Dhv) * ok_tm name T (ctx_of Dhv) (uH Dhv hv0 (Row 0 29)) (tH hv0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* r from μ and κ: W, E, X, p, n, u, e, A, w, m, μ, k, κ *)
Definition DRR : list (Ty name) := let P i := comp (v 0) (v 1) (v i) (v 2) (v 3) in let H i j := arr (ob 0 2) (P i) (P j) in
  [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; cl 0 1 4 5; cl 0 1 5 6; cl 0 1 4 6; eqv (cl 0 1 4 6) (cc 0 1 4 5 7 6 8) (v 9); H 5 6; eqv (H 5 6) (whisker (v 0) (v 1) (v 5) (v 6) (v 8) (v 2) (v 3)) (v 11)].
Definition BRR := let P i := comp (v 0) (v 1) (v i) (v 2) (v 3) in
  eqv (arr (ob 0 2) (P 4) (P 6)) (whisker (v 0) (v 1) (v 4) (v 6) (v 9) (v 2) (v 3)) (comp2 (v 0) (v 2) (P 4) (P 5) (whisker (v 0) (v 1) (v 4) (v 5) (v 7) (v 2) (v 3)) (P 6) (v 11)).
Definition RR l := match BRR with eqv B x y => coh_ n_cell (ctx_of DRR) (eqv B x y) (list_sub l) | _ => v 0 end.
(* between k and w ▹ p: the square with the cells r and μ⁻¹ ▹ p *)
Definition Dmi := DRR ++ [BRR; eqv BRR (RR (Row 0 13)) (v 13)].
Definition rfl_ a b x := eqn a b x x (refl_ n_cell (hom a b) x).
Definition idl_ (i : arw) := lce i i (refl_ n_cell (arty i) (ai i)).
Definition Dsy2 : list (Ty name) := [star; star; ob 0 1; ob 0 1; cz 2 3; cz 2 3; eqv (cz 2 3) (v 4) (v 5)].
Definition sy2 a b f g x y p := under Dsy2 (cz 2 3) (v 5) (v 4) [a; b; f; g; x; y; p].
Definition q_mi (W E X p n u e A w m mu k ka r rh : Tm name) := let P := mp E X p in let x := wh (aw W E n u A) P in let y := wh (aw W E u e w) P in let z := wh (aw W E n e m) P in let k' := aw W X (as_ y) (at_ y) k in
  let mi := sy2 W E n e (comp2 W E n u A e w) m mu in
  let X_ := idl_ x in let Y_ := lce k' y (sy2 W X (as_ y) (at_ y) (ai y) k ka) in let Z_ := idl_ z in let f := r in let f' := wf (aw W E n u A) (aw W E u e w) (aw W E n e m) mi P in (X_, Y_, Z_, f, f').
Definition mi0 := let '(x, y, z, f, f') := q_mi (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) in Hof x y z f f'.
Lemma mi_ok : ok_ctx name T (ctx_of Dmi) * ok_tm name T (ctx_of Dmi) (uH Dmi mi0 (Row 0 15)) (tH mi0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* The arrow m = l1·? from the factorisation of its image in E.
   0-4 E S p X i, 5 W, 6 7 8 a b c; 9 l1 and 10-15 its components; 16 m and 17-22 its components; 23 k, 24 : β ≡ β1·k;
   25 26 a ▹ up ≡ uE, 27 28 b ▹ up ≡ vE, 29 30 l1 ▹ up in this form *)
Definition HE f g := arr (hom (v 5) (v 0)) f g.
Definition sa_ := eqn (v 5) (v 0) (aup a6) (v 25) (v 26). Definition sb_ := eqn (v 5) (v 0) (aup a7) (v 27) (v 28). Definition sc_ := rfl_ (v 5) (v 0) (aup a8).
Definition A1L := lde (v 5) (v 0) (v 10) (v 29) sa_ sb_ (v 30).
Definition YC0l := firstn 6 ALl ++ [hom (v 5) jP; hom (v 5) jP; hom (v 5) jP] ++ blk a6 a7 9 ++ blk a6 a8 16 ++
  [tyD a7 a8; eqv (tyD a6 a8) (v 19) (mD_ (adn a6) (adn a7) (adn a8) (v 12) (v 23)); hom (v 5) (v 0); eq_ty sa_; hom (v 5) (v 0); eq_ty sb_; HE (v 25) (v 27); lty A1L].
Definition cdl W S r (a b : eq_ (K := name)) := let c := cdt W S r a b in let H := lsph W S a b in lde W S r c a b (refl_ n_cell H c).
Definition MEL := cdl (v 5) (v 0) (v 17) sa_ sc_. Definition mE := lr' MEL.
Definition L1T := lthn (Kt a6 a7 (v 10) (v 12) (v 14)) (lpo A1L dp). Definition MT := lthn (Kt a6 a8 (v 17) (v 19) (v 21)) (lpo MEL dp).
Definition K2S := cdl (v 5) (v 1) (ai (wh (Adn a7 a8 (v 23)) di)) (thn (turn (mce (lf a7))) (post_ sb_ dp)) (thn (turn (mce (lf a8))) (post_ sc_ dp)). Definition kS := lr' K2S.
Definition q1_ := q_so L1T K2S MT (Fdn (v 12) (v 23) (v 19) (v 24)). Definition rE := hF' q1_.
Definition trE := (cz 7 11).
(* 31 w, 32 μ, 33 κ, 34 ρ : a factorisation in E *)
Definition cE := aup a8.
Definition RE w mu ka := RR [v 5; v 0; v 1; v 2; v 25; v 27; cE; v 29; w; mE; mu; kS; ka].
Definition tyrE := subst_ty BRR (list_sub [v 5; v 0; v 1; v 2; v 25; v 27; cE; v 29; v 0; mE; v 0; kS; v 0]).
Definition YCl := YC0l ++ [HE (v 27) cE; eqv (HE (v 25) cE) (comp2 (v 5) (v 0) (v 25) (v 27) (v 29) cE (v 31)) mE;
  eqv (arr (hom (v 5) (v 1)) (comp (v 5) (v 0) (v 27) (v 1) (v 2)) (comp (v 5) (v 0) cE (v 1) (v 2))) (whisker (v 5) (v 0) (v 27) cE (v 31) (v 1) (v 2)) kS; eqv tyrE (RE (v 31) (v 32) (v 33)) rE].
Definition YC := ctx_of YCl.
Definition mi_ := sy2 (v 5) (v 0) (v 25) cE (comp2 (v 5) (v 0) (v 25) (v 27) (v 29) cE (v 31)) mE (v 32).
Definition q3_ := let l := [v 5; v 0; v 1; v 2; v 25; v 27; cE; v 29; v 31; mE; v 32; kS; v 33; rE; v 34] in
  let '(x, y, z, f, f') := q_mi (v 5) (v 0) (v 1) (v 2) (v 25) (v 27) cE (v 29) (v 31) mE (v 32) kS (v 33) rE (v 34) in Build_hq x y z f f' (uH Dmi mi0 l).
Definition WL := cdl (v 5) (v 0) (v 31) (turn sb_) (turn sc_). Definition al2 := lr' WL.
Definition q2_ := q_so (tn A1L) WL (tn MEL) mi_. Definition f2_ := hF' q2_.
Definition qT := q_th (q_th q1_ q3_) (q_po q2_ dp).
(* back at the ends of κ: 0 W 1 E 2 S 3 p; 4 5 f f' : W → E, 6 7 their other forms, 8 9 : f ≡ 6, f' ≡ 7; 10 h, 11 : h ≡ f ▹ p; 12 h', 13; 14 α, 15 ℓ, 16; 17 β, 18 *)
Definition ep1 := eqn (v 0) (v 1) (v 4) (v 6) (v 8). Definition ep2 := eqn (v 0) (v 1) (v 5) (v 7) (v 9).
Definition pbp := mpv 1 2 3. Definition cfp i := comp (v 0) (v 1) (v i) (v 2) (v 3).
Definition eh1 := eqn (v 0) (v 2) (v 10) (cfp 4) (v 11). Definition eh2 := eqn (v 0) (v 2) (v 12) (cfp 5) (v 13).
Definition HWE i j := arr (ob 0 1) (v i) (v j).
Definition Lep := lde (v 0) (v 1) (v 14) (v 15) ep1 ep2 (v 16).
Definition LK := lde (v 0) (v 2) (v 17) (ai (wh (vaw 0 1 4 5 14) pbp)) eh1 eh2 (v 18).
Definition Dbk : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eq_ty ep1; eq_ty ep2; ob 0 2; eq_ty eh1; ob 0 2; eq_ty eh2; HWE 4 5; HWE 6 7; lty Lep; arr (ob 0 2) (v 10) (v 12); lty LK].
Definition bkp (h e : eq_ (K := name)) x := path h [post_ e pbp; rfl_ (v 0) (v 2) x; post_ (turn e) pbp].
Definition be0 := let e := eqn (v 0) (v 1) (v 4) (v 5) (v 6) in let h := eqn (v 0) (v 2) (v 7) (cfp 4) (v 8) in (eq_ty h, v 8, pf (bkp h e (cfp 5))).
Definition bkL := lthn (lthn (lthn LK (lpo Lep pbp)) (idl_ (wh (vaw 0 1 6 7 15) pbp))) (lpo (tn Lep) pbp).
Definition Dbe : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5); ob 0 2; eqv (ob 0 2) (v 7) (cfp 4)].
Definition bea (h e : eq_ (K := name)) p := uH Dbe be0 [from e; to e; cod_ p; tm p; lhs e; rhs e; pf e; lhs h; pf h].
Definition be2 := bea eh2 ep2 pbp.
Lemma be_ok : ok_ctx name T (ctx_of Dbe) * ok_tm name T (ctx_of Dbe) (uH Dbe be0 (Row 0 9)) (tH be0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* over any ladders: 0 W 1 S; 2 h 3 h' 4 β; 5 f 6, 7 f' 8, 9 r 10; 11 u 12 s, 13 u' 14 t, 15 ℓ 16; 17 s' 18 : s' ≡ s⁻¹, 19 t' 20, 21 the ladder back 22; 23 24 and 25 26 the ends *)
Definition Dcn : list (Ty name) := let s := e01 3 5 6 in let s' := e01 5 3 7 in [star; star; ob 0 1; ob 0 1; eq_ty (e01 2 3 4); ob 0 1; eq_ty s; eq_ty s'; eqt_ s' (turn s)].
Definition dbl (h s s' : eq_ (K := name)) := path h [s; rfl_ (from s) (to s) (rhs s); s'].
Definition cn0 := let h := e01 2 3 4 in (eq_ty h, v 4, pf (dbl h (e01 3 5 6) (e01 5 3 7))).
Lemma cn_ok : ok_ctx name T (ctx_of Dcn) * ok_tm name T (ctx_of Dcn) (uH Dcn cn0 (Row 0 9)) (tH cn0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition cnn (h s s' : eq_ (K := name)) p := uH Dcn cn0 [from h; to h; lhs h; rhs h; pf h; rhs s; pf s; pf s'; p].
Definition kK := lde (v 0) (v 1) (v 4) (v 9) (e01 2 5 6) (e01 3 7 8) (v 10). Definition kX := lde (v 0) (v 1) (v 9) (v 15) (e01 5 11 12) (e01 7 13 14) (v 16). Definition kY := lde (v 0) (v 1) (v 15) (v 9) (e01 11 5 17) (e01 13 7 19) (v 21).
Definition kwa := cnn (ls kK) (ls kX) (ls kY) (v 18). Definition kwb := cnn (lt_ kK) (lt_ kX) (lt_ kY) (v 20).
Definition around (k x y : led) := lthn (lthn (lthn k x) (idl_ (to_ x))) y.
Definition Dkb : list (Ty name) := [star; star; ob 0 1; ob 0 1; cz 2 3; ob 0 1; eq_ty (e01 2 5 6); ob 0 1; eq_ty (e01 3 7 8); cz 5 7; lty kK; ob 0 1; eq_ty (e01 5 11 12); ob 0 1; eq_ty (e01 7 13 14); cz 11 13; lty kX;
  eq_ty (e01 11 5 17); eqt_ (e01 11 5 17) (turn (e01 5 11 12)); eq_ty (e01 13 7 19); eqt_ (e01 13 7 19) (turn (e01 7 13 14)); lty kY; lsw kY (tn kX) (v 18) (v 20);
  lsa kK (around kK kX kY); eqv (lsa kK (around kK kX kY)) (v 23) kwa; lsb kK (around kK kX kY); eqv (lsb kK (around kK kX kY)) (v 25) kwb].
Definition kb0 := (lty kK, ltr kK (around kK kX kY) (v 23) (v 25), v 10).
Lemma kb_ok : ok_ctx name T (ctx_of Dkb) * ok_tm name T (ctx_of Dkb) (uH Dkb kb0 (Row 0 27)) (tH kb0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* a ladder back, then p *)
Definition Dps : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5)].
Definition ps0 := let e := eqn (v 0) (v 1) (v 4) (v 5) (v 6) in eqt_ (post_ (turn e) pbp) (turn (post_ e pbp)).
Definition psc (e : eq_ (K := name)) p := uH Dps (match ps0 with eqv A x y => (A, x, y) | _ => (star, v 0, v 0) end) [from e; to e; cod_ p; tm p; lhs e; rhs e; pf e].
Definition Dlp : list (Ty name) := [star; star; star; ob 1 2; ob 0 1; ob 0 1; HWE 4 5; ob 0 1; eqv (ob 0 1) (v 4) (v 7); ob 0 1; eqv (ob 0 1) (v 5) (v 9); HWE 7 9; lty (lde (v 0) (v 1) (v 6) (v 11) (e01 4 7 8) (e01 5 9 10) (v 12))].
Definition lp0 := let x := lde (v 0) (v 1) (v 6) (v 11) (e01 4 7 8) (e01 5 9 10) (v 12) in let l := lpo (tn x) pbp in let r := tn (lpo x pbp) in (lty l, lw l, ltr l r (psc (ls x) pbp) (psc (lt_ x) pbp)).
Lemma lp_ok : ok_ctx name T (ctx_of Dlp) * ok_tm name T (ctx_of Dlp) (uH Dlp lp0 (Row 0 13)) (tH lp0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* the end cells are the canonical ones *)
Definition Dwc : list (Ty name) := Dbe. 
Definition wc0 := let e := eqn (v 0) (v 1) (v 4) (v 5) (v 6) in let h := eqn (v 0) (v 2) (v 7) (cfp 4) (v 8) in let s' := post_ (turn e) pbp in (eqt_ h (bkp h e (cfp 5)), bea h e pbp, cnn h (post_ e pbp) s' (psc e pbp)).
Lemma wc_ok : ok_tm name T (ctx_of Dwc) (uH Dwc wc0 (Row 0 9)) (tH wc0). Proof. apply ctm_sound; vmc. Qed.
Definition wcc (h e : eq_ (K := name)) p := uH Dwc wc0 [from e; to e; cod_ p; tm p; lhs e; rhs e; pf e; lhs h; pf h].
Definition bkw (K L : led) p := let e1 := ls L in let e2 := lt_ L in let x := lpo L p in let y := lpo (tn L) p in
  uH Dkb kb0 [lW K; lS K; lhs (ls K); lhs (lt_ K); lr K; rhs (ls K); pf (ls K); rhs (lt_ K); pf (lt_ K); lr' K; lw K; rhs (ls x); pf (ls x); rhs (lt_ x); pf (lt_ x); lr' x; lw x;
    pf (ls y); psc e1 p; pf (lt_ y); psc e2 p; lw y; uH Dlp lp0 [lW L; lS L; cod_ p; tm p; lhs e1; lhs e2; lr L; rhs e1; pf e1; rhs e2; pf e2; lr' L; lw L]; bea (ls K) e1 p; wcc (ls K) e1 p; bea (lt_ K) e2 p; wcc (lt_ K) e2 p].
(* the components of the second arrow, and κ as a composite *)
Definition wea a s := bea (turn (mce (lf a))) s dp.
Definition qE := q_ed qT (Kt a6 a7 (v 10) (v 12) (v 0)) (Kt a7 a8 al2 (v 23) (v 0)) (Kt a6 a8 (v 17) (v 19) (v 0)) (wea a6 sa_) (wea a7 sb_) (wea a8 sc_).
Definition ka2 := lw (hY qE).
Definition K1_ := Kt a6 a7 (v 10) (v 12) (v 14). Definition K3_ := Kt a6 a8 (v 17) (v 19) (v 21).
Definition rho2 := uH Dhv hv0 (qa qE ++ [v 14; bkw K1_ A1L dp; ka2; refl_ n_cell (tyK a7 a8 al2 (v 23)) ka2; v 21; bkw K3_ MEL dp]).
Definition trho2 := eqv (tyK a6 a8 (v 17) (v 19)) (v 21) (kk12 (v 10) (v 12) (v 14) al2 (v 23) ka2 (v 17) f2_ (v 19) (v 24)).
