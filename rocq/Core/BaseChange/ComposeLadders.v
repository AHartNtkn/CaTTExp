(* The components of a composite of two arrows are the composites of their components (`composite_exact`). *)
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
(* Two composable arrows of ladders side by side: 0 W 1 S; 2 a 3 b 4 c; 5 r1 : a → b, 6 r2 : b → c; 7 a', 8; 9 b', 10; 11 c', 12; 13 r1', 14; 15 r2', 16; 17 r12, 18 : r12 ≡ r1·r2; 19 r12', 20 *)
Definition e01 x y c := eqn (v 0) (v 1) (v x) (v y) (v c).
Definition c3 a b c x y := comp2 (v 0) (v 1) (v a) (v b) (v x) (v c) (v y).
Definition cz a b := arr (ob 0 1) (v a) (v b).
Definition Dhc : list (Ty name) := let ea := e01 2 7 8 in let eb := e01 3 9 10 in let ec := e01 4 11 12 in
  [star; star; ob 0 1; ob 0 1; ob 0 1; cz 2 3; cz 3 4; ob 0 1; eq_ty ea; ob 0 1; eq_ty eb; ob 0 1; eq_ty ec; cz 7 9; lty (lde (v 0) (v 1) (v 5) (v 13) ea eb (v 14)); cz 9 11; lty (lde (v 0) (v 1) (v 6) (v 15) eb ec (v 16));
   cz 2 4; eqv (cz 2 4) (v 17) (c3 2 3 4 5 6); cz 7 11; eqv (cz 7 11) (v 19) (c3 7 9 11 13 15)].
Definition Bhc := eqv (cz 7 11) (cdt (v 0) (v 1) (v 17) (e01 2 7 8) (e01 4 11 12)) (v 19).
Definition hcl l := under Dhc Bhc (cdt (v 0) (v 1) (v 17) (e01 2 7 8) (e01 4 11 12)) (v 19) l.
Definition hargs (x y z : led) f f' := [lW x; lS x; lhs (ls x); lhs (lt_ x); lhs (lt_ y); lr x; lr y; rhs (ls x); pf (ls x); rhs (lt_ x); pf (lt_ x); rhs (lt_ y); pf (lt_ y); lr' x; lw x; lr' y; lw y; lr z; f; lr' z; f'].
Definition hcg l := under Dhc (cz 7 11) (cdt (v 0) (v 1) (v 17) (e01 2 7 8) (e01 4 11 12)) (v 19) l.
(* z is the composite of x and y *)
Definition Hty (x y z : led) f f' := eqv (lty z) (lw z) (hcg (hargs x y z f f')).
Lemma hcg_ok : ok_ctx name T (ctx_of Dhc) * ok_tm name T (ctx_of Dhc) (hcg (Row 0 21)) Bhc. Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* (l1·l2) ▹ h ≡ (l1 ▹ h)·(l2 ▹ h): 0 W 1 V; 2 a 3 b 4 c; 5 l1, 6 l2, 7 l12, 8 : l12 ≡ l1·l2; 9, 10 h *)
Definition D2a : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; cz 2 3; cz 3 4; cz 2 4; eqv (cz 2 4) (v 7) (c3 2 3 4 5 6)].
Definition tyc2 (x y z : arw) := eqv (arty z) (ai z) (comp2 (aW x) (aV x) (as_ x) (at_ x) (ai x) (at_ y) (ai y)).
Definition w1_ := vaw 0 1 2 3 5. Definition w2_ := vaw 0 1 3 4 6. Definition w12 := vaw 0 1 2 4 7.
Definition iargs (x y z : arw) f := [aW x; aV x; as_ x; at_ x; at_ y; ai x; ai y; ai z; f].
Definition Dwf : list (Ty name) := D2a ++ [star; ob 1 9].
Definition wf (x y z : arw) f h := let H := mpv 1 9 10 in let Z := wh w12 H in let X := wh w1_ H in let Y := wh w2_ H in under Dwf (arty Z) (ai Z) (comp2 (aW X) (aV X) (as_ X) (at_ X) (ai X) (at_ Y) (ai Y)) (iargs x y z f ++ [cod_ h; tm h]).
Definition ch1 := wf w1_ w2_ w12 (v 8) (mpv 1 9 10).
Lemma wf_ok : ok_ctx name T (ctx_of Dwf) * ok_tm name T (ctx_of Dwf) ch1 (tyc2 (wh w1_ (mpv 1 9 10)) (wh w2_ (mpv 1 9 10)) (wh w12 (mpv 1 9 10))). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* the ladders (l ▹ f) ▹ g ≡ l ▹ (f ; g) *)
Definition Dhas := Dwf ++ [star; ob 9 11].
Definition Hof (x y z : led) f f' := (lty z, lw z, hcg (hargs x y z f f')).
Definition uH D (h : Ty name * Tm name * Tm name) l := let '(A, a, b) := h in under D A a b l.
Definition tH (h : Ty name * Tm name * Tm name) := let '(A, a, b) := h in eqv A a b.
Definition has_ (x y z : arw) f (g h : map_ (K := name)) := Hof (las x g h) (las y g h) (las z g h) (wf (wh x g) (wh y g) (wh z g) (wf x y z f g) h) (wf x y z f (cmp g h)).
Definition has0 := has_ w1_ w2_ w12 (v 8) (mpv 1 9 10) (mpv 9 11 12).
Lemma has_ok : ok_ctx name T (ctx_of Dhas) * ok_tm name T (ctx_of Dhas) (uH Dhas has0 (Row 0 13)) (tH has0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* l ▹ e *)
Definition Dhiv := D2a ++ [star; ob 1 9; ob 1 9; eqv (ob 1 9) (v 10) (v 11)].
Definition hiv_ (x y z : arw) f (e : eq_ (K := name)) := let P := mp (from e) (to e) (lhs e) in let Q := mp (from e) (to e) (rhs e) in Hof (liv x e) (liv y e) (liv z e) (wf x y z f P) (wf x y z f Q).
Definition hiv0 := hiv_ w1_ w2_ w12 (v 8) (eqn (v 1) (v 9) (v 10) (v 11) (v 12)).
Lemma hiv_ok : ok_ctx name T (ctx_of Dhiv) * ok_tm name T (ctx_of Dhiv) (uH Dhiv hiv0 (Row 0 13)) (tH hiv0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* a composite of ladders, then a map; its inverse *)
Definition xh := lde (v 0) (v 1) (v 5) (v 13) (e01 2 7 8) (e01 3 9 10) (v 14). Definition yh := lde (v 0) (v 1) (v 6) (v 15) (e01 3 9 10) (e01 4 11 12) (v 16). Definition zh := lde (v 0) (v 1) (v 17) (v 19) (e01 2 7 8) (e01 4 11 12) (v 21).
Definition Dh1 := Dhc ++ [lty zh; Hty xh yh zh (v 18) (v 20)].
Definition Dhpo := Dh1 ++ [star; ob 1 23].
Definition hpo_ (x y z : led) f f' (h : map_ (K := name)) := Hof (lpo x h) (lpo y h) (lpo z h) (wf (fr x) (fr y) (fr z) f h) (wf (to_ x) (to_ y) (to_ z) f' h).
Definition hpo0 := hpo_ xh yh zh (v 18) (v 20) (mpv 1 23 24).
Lemma hpo_ok : ok_ctx name T (ctx_of Dhpo) * ok_tm name T (ctx_of Dhpo) (uH Dhpo hpo0 (Row 0 25)) (tH hpo0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition htn_ (x y z : led) f f' := Hof (tn x) (tn y) (tn z) f' f.
Definition htn0 := htn_ xh yh zh (v 18) (v 20).
Lemma htn_ok : ok_ctx name T (ctx_of Dh1) * ok_tm name T (ctx_of Dh1) (uH Dh1 htn0 (Row 0 23)) (tH htn0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* two such squares, one after the other. 0-22 Dh1; 23 a'' 24; 25 b'' 26; 27 c'' 28; 29 r1'' 30; 31 r2'' 32; 33 r12'' 34; 35 the ladder of r12' and 36 *)
Definition ea2 := e01 7 23 24. Definition eb2 := e01 9 25 26. Definition ec2 := e01 11 27 28.
Definition xh2 := lde (v 0) (v 1) (v 13) (v 29) ea2 eb2 (v 30). Definition yh2 := lde (v 0) (v 1) (v 15) (v 31) eb2 ec2 (v 32). Definition zh2 := lde (v 0) (v 1) (v 19) (v 33) ea2 ec2 (v 35).
Definition Dh2 := Dh1 ++ [ob 0 1; eq_ty ea2; ob 0 1; eq_ty eb2; ob 0 1; eq_ty ec2; cz 23 25; lty xh2; cz 25 27; lty yh2; cz 23 27; eqv (cz 23 27) (v 33) (c3 23 25 27 29 31); lty zh2; Hty xh2 yh2 zh2 (v 20) (v 34)].
Definition hth0 := Hof (lthn xh xh2) (lthn yh yh2) (lthn zh zh2) (v 18) (v 34).
Lemma hth_ok : ok_ctx name T (ctx_of Dh2) * ok_tm name T (ctx_of Dh2) (uH Dh2 hth0 (Row 0 37)) (tH hth0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
(* other cells at the ends *)
Definition ea3 := e01 2 7 23. Definition eb3 := e01 3 9 25. Definition ec3 := e01 4 11 27.
Definition xh3 := lde (v 0) (v 1) (v 5) (v 13) ea3 eb3 (v 0). Definition yh3 := lde (v 0) (v 1) (v 6) (v 15) eb3 ec3 (v 0). Definition zh3 := lde (v 0) (v 1) (v 17) (v 19) ea3 ec3 (v 0).
Definition Dh3 := Dh1 ++ [eq_ty ea3; eqt_ ea3 (e01 2 7 8); eq_ty eb3; eqt_ eb3 (e01 3 9 10); eq_ty ec3; eqt_ ec3 (e01 4 11 12)].
Definition seta (x : led) w := lde (lW x) (lS x) (lr x) (lr' x) (ls x) (lt_ x) w.
Definition hlt0 := Hof (seta xh3 (ltr xh3 xh (v 24) (v 26))) (seta yh3 (ltr yh3 yh (v 26) (v 28))) (seta zh3 (ltr zh3 zh (v 24) (v 28))) (v 18) (v 20).
Lemma hlt_ok : ok_ctx name T (ctx_of Dh3) * ok_tm name T (ctx_of Dh3) (uH Dh3 hlt0 (Row 0 29)) (tH hlt0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Record hq := { hX : led; hY : led; hZ : led; hF : Tm name; hF' : Tm name; hP : Tm name }.
Definition qty q := Hty (hX q) (hY q) (hZ q) (hF q) (hF' q).
Definition qa q := hargs (hX q) (hY q) (hZ q) (hF q) (hF' q) ++ [lw (hZ q); hP q].
Definition q_as x y z f g h := Build_hq (las x g h) (las y g h) (las z g h) (wf (wh x g) (wh y g) (wh z g) (wf x y z f g) h) (wf x y z f (cmp g h)) (uH Dhas has0 (iargs x y z f ++ [cod_ g; tm g; cod_ h; tm h])).
Definition q_iv x y z f (e : eq_ (K := name)) := Build_hq (liv x e) (liv y e) (liv z e) (wf x y z f (mp (from e) (to e) (lhs e))) (wf x y z f (mp (from e) (to e) (rhs e))) (uH Dhiv hiv0 (iargs x y z f ++ [to e; lhs e; rhs e; pf e])).
Definition q_po q h := let '(Build_hq x y z f f' p) := q in Build_hq (lpo x h) (lpo y h) (lpo z h) (wf (fr x) (fr y) (fr z) f h) (wf (to_ x) (to_ y) (to_ z) f' h) (uH Dhpo hpo0 (qa q ++ [cod_ h; tm h])).
Definition q_tn q := let '(Build_hq x y z f f' p) := q in Build_hq (tn x) (tn y) (tn z) f' f (uH Dh1 htn0 (qa q)).
Definition q_th q r := let '(Build_hq x y z f f' p) := q in let '(Build_hq x2 y2 z2 f2 f2' p2) := r in Build_hq (lthn x x2) (lthn y y2) (lthn z z2) f f2'
  (uH Dh2 hth0 (qa q ++ [rhs (ls x2); pf (ls x2); rhs (lt_ x2); pf (lt_ x2); rhs (lt_ y2); pf (lt_ y2); lr' x2; lw x2; lr' y2; lw y2; lr' z2; f2'; lw z2; p2])).
(* new ends: X, Y, Z are the ladders with the new cells at the ends *)
Definition q_ed q (X Y Z : led) wa wb wc := let '(Build_hq x y z f f' p) := q in Build_hq (seta X (ltr X x wa wb)) (seta Y (ltr Y y wb wc)) (seta Z (ltr Z z wa wc)) f f' (uH Dh3 hlt0 (qa q ++ [pf (ls X); wa; pf (lt_ X); wb; pf (lt_ Y); wc])).
(* an arrow a → b into P and its components *)
Definition aA a b l := aw (v 5) jP a b l.
Definition Ut a b l x w := lde (v 5) (v 0) (ai (wh (aA a b l) jup)) x (turn (rup (lf a))) (turn (rup (lf b))) w. Definition Dt a b l x w := lde (v 5) (v 3) (ai (wh (aA a b l) jdn)) x (turn (rdn (lf a))) (turn (rdn (lf b))) w.
Definition Rt a b l x y u d := ARg (aA a b l) (Ut a b l x u) (Dt a b l y d).
Definition aup a := tm (cmp (lf a) jup). Definition adn a := tm (cmp (lf a) jdn).
Definition Kt a b x y k := lde (v 5) (v 1) (ai (wh (aw (v 5) (v 3) (adn a) (adn b) y) di)) (ai (wh (aw (v 5) (v 0) (aup a) (aup b) x) dp)) (turn (mce (lf a))) (turn (mce (lf b))) k.
Definition kt a b l x y u d := ltr (Kt a b x y (v 0)) (Rt a b l x y u d) (A0f a) (A0f b).
Definition tyU a b := arr (hom (v 5) (v 0)) (aup a) (aup b). Definition tyD a b := arr (hom (v 5) (v 3)) (adn a) (adn b). Definition tyK a b x y := lty (Kt a b x y (v 0)). Definition tyH a b := arr (hom (v 5) jP) a b.
(* l with components α u β d κ w, at n *)
Definition blk a b n := [tyH a b; tyU a b; lty (Ut a b (v n) (v (n + 1)) (v 0)); tyD a b; lty (Dt a b (v n) (v (n + 3)) (v 0)); tyK a b (v (n + 1)) (v (n + 3)); eqv (tyK a b (v (n + 1)) (v (n + 3))) (kt a b (v n) (v (n + 1)) (v (n + 3)) (v (n + 2)) (v (n + 4))) (v (n + 5))].
Lemma blk_CC : map (fun A => subst_ty A (list_sub (Row 0 15))) (firstn 7 (skipn 8 (firstn 6 ALl ++ [hom (v 5) jP; hom (v 5) jP] ++ blk (v 6) (v 7) 8))) = skipn 8 CGl. Proof. vmr. Qed.
Definition Dhw := Dh1 ++ [lty xh; eqv (lty xh) (v 14) (v 23); lty yh; eqv (lty yh) (v 16) (v 25); lty zh; eqv (lty zh) (v 27) (hcg (hargs (seta xh (v 23)) (seta yh (v 25)) zh (v 18) (v 20)))].
Definition hw0 := (lty zh, v 21, v 27).
Lemma hw_ok : ok_ctx name T (ctx_of Dhw) * ok_tm name T (ctx_of Dhw) (uH Dhw hw0 (Row 0 29)) (tH hw0). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition a6 := v 6. Definition a7 := v 7. Definition a8 := v 8.
Definition mX_ f g h x y := comp2 (v 5) (v 0) f g x h y. Definition mD_ f g h x y := comp2 (v 5) (v 3) f g x h y.
Definition Aup a b x := aw (v 5) (v 0) (aup a) (aup b) x. Definition Adn a b x := aw (v 5) (v 3) (adn a) (adn b) x.
Definition Fdn b1 b2 b12 f := wf (Adn a6 a7 b1) (Adn a7 a8 b2) (Adn a6 a8 b12) f di. Definition Fup x1 x2 x12 f := wf (Aup a6 a7 x1) (Aup a7 a8 x2) (Aup a6 a8 x12) f dp.
(* κ is the composite of κ1 and κ2 *)
Definition kk12 x1 y1 k1 x2 y2 k2 x f y g := hcg (hargs (Kt a6 a7 x1 y1 k1) (Kt a7 a8 x2 y2 k2) (Kt a6 a8 x y (v 0)) (Fdn y1 y2 y g) (Fup x1 x2 x f)).
Definition XCl := firstn 6 ALl ++ [hom (v 5) jP; hom (v 5) jP; hom (v 5) jP] ++ blk a6 a7 9 ++ blk a7 a8 16 ++
  [tyU a6 a8; eqv (tyU a6 a8) (v 23) (mX_ (aup a6) (aup a7) (aup a8) (v 10) (v 17)); tyD a6 a8; eqv (tyD a6 a8) (v 25) (mD_ (adn a6) (adn a7) (adn a8) (v 12) (v 19));
   tyK a6 a8 (v 23) (v 25); eqv (tyK a6 a8 (v 23) (v 25)) (v 27) (kk12 (v 10) (v 12) (v 14) (v 17) (v 19) (v 21) (v 23) (v 24) (v 25) (v 26))].
Definition XC := ctx_of XCl.
Lemma XC_ok : ok_ctx name T XC. Proof. apply closed_sound. vmc. Qed.
(* the composite and its components *)
Definition l12 := comp2 (v 5) jP a6 a7 (v 9) a8 (v 16).
Definition rf12 := refl_ n_cell (tyH a6 a8) l12.
Definition l1_ := aA a6 a7 (v 9). Definition l2_ := aA a7 a8 (v 16). Definition l3_ := aA a6 a8 l12.
Definition aU' z := hargs (Ut a6 a7 (v 9) (v 10) (v 11)) (Ut a7 a8 (v 16) (v 17) (v 18)) (Ut a6 a8 l12 (v 23) z) (wf l1_ l2_ l3_ rf12 jup) (v 24).
Definition aD' z := hargs (Dt a6 a7 (v 9) (v 12) (v 13)) (Dt a7 a8 (v 16) (v 19) (v 20)) (Dt a6 a8 l12 (v 25) z) (wf l1_ l2_ l3_ rf12 jdn) (v 26).
Definition u12 := hcg (aU' (v 0)). Definition d12 := hcg (aD' (v 0)).
Definition qU := let z := Ut a6 a8 l12 (v 23) u12 in Build_hq (Ut a6 a7 (v 9) (v 10) (v 11)) (Ut a7 a8 (v 16) (v 17) (v 18)) z (wf l1_ l2_ l3_ rf12 jup) (v 24) (refl_ n_cell (lty z) u12).
Definition qD := let z := Dt a6 a8 l12 (v 25) d12 in Build_hq (Dt a6 a7 (v 9) (v 12) (v 13)) (Dt a7 a8 (v 16) (v 19) (v 20)) z (wf l1_ l2_ l3_ rf12 jdn) (v 26) (refl_ n_cell (lty z) d12).
Lemma ud12_ok : ok_tm name T XC l12 (tyH a6 a8) * ok_tm name T XC u12 (lty (Ut a6 a8 l12 (v 23) (v 0))) * ok_tm name T XC d12 (lty (Dt a6 a8 l12 (v 25) (v 0))). Proof. split; [split|]; apply ctm_sound; vmc. Qed.
Definition qR := let las' g h := q_as l1_ l2_ l3_ rf12 g h in
  q_th (q_th (q_th (q_th (q_tn (q_po qD di)) (las' jdn di)) (q_iv l1_ l2_ l3_ rf12 (turn jcl))) (q_tn (las' jup dp))) (q_po qU dp).
Definition qK := q_ed qR (Kt a6 a7 (v 10) (v 12) (v 0)) (Kt a7 a8 (v 17) (v 19) (v 0)) (Kt a6 a8 (v 23) (v 25) (v 0)) (A0f a6) (A0f a7) (A0f a8).
Definition k12w := uH Dhw hw0 (qa qK ++ [v 14; v 15; v 21; v 22; v 27; v 28]).
