(* An arrow of the base change moved along equations at its ends, with its components. *)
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
Definition csp a b f g x y p := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)] (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 4) [a; b; f; g; x; y; p].
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.CoverPoints Core.PullUnit Core.PointIsLift.
(* The third value of point_is. dp, di: the maps to S; m = [e, x, c]; hth : m ≡ f *)
Definition ep := mpv 0 1 2. Definition ei := mpv 3 1 4.
Definition em : map_ (K := name) := hsm.
(* for M : m ≡ f into P: mce m ≡ (M ▹ up ▹ p) · mce f · (M ▹ down ▹ i)⁻¹ *)
Definition natM (m f : map_ (K := name)) (M : eq_ (K := name)) := path (post_ (post_ M jup) ep) [mce f; turn (post_ (post_ M jdn) ei)].
(* over generic W, P, S, E, X: 0 W 1 P 2 E 3 S 4 X 5 up 6 p 7 dn 8 i, 9 z : up ; p ≡ dn ; i replaced by m ≡ m′ in calc *)
Definition nat_t (m f : map_ (K := name)) (M : eq_ (K := name)) : Tm name :=
  let up := jup in let dn := jdn in
  calc [(0, true, assoc m up ep); (1, true, pre_ m jcl); (2, false, assoc m dn ei); (0, true, post_ (post_ M up) ep); (4, true, assoc f up ep); (5, true, pre_ f jcl); (6, false, assoc f dn ei)]
   [(1, 5, post_ M (cmp up ep), (fun g s => path (turn (g 0)) [g 3; g 4]), 
       let E0 := eqn (v 0) (v 1) (v 4) (v 5) (v 6) in let J := mpv 1 2 7 in let B := mpv 2 3 8 in let L := post_ E0 (cmp J B) in let R := path (turn (assoc (mpv 0 1 4) J B)) [post_ (post_ E0 J) B; assoc (mpv 0 1 5) J B] in
       under [star; star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 4) (v 5); ob 1 2; ob 2 3] (eq_ty L) (pf L) (pf R) [from M; to M; cod_ up; cod_ ep; lhs M; rhs M; pf M; tm up; tm ep]);
    (2, 6, post_ M (cmp dn ei), (fun g s => path (turn (g 1)) [s 0; g 5]), 
       let E0 := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in let K0 := eqn (v 1) (v 2) (v 6) (v 7) (v 8) in let L := post_ E0 (mpv 1 2 7) in
       let R := path (turn (pre_ (mpv 0 1 3) K0)) [post_ E0 (mpv 1 2 6); pre_ (mpv 0 1 4) K0] in
       under [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 1 2; ob 1 2; eqv (ob 1 2) (v 6) (v 7)] (eq_ty L) (pf L) (pf R) [from M; to M; to jcl; lhs M; rhs M; pf M; lhs jcl; rhs jcl; pf jcl]);
    (3, 7, post_ (post_ M dn) ei, (fun g s => path (g 2) [s 1; turn (g 6)]), PointValues.popo M dn ei)]
   (fun g s => path (g 0) [g 1; turn (g 2)]) (fun g s => path (g 3) [path (g 4) [g 5; turn (g 6)]; turn (s 2)]).
(* tested over: 0-4, 5 W, 6 m, 7 f, 8 M *)
Definition natD := ctx_of [star; star; ob 0 1; star; ob 3 1; star; hom (v 5) jP; hom (v 5) jP; eqv (hom (v 5) jP) (v 6) (v 7)].
Definition nm := mp (v 5) jP (v 6). Definition nf := mp (v 5) jP (v 7). Definition nM : eq_ (K := name) := eqn (v 5) jP (v 6) (v 7) (v 8).
Lemma nat_ok : ok_tm name T natD (nat_t nm nf nM) (eqt_ (mce nm) (natM nm nf nM)). Proof. apply ctm_sound. vmc. Qed.
(* a · b · c · d · e ≡ a · (b · c · d) · e *)
Definition flt (a b c d e : eq_ (K := name)) : Tm name := let X i j k := eqn (v 0) (v 1) (v i) (v j) (v k) in let A := X 2 3 4 in let B := X 3 5 6 in let C := X 5 7 8 in let D0 := X 7 9 10 in let E0 := X 9 11 12 in
  let L := path A [B; C; D0; E0] in under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5); ob 0 1; eqv (ob 0 1) (v 5) (v 7); ob 0 1; eqv (ob 0 1) (v 7) (v 9); ob 0 1; eqv (ob 0 1) (v 9) (v 11)]
   (eq_ty L) (pf L) (pf (path A [path B [C; D0]; E0])) [from a; to a; lhs a; rhs a; pf a; rhs b; pf b; rhs c; pf c; rhs d; pf d; rhs e; pf e].
Definition hslN := path (post_ hue ep) [mce hf_; turn (post_ hux ei)].
Definition fltS := flt (post_ hue ep) (assoc hf_ jup ep) (pre_ hf_ jcl) (turn (assoc hf_ jdn ei)) (turn (post_ hux ei)).
Definition fltL := flt (post_ hl6 ep) (assoc em jup ep) (pre_ em jcl) (turn (assoc em jdn ei)) (turn (post_ hl7 ei)).
Definition lsF := path (post_ hl6 ep) [assoc em jup ep; pre_ em jcl; turn (assoc em jdn ei); turn (post_ hl7 ei)].
Definition ct3' a b f g x y z p q := under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 2) (v 3); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5); eqv (eqv (ob 0 1) (v 2) (v 3)) (v 5) (v 6)] (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6) [a; b; f; g; x; y; z; p; q].
Definition jne (x y z : eq_ (K := name)) p q := ct3' (from x) (to x) (lhs x) (rhs x) (pf x) (pf y) (pf z) p q.
(* (e⁻¹ ▹ p) · (e′ ▹ p) ≡ (e ▹ p)⁻¹ · (e′ ▹ p) *)
Definition tpo (e e' : eq_ (K := name)) (p : map_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in let E1 := eqn (v 0) (v 1) (v 2) (v 5) (v 6) in let P := mpv 1 7 8 in let L := path (post_ (turn E0) P) [post_ E1 P] in
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 2) (v 5); star; ob 1 7] (eq_ty L) (pf L) (pf (path (turn (post_ E0 P)) [post_ E1 P])) [from e; to e; lhs e; rhs e; pf e; rhs e'; pf e'; cod_ p; tm p].
(* the agreement that a cell M : m ≡ f gives, when its composites are the given ones (u, w) *)
Definition Kt (M : eq_ (K := name)) (u w : Tm name) : Tm name :=
  calc [(0, true, post_ hue ep); (1, true, mce hf_); (2, false, post_ hux ei); (0, true, post_ hl6 ep); (3, true, post_ hl7 ei)]
   [(4, 1, post_ (path (turn hl6) [hue]) ep, (fun g s => path (turn (g 3)) [g 0]), jne (post_ (path (turn hl6) [hue]) ep) (path (post_ (turn hl6) ep) [post_ hue ep]) (path (turn (post_ hl6 ep)) [post_ hue ep]) (postN [turn hl6; hue] ep) (tpo hl6 hue ep));
    (5, 2, post_ (path (turn hl7) [hux]) ei, (fun g s => path (turn (g 4)) [g 2]), jne (post_ (path (turn hl7) [hux]) ei) (path (post_ (turn hl7) ei) [post_ hux ei]) (path (turn (post_ hl7 ei)) [post_ hux ei]) (postN [turn hl7; hux] ei) (tpo hl7 hux ei));
    (4, 1, post_ (post_ M jup) ep, (fun g s => s 0), po2 (post_ M jup) (path (turn hl6) [hue]) u ep);
    (5, 2, post_ (post_ M jdn) ei, (fun g s => s 1), po2 (post_ M jdn) (path (turn hl7) [hux]) w ei);
    (4, 5, mce em, (fun g s => path (s 2) [g 1; turn (s 3)]), nat_t em hf_ M);
    (0, 3, hc, (fun g s => path (g 3) [s 4; turn (g 4)]), jne hc lsF (path (post_ hl6 ep) [mce em; turn (post_ hl7 ei)]) (ls_ (Row 0 5) hsg) fltL);
    (0, 3, hsl, (fun g s => path (g 0) [g 1; turn (g 2)]), fltS)]
   (fun g s => s 5) (fun g s => s 6).
(* over generic M : m ≡ f with cells u, w *)
Definition KtD := ctx_of (PIl ++ [eqv (hom (v 5) jP) (tm em) (v 9); eqt_ (post_ (eqn (v 5) jP (tm em) (v 9) (v 13)) jup) (path (turn hl6) [hue]); eqt_ (post_ (eqn (v 5) jP (tm em) (v 9) (v 13)) jdn) (path (turn hl7) [hux])]).
Lemma KtD_ok : ok_ctx name T KtD. Proof. apply closed_sound. vmc. Qed.
Lemma Kt_ok : ok_tm name T KtD (Kt (eqn (v 5) jP (tm em) (v 9) (v 13)) (v 14) (v 15)) (eqt_ hc hsl). Proof. apply ctm_sound. vmc. Qed.
From CaTTExp Require Import Core.CircleLoops Core.CellsByPoints.
(* the third value at hth, over PIe *)
Definition Phi0 := Kt hth hv6 hv7.
Lemma Phi0_ok : ok_tm name T (ctx_of PIe) Phi0 (eqt_ hc hsl). Proof. apply ctm_sound. vmc. Qed.
(* 0-4 the base change, 5 the unit cell, 6 7 its values, 8 W, 9 e, 10 x, 11 f, 12 e ≡ f ; up, 13 x ≡ f ; down; then 14 c and 15 the condition, turned *)
Definition jm c K := Row 0 5 ++ [v 8; v 9; v 10; c; v 11; v 12; v 13; K; v 5; v 6; v 7].
Definition Pjl : list (Ty name) := let s := list_sub (Row 0 5) in [star; star; ob 0 1; star; ob 3 1; eq_ty (mep 5); eqt_ (post_ (mep 5) jup) (jRk jb6 jup); eqt_ (post_ (mep 5) jdn) (jRk jb7 jdn); star; ob 8 0; ob 8 3; hom (v 8) jP;
  subst_ty (eq_ty hue) (list_sub (jm (v 0) (v 0))); subst_ty (eq_ty hux) (list_sub (jm (v 0) (v 0)))].
Definition Pj := ctx_of Pjl.
Definition cTy := subst_ty (eq_ty hc) (list_sub (jm (v 0) (v 0))). Definition cSt := subst_tm (pf hsl) (list_sub (jm (v 0) (v 0))).
Lemma Pj_ok : ok_ctx name T Pj. Proof. apply closed_sound. vmc. Qed.
Lemma cSt_ok : ok_tm name T Pj cSt cTy. Proof. apply ctm_sound. vmc. Qed.
Definition hcs c := eqn (v 8) (v 1) (comp (v 8) (v 0) (v 9) (v 1) (v 2)) (comp (v 8) (v 3) (v 10) (v 1) (v 4)) c.
(* K turned *)
Definition csp' x y p := csp (v 8) (v 1) (lhs (hcs x)) (rhs (hcs x)) x y p.
Definition Phi c Kb := subst_tm Phi0 (list_sub (jm c (csp' cSt c Kb))).
Definition ct5 x y z p q := ct3' (v 8) (v 1) (lhs (hcs x)) (rhs (hcs x)) x y z p q.
Definition rfc0 := refl_ n_cell cTy cSt.
Definition dlt := Phi cSt rfc0.
Definition Mot := eqv (eqv cTy (v 14) cSt) (Phi (v 14) (v 15)) (ct5 (v 14) cSt cSt (csp' cSt (v 14) (v 15)) dlt).
Definition Pj2 := extend (extend Pj cTy) (eqv cTy cSt (v 14)).
Definition Dbse : list (Ty name) := let H := eqv (ob 0 1) (v 2) (v 3) in [star; star; ob 0 1; ob 0 1; H; H; eqv H (v 4) (v 5)].
Definition tbse := let H := eqv (ob 0 1) (v 2) (v 3) in ct3' (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) (v 5) (csp (v 0) (v 1) (v 2) (v 3) (v 4) (v 4) (refl_ n_cell H (v 4))) (v 6).
Definition bse0 := let H := eqv (ob 0 1) (v 2) (v 3) in under Dbse (eqv H (v 4) (v 5)) (v 6) tbse (Row 0 7).
Definition abse d := [v 8; v 1; lhs (hcs cSt); rhs (hcs cSt); cSt; cSt; d].
Definition bse := sub_ bse0 (abse dlt).
Lemma Dbse_ok : ok_ctx name T (ctx_of Dbse). Proof. apply closed_sound. vmc. Qed.
Lemma bse0_ok : ok_tm name T (ctx_of Dbse) bse0 (eqv (eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 5)) (v 6) tbse). Proof. apply ctm_sound. vmc. Qed.
Lemma Pj2_ok : ok_ctx name T Pj2. Proof. apply closed_sound. vmc. Qed.
Lemma dlt_ok : ok_tm name T Pj dlt (eqv cTy cSt cSt). Proof. apply ctm_sound. vmc. Qed.
Lemma abse_ok d : ok_tm name T Pj d (eqv cTy cSt cSt) -> ok_sub name T Pj (list_sub (abse d)) (ctx_of Dbse).
Proof. intros dd. apply (args_known _ _ [6]); [vmc|]. split; [exact dd|exact tt]. Qed.
Lemma bse_ok : ok_tm name T Pj bse (at_refl n_cell Pj cTy cSt Mot).
Proof. exact (put _ _ _ _ _ _ Dbse_ok (abse_ok dlt dlt_ok) bse0_ok ltac:(vmc)). Qed.
Lemma Mot_ok : ok_ty name T (motive_ctx Pj cTy cSt) Mot. Proof. apply tyck. apply closed_sound. vmc. Qed.
Definition PhJ c Kb := InductionEvery.J n_cell Pj cTy cSt Mot (list_sub (Row 0 14)) bse c Kb.
