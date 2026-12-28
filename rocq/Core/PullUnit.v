(* The universal point of a pullback is the identity.

   [lift_solved] is the cell of a lift [e, x, c] : W → X ×_S E written with the two maps of the lift:
   c ≡ (U₆ ▹ p) · assoc · (h ◃ cell) · assoc⁻¹ · (U₇ ▹ i)⁻¹, with h = [e, x, c], U₆ : e ≡ h ; up and
   U₇ : x ≡ h ; down.
   The rule for pullbacks says that lifts exist and that a loop on a map into the pullback is trivial once
   its two composites are. So [up, down, cell] : P → P is the identity ([unit_args]), by a cell whose
   composite with up is the cell U₆ of the lift ([unit_value]). *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover.
(* e⁻¹ ▹ h ≡ (e ▹ h)⁻¹ *)
Definition pstT (e : eq_ (K := name)) (h : map_ (K := name)) : Tm name := let E0 := eqn (v 0) (v 1) (v 3) (v 4) (v 5) in let H := mpv 1 2 6 in let L := post_ (turn E0) H in
  under [star; star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); ob 1 2] (eq_ty L) (pf L) (pf (turn (post_ E0 H))) [from e; to e; cod_ h; lhs e; rhs e; pf e; tm h].
(* The cell of a lift [e, x, c] into a pullback, from its two maps: c ≡ (U₆ ▹ p) · assoc · (h ◃ cell) · assoc⁻¹ · (U₇ ▹ i)⁻¹. 0-4 E S p X i; 5-8 W e x c *)
Definition lsa : Tm name := calc [(0, true, Fc); (1, true, yb); (2, false, buq yh ycl)] [(0, 3, ya, (fun g s => path (g 0) [g 1; turn (g 2)]), yAG)] (fun g s => g 0) (fun g s => path (s 0) [g 2; turn (g 1)]).
Definition lsR : eq_ (K := name) := path (post_ yU6 Fp) [assoc yh yup Fp; pre_ yh ycl; turn (assoc yh ydn Fi); turn (post_ yU7 Fi)].
Definition ybu' : Tm name := under [star; star; star; ob 0 1; ob 1 2; ob 1 2; eqv (ob 1 2) (v 4) (v 5)] (eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (comp (v 0) (v 1) (v 3) (v 2) (v 5))) (BU (v 0) (v 1) (v 3) (v 2) (v 4) (v 5) (v 6)) (pf (pre_ (mpv 0 1 3) (eqn (v 1) (v 2) (v 4) (v 5) (v 6)))) [v 5; Yo; v 1; tm yh; lhs ycl; rhs ycl; pf ycl].
Definition lsol : Tm name := calc [(0, true, post_ yU6 Fp); (1, true, assoc yh yup Fp); (2, true, pre_ yh ycl); (3, false, assoc yh ydn Fi); (4, false, post_ yU7 Fi)]
  [(0, 2, ya, (fun g s => path (g 0) [g 1]), sdq (v 6) (tm yh) (tm yup) (v 2) (pf yU6) [v 5; Yo; v 0; v 1]); (5, 3, yb, (fun g s => path (g 4) [g 3]), sdq (v 7) (tm yh) (tm ydn) (v 4) (pf yU7) [v 5; Yo; v 3; v 1]);
   (2, 3, buq yh ycl, (fun g s => g 2), ybu'); (0, 5, Fc, (fun g s => path (s 0) [s 2; turn (s 1)]), lsa)]
  (fun g s => s 3) (fun g s => path (g 0) [g 1; g 2; turn (g 3); turn (g 4)]).
Theorem lift_solved : ok_ctx name T (ctx_of LY) * ok_tm name T (ctx_of LY) lsol (eqt Fc lsR).
Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition ls_ (ps sg : list (Tm name)) := sub_ lsol (ps ++ sg ++ [nt ps 4; refl_ n_cell (hom (nt ps 3) (nt ps 1)) (nt ps 4)]).
(* the universal point of a pullback, as a map into it, is the identity, by a cell with known composite with up. Over PS *)
Definition jP := Uo 5 PS (Row 0 5). Definition jup := mp jP (v 0) (gn 5 PS (Row 0 5) 6). Definition jdn := mp jP (v 3) (gn 5 PS (Row 0 5) 7).
Definition jcl : eq_ (K := name) := eqn jP (v 1) (tm (cmp jup (mpv 0 1 2))) (tm (cmp jdn (mpv 3 1 4))) (gn 5 PS (Row 0 5) 8).
Definition jgs := [jP; tm jup; tm jdn; pf jcl].
Definition jj := mp jP jP (lft 5 PS (Row 0 5) jgs).
Definition jb6 : eq_ (K := name) := lk 5 PS (Row 0 5) jgs 6 (v 0). Definition jb7 : eq_ (K := name) := lk 5 PS (Row 0 5) jgs 7 (v 3).
Definition jsol : eq_ (K := name) := path (post_ jb6 (mpv 0 1 2)) [assoc jj jup (mpv 0 1 2); pre_ jj jcl; turn (assoc jj jdn (mpv 3 1 4)); turn (post_ jb7 (mpv 3 1 4))].
Definition jpsi : eq_ (K := name) := eqn jP jP (tm (cmp jj jj)) (tm jj) (sub_ PFs (Row 0 5 ++ jgs ++ jgs ++ [tm jj; pf jb6; pf jb7; ls_ (Row 0 5) jgs])).
Definition jun : eq_ (K := name) := eqn jP jP (tm jj) (unit_ star jP) (last_unit n_st n_cell Kernel.bare_same Kernel.multimap 5 PS (Row 0 5)).
Definition j1 := mp jP jP (unit_ star jP).
Definition jM := path jpsi [turn (one_r jj)].
Definition jeps0 := FullyFaithful.fl jun jM jj j1. Definition jful := FullyFaithful.ful_ jun jM jj j1.
(* over PSe: 0-4 of PS, 5 this cell, 6 its composite with the lift *)
Definition jeps : eq_ (K := name) := eqn jP jP (tm jj) (unit_ star jP) (v 5).
Definition PSe := ctx_of [star; star; ob 0 1; star; ob 3 1; eq_ty jeps; eqv (eq_ty jM) (pf (pre_ jj jeps)) (pf jM)].
Definition jaT := pf_at (Row 0 5) jgs jgs (tm jj) jb6 jb7 (sub_ FKK (Row 0 5 ++ jgs ++ jgs ++ [tm jj; pf jb6; pf jb7; ls_ (Row 0 5) jgs])) 6.
Definition jR := path (turn jb6) [turn (one_l jup)].
Definition jt : Tm name := let b := jun in calc [(0, false, assoc jj jj jup); (0, false, pre_ jj jb6); (2, false, pre_ jj (one_l jup)); (3, false, assoc jj j1 jup); (2, false, jb6)]
  [(0, 2, pre_ jj (turn jb6), (fun g s => turn (g 1)), preT jj jb6);
   (2, 3, pre_ jj (turn (one_l jup)), (fun g s => turn (g 2)), preT jj (one_l jup));
   (1, 2, post_ jpsi jup, (fun g s => path (path (g 0) [s 0]) [turn (g 4); g 4]), jaT);
   (2, 4, post_ (turn (one_r jj)) jup, (fun g s => path (s 1) [turn (g 3)]), tri jj jup);
   (1, 4, post_ jM jup, (fun g s => path (s 2) [s 3]), postN [jpsi; turn (one_r jj)] jup);
   (1, 4, post_ (pre_ jj jeps) jup, (fun g s => s 4), po2 (pre_ jj jeps) jM (v 6) jup);
   (0, 3, pre_ jj (post_ jeps jup), (fun g s => path (turn (g 0)) [s 5; g 3]), prepo jj jeps jup);
   (0, 3, pre_ jj jR, (fun g s => path (s 0) [s 1]), preN jj [turn jb6; turn (one_l jup)])]
  (fun g s => s 6) (fun g s => s 7).
Definition jet := LoopOverCover.faith j1 jj (path (one_l jj) [jun]) (post_ jeps jup) jR jt.
Definition P5l : list (Ty name) := [star; star; ob 0 1; star; ob 3 1]. Definition P5 := ctx_of P5l.
Definition eqt_ (e e' : eq_ (K := name)) := eqv (eq_ty e) (pf e) (pf e').
Lemma P5_ok : ok_ctx name T P5. Proof. apply closed_sound. vmc. Qed.
Theorem PSe_ok : ok_ctx name T PSe. Proof. apply closed_sound. vmc. Qed.
(* the lift of the universal point is the identity: the cell and its value under the lift *)
Definition jfa := [jP; jP; tm jj; pf jun; tm jj; tm j1; pf jM].
Lemma jfa_ok : ok_sub name T P5 (list_sub jfa) (ctx_of FullyFaithful.flD). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma jeps0_ok : ok_tm name T P5 (pf jeps0) (eq_ty jeps). Proof. apply ctm_sound. vmc. Qed.
Lemma jful_ok : ok_tm name T P5 jful (typ PSe 6 (Row 0 5 ++ [pf jeps0])).
Proof. refine (ok_as _ _ _ _ (Kernel.kernel_subst _ _ _ P5 _ _ _ (fst FullyFaithful.full_one) jfa_ok (snd FullyFaithful.full_one)) _). vm_compute. reflexivity. Qed.
Definition jea := Row 0 5 ++ [pf jeps0; jful].
Theorem unit_args : ok_sub name T P5 (list_sub jea) PSe.
Proof. apply (args_known _ _ [6]); [vmc|exact (jful_ok, tt)]. Qed.
(* its composite with up is the cell of the lift *)
Theorem unit_value : ok_tm name T PSe jet (eqt_ (post_ jeps jup) jR). Proof. apply ctm_sound. vmc. Qed.
Print Assumptions unit_args. Print Assumptions unit_value.
