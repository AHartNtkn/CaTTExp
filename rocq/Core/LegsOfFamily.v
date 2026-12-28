(* The setting of Core/GluedSections.v for the object L glued from the restrictions of E.

   Let p : E → S have the data of Fib(S), over S = B ⊔_A C. The two legs of L and the map can : L → E are maps on the
   pieces of E as in Core/GluedPoints.v ([vkf_ok]). The cells that Core/ComparisonInverse.v, Core/PointIsLift.v and the
   lifts of the rules give are variables 13 to 24 here, since their terms are large. *)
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
From CaTTExp Require Import Core.PushMaps Core.PointTransport Core.GluedPoints Core.PullLifts.
From CaTTExp Require Import Core.PullUnit Core.PieceMaps Core.PushFuseAt Core.CanOverBase Core.RestrictedCan Core.PointIsLift Core.DoublePull Core.ComparisonInverse Core.LegsAgree.
(* 0 A, 1 B, 2 C, 3 j, 4 k, 5 E, 6 p : E → S, 7 8 9 10 11 12 the data of Fib(S) *)
Definition vfib i := match lookup (fib n_st n_cell) i with Some A => subst_ty A (list_sub (firstn i [Sp; v 5; v 6; v 7; v 8; v 9; v 10; v 11; v 12])) | None => star end.
Definition VSl : list (Ty name) := [star; star; star; ob 0 1; ob 0 2; star; hom (v 5) Sp; vfib 3; vfib 4; vfib 5; vfib 6; vfib 7; vfib 8]. Definition VS := ctx_of VSl.
Definition vE := v 5. Definition vp := mp (v 5) Sp (v 6).
Definition vgs := [v 5; Sp; v 6; v 13; v 14; v 7; v 8]. (* 13 L, 14 can *)
Definition vci := [v 5; Sp; v 6; v 2; iC; v 0; v 1; v 3; v 4; iB; pf glu].
Definition ob_ (l l' : list (Tm name)) := map (fun t => sub_ t l) l'.
(* the entries of KA, for the restrictions *)
Definition vka := ob_ vci (ob_ ica (firstn 25 ika)). Definition vkA := ob_ vci (ob_ ica ika).
Definition vhB := raw_op 7 Psig 8 vgs [v 0; xA] [v 1; iB] [v 3] Sp (rfl kA Sp xA). Definition vhC := raw_op 7 Psig 8 vgs [v 0; xA] [v 2; iC] [v 4] Sp glu.
Definition vlB := vgs ++ [v 0; xA; v 1; iB; v 3; vhB]. Definition vlC := vgs ++ [v 0; xA; v 2; iC; v 4; vhC].
Definition vX := sub_ (Ex (v 7) (v 8)) (vgs ++ [v 0; xA]).
Definition vin l t := sub_ t (vgs ++ l).
Definition vxs l t := sub_ (pf t) l.
Definition lkb7 := lk 5 PS psx (ba g13) 7 (v 9).
Definition vbB := sm (bm g13) vlB. Definition vbC := sm (bm g13) vlC.
Definition vEB := nt vka 1. Definition vEC := nt vka 2.
Definition vdA := vin [v 0; xA] (tm (dnm (v 7) (v 8))). Definition vuA := vin [v 0; xA] (tm (upm (v 7) (v 8))).
Definition vb7 := se_ lkb7 vlB.
Definition vuo ta hs u := uo 7 Psig 8 vgs [v 0; xA] ta hs Sp u.
(* after VS: 13 L, 14 can, 15 16 its legs, 17 their cell over A, 18 19 the legs after can; 20 the cell of the comparison over A, 21 the cell of can,
   22 r : E over j ; ι_B → U, 23 24 its components, 25 26 27 the conditions of the three lifts, 28 the glued cell over S *)
Definition vla := firstn 8 vka ++ [vX] ++ map (nt vka) [8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 20] ++ [tm vbB; tm vbC; vuA; vdA; v 22] ++ map (nt vka) [21; 22; 23; 24] ++ [v 20; v 21;
  vin [v 0; xA] (pf (pcell (v 7) (v 8))); pf (se_ lkb vlB); pf vb7; pf (se_ lkb vlC); pf (se_ lkb7 vlC); v 23; v 24; vxs vlB (xh g13); vxs vlC (xh g13);
  vuo [v 1; iB] [v 3; vhB] (rfl kA Sp xA); vuo [v 2; iC] [v 4; vhC] glu; v 25; v 26; v 27; v 28].
Definition vlb := vla ++ [v 13; v 15; v 16; v 14; v 17; v 18; v 19; v 29; v 31; v 30].
Definition vty D i := typ (ctx_of D) i vla. Definition vtb i := typ (ctx_of LBl) i vlb.
Definition VTl : list (Ty name) := VSl ++ map vtb [47; 50; 48; 49; 51; 52; 53] ++ map (vty LAl) [30; 31; 25; 37; 38; 43; 44; 45; 46]. Definition VT := ctx_of VTl.
(* 29 the two maps E over j ; ι_B → E_C, 30 this cell after e_C, 31 the glued cell after can *)
Definition vlg := nt vka 20.
Definition vsc := [v 5; Sp; v 6; v 2; iC; vX; tm vbC; tm (cmp (mp vX (nt vka 0) (v 22)) (mp (nt vka 0) vEC vlg)); sub_ (pf zdu) vla; sub_ (pf zdd) vla; sub_ zpf vla].
Definition VWl := VTl ++ [vtb 54; vtb 56; vtb 55]. Definition VW := ctx_of VWl.
(* the arguments of the section *)
Definition vlgB := mp vEB (v 13) (v 15).
Definition vkf := [v 0; v 1; v 2; v 3; v 4; v 5; v 6; v 13; v 14; v 7; v 8; v 15; v 16; v 18; v 19;
  tm (cmp vbB vlgB); sub_ (pf yqA) vlb; pf (rfl vX (v 13) (tm (cmp vbB vlgB))); sub_ ypB vlb; sub_ (pf yfC) vlb; sub_ ypC vlb; v 9; v 10; v 11; v 12].

Lemma VW_ok : ok_ctx name T VW. Proof. apply closed_sound. vmc. Qed.
Lemma vlaW_ok : ok_sub name T VW (list_sub vla) (ctx_of LAl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma vlb_ok : ok_sub name T VW (list_sub vlb) (ctx_of LBl). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Ltac kp d := refine (put VW (ctx_of LBl) vlb _ _ _ LB_ok vlb_ok d _); vm_compute; reflexivity.
Lemma k16 : ok_tm name T VW (sub_ (pf yqA) vlb) (typ Kf 16 vkf). Proof. kp yqA_ok. Qed.
Lemma k18 : ok_tm name T VW (sub_ ypB vlb) (typ Kf 18 vkf). Proof. kp ypB_ok. Qed.
Lemma k19 : ok_tm name T VW (sub_ (pf yfC) vlb) (typ Kf 19 vkf). Proof. kp yfC_ok. Qed.
Lemma k20 : ok_tm name T VW (sub_ ypC vlb) (typ Kf 20 vkf). Proof. kp ypC_ok. Qed.
Theorem vkf_ok : ok_sub name T VW (list_sub vkf) Kf. Proof. apply (args_known _ _ [16; 18; 19; 20]); [vmc|exact (k16, (k18, (k19, (k20, tt))))]. Qed.
Print Assumptions vkf_ok.
