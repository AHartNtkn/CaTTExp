(* Let E be a family over S = B ⊔_A C, and L the object that the rule for descent glues from the restrictions
   ι_B*E and ι_C*E, with its map can : L → E.

   [over_E_is_one]       every map f : L → L with f ; can ≡ can is the identity
   [section_is_inverse]  so if can has a section back : E → L, back ; can ≡ 1, then can ; back ≡ 1

   A section comes from Core/GluedSections.v, when E has the data of a fibration. The maps ι_B*E → ι_B*L and
   ι_C*E → ι_C*L and their inverses are variables here. The rule for descent gives them for the glued family. *)
From Stdlib Require Import NArith Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.ContractInduction Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples Core.CocartesianForm Core.CocartesianEquiv Core.LastLifts Core.GroupoidFibrations Core.ConstantTargets Core.Equations Core.InductionEvery Core.PointMorphisms Core.CircleExamples Core.PushMaps Core.FullyFaithful Core.IntegerMorphisms Core.TopGroupoid Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies Core.CircleZ Core.CellsByPoints Core.CoverPoints Core.IntegerMaps Core.CoverData Core.CoverArgs Core.CoverTotal Core.PullLifts Core.CircleLoops Core.BaseChangeArrow.
Import ListNotations.
Local Notation v := (@var name).
Local Notation under := (FibData.under n_cell).
Local Notation thn := (thn n_cell). Local Notation path := (path n_cell). Local Notation turn := (turn n_cell).
Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell). Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell). Local Notation one_r := (one_r n_cell).
From CaTTExp Require Import Core.BaseChangeArrow Core.PullLiftLoops Core.PointValues Core.GluedSections Core.PointLifts.
From CaTTExp Require Core.LoopOverCover Core.UsualForms.
From CaTTExp Require Import Core.PullUnit.
From CaTTExp Require Import Core.PieceEquations Core.PieceMaps Core.PushFuseAt Core.CanOverBase Core.PieceEndo Core.PieceCells Core.GluedEndo.
(* 0 E, 1 S, 2 p, 3 C, 4 ι_C, 5 A, 6 B, 7 j, 8 k, 9 ι_B, 10 j ; ι_B ≡ k ; ι_C, 11 U, 12 up : U → ι_B*E, 13 dn : U → A, 14 the cell; 15 t, 16 lg : U → ι_C*E, 17-22 their cells (as in Core/CanOverBase.v);
   23-26 an inverse of ι_B*E → ι_B*L, 27-30 of ι_C*E → ι_C*L, 31 f : L → L, 32 f ; can ≡ can *)
Definition ubB := [v 0; v 1; v 2; v 6; v 9]. Definition uEB := Uo 5 PS ubB. Definition uB k := gn 5 PS ubB k.
Definition uC k := gn 5 PS (Row 0 5) k. Definition uEC := Uo 5 PS (Row 0 5).
Definition ukb := [v 11; uEB; uEC; v 0; v 1; v 6; v 3; v 5; v 12; uB 6; v 2; uB 7; v 9; v 13; v 7; v 8; v 4; uC 6; uC 7; v 15; v 16; uB 8; uC 8; v 14; v 10; v 17; v 18; v 19; v 20; v 21; v 22].
Definition uo_ t := sub_ t ukb. Definition usb (e : eq_ (K := name)) := LoopOverCover.esb e ukb.
Definition uL := uo_ (push_ ygp). Definition upi := mp uL (v 1) (uo_ (recS ygp ykS)). Definition ucan_ := mp uL (v 0) (uo_ (recS ygp ykE)).
Definition uQ i := let B := if Nat.eqb i 0 then v 6 else v 3 in let b := if Nat.eqb i 0 then v 9 else v 4 in [uL; v 1; tm upi; B; b].
Definition uP i := if Nat.eqb i 0 then uEB else uEC. Definition udn i := if Nat.eqb i 0 then uB 7 else uC 7.
Definition ulg i := uo_ (tm (yl i)).
(* the map of the rule, and the one of Core/PieceInclusion.v *)
Definition umr i := lft 5 PS (uQ i) [uP i; ulg i; udn i; uo_ (pf (UsualForms.lkSd ygp ykS i))].
Definition ums i := lft 5 PS (uQ i) [uP i; ulg i; udn i; uo_ (pf (yay i))].
Definition uQo i := Uo 5 PS (uQ i).
Definition uinv i a : list (Ty name) := let m := mp (uP i) (uQo i) (umr i) in [hom (uQo i) (uP i); hom (uQo i) (uP i); eqv (hom (uQo i) (uQo i)) (tm (cmp (mp (uQo i) (uP i) (v a)) m)) (unit_ star (uQo i)); eqv (hom (uP i) (uP i)) (tm (cmp m (mp (uQo i) (uP i) (v (S a))))) (unit_ star (uP i))].
Definition uf_ := mp uL uL (v 31). Definition icS_ : eq_ (K := name) := eqn (v 5) (v 1) (tm (cmp (mpv 5 6 7) (mpv 6 1 9))) (tm (cmp (mpv 5 3 8) (mpv 3 1 4))) (v 10).
Definition ukt i := typ KA i ukb.
Definition UAl : list (Ty name) := [star; star; ob 0 1; star; ob 3 1; star; star; ob 5 6; ob 5 3; ob 6 1; eq_ty icS_; star; hom (v 11) uEB; ob 11 5; eqv (ob 11 6) (comp (v 11) uEB (v 12) (v 6) (uB 7)) (comp (v 11) (v 5) (v 13) (v 6) (v 7))]
  ++ map ukt [19; 20; 25; 26; 27; 28; 29; 30] ++ uinv 0 23 ++ uinv 1 27 ++ [hom uL uL; eqv (hom uL (v 0)) (tm (cmp uf_ ucan_)) (tm ucan_)].
Definition UA := ctx_of UAl.
Definition ucs i := list_sub [uL; v 1; nt (uQ i) 3; nt (uQ i) 4; tm upi; uP i; ulg i; udn i; uo_ (pf (yay i))].
Definition ucg_ i : eq_ (K := name) := eqn (uP i) (uQo i) (ums i) (umr i) (cg (ucs i) (uo_ (pf (UsualForms.lkSd ygp ykS i))) (uo_ (ctr (yct i) (UsualForms.lkS_same ygp ykS i) (yay i) (lkS ygp ykS i) (UsualForms.lkSd ygp ykS i)))).
Definition ulm i a : eq_ (K := name) := let l := mp (uQo i) (uP i) (v a) in path (pre_ l (ucg_ i)) [eqn (uQo i) (uQo i) (tm (cmp l (mp (uP i) (uQo i) (umr i)))) (unit_ star (uQo i)) (v (a + 2))].
Definition umr_ i a : eq_ (K := name) := let r := mp (uQo i) (uP i) (v (S a)) in path (post_ (ucg_ i) r) [eqn (uP i) (uP i) (tm (cmp (mp (uP i) (uQo i) (umr i)) r)) (unit_ star (uP i)) (v (a + 3))].
Definition uga := [v 1; v 0; v 2; v 6; v 9; v 3; v 4; v 11; v 12; v 16; tm upi; tm ucan_; uo_ (pf ykc); uo_ (pf (lkS ygp ykE 0)); uo_ (pf (lkS ygp ykE 1)); v 23; v 24; pf (ulm 0 23); pf (umr_ 0 23); v 27; v 28; pf (ulm 1 27); pf (umr_ 1 27); v 31; v 32].
Definition ures := sub_ gid0 uga.
Theorem UA_ok : ok_ctx name T UA. Proof. apply closed_sound. vmc. Qed.
Lemma ukb_ok : ok_sub name T UA (list_sub ukb) KA. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma ug12 : ok_tm name T UA (uo_ (pf ykc)) (typ G0 12 uga). Proof. refine (put _ _ _ _ _ _ KA_ok ukb_ok can_over_base _). vm_compute. reflexivity. Qed.
Lemma ug17 : ok_tm name T UA (pf (ulm 0 23)) (typ G0 17 uga). Proof. apply ctm_sound. vmc. Qed.
Lemma ug18 : ok_tm name T UA (pf (umr_ 0 23)) (typ G0 18 uga). Proof. apply ctm_sound. vmc. Qed.
Lemma ug21 : ok_tm name T UA (pf (ulm 1 27)) (typ G0 21 uga). Proof. apply ctm_sound. vmc. Qed.
Lemma ug22 : ok_tm name T UA (pf (umr_ 1 27)) (typ G0 22 uga). Proof. apply ctm_sound. vmc. Qed.
Theorem uga_ok : ok_sub name T UA (list_sub uga) G0. Proof. apply (args_known _ _ [12; 17; 18; 21; 22]); [vmc|exact (ug12, (ug17, (ug18, (ug21, (ug22, tt)))))]. Qed.
(* a map f : L → L over E is the identity *)
Theorem over_E_is_one : ok_tm name T UA ures (eqv (hom uL uL) (v 31) (unit_ star uL)).
Proof. refine (put _ _ _ _ _ _ G0_ok uga_ok endo_is_one _). vm_compute. reflexivity. Qed.
Print Assumptions over_E_is_one.
(* so a section back of can (31 back : E → L, 32 back ; can ≡ 1) is its inverse *)
Definition UBl := firstn 31 UAl ++ [hom (v 0) uL; eqv (hom (v 0) (v 0)) (tm (cmp (mp (v 0) uL (v 31)) ucan_)) (unit_ star (v 0))]. Definition UB := ctx_of UBl.
Definition ubk := mp (v 0) uL (v 31).
Definition ubz := path (assoc ucan_ ubk ucan_) [pre_ ucan_ (eqn (v 0) (v 0) (tm (cmp ubk ucan_)) (unit_ star (v 0)) (v 32)); one_r ucan_].
Definition uba := Row 0 31 ++ [tm (cmp ucan_ ubk); pf ubz].
Lemma UB_ok : ok_ctx name T UB. Proof. apply closed_sound. vmc. Qed.
Lemma uba_ok : ok_sub name T UB (list_sub uba) UA. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Theorem section_is_inverse : ok_tm name T UB (sub_ ures uba) (eqv (hom uL uL) (tm (cmp ucan_ ubk)) (unit_ star uL)).
Proof. refine (put _ _ _ _ _ _ UA_ok uba_ok over_E_is_one _). vm_compute. reflexivity. Qed.
Print Assumptions section_is_inverse.
