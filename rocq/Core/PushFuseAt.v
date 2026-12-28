(* The cell [σ] ; h ≡ [τ] that (push) gives for a map out of a pushout, computed along each leg
   ([push_fuse_at]): it is the cell that was put in there. *)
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
From CaTTExp Require Import Core.PullUnit.
(* what the cell [σ] ; h ≡ [τ] of push_fuse is along the leg i (0 for ι_B, 1 for ι_C) *)
Definition lgS ps i := mp (nt ps (S i)) (push_ ps) (nt (upsS ps) (S i)).
Definition atL ps sg ta hs i := pre_ (lgS ps i) (fus_ ps sg ta hs).
Definition atR ps sg ta hs i (u : eq_ (K := name)) := path (turn (assoc (lgS ps i) (recm ps sg) (mp (nt sg 0) (nt ta 0) (nt hs 0)))) [post_ (lkS ps sg i) (mp (nt sg 0) (nt ta 0) (nt hs 0)); u; turn (lkS ps ta i)].
Definition atSC i := let ps := Row 0 5 in let sg := Row 5 4 in let ta := Row 9 4 in let hs := Row 13 4 in eqt_ (atL ps sg ta hs i) (atR ps sg ta hs i (usr ps sg ta hs i)).
Definition onF := ones 5 SH 9.
Definition atSb i : Tm name := let ps := Row 0 5 in let sg := Row 5 4 in let X := v 5 in
  let D0 : list (Ty name) := [star; star; star; ob 0 1; ob 1 2; ob 0 2; eqv (ob 0 2) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 5)] in
  let one2 := unit_ star (v 2) in let l := mpv 1 2 4 in let f := mpv 0 2 5 in let g := mpv 0 1 3 in let h := mp (v 2) (v 2) one2 in let lk := eqn (v 0) (v 2) (tm (cmp g l)) (v 5) (v 6) in
  let fz := eqn (v 1) (v 2) (tm (cmp l h)) (v 4) (v 7) in let us := eqn (v 0) (v 2) (tm (cmp f h)) (v 5) (v 9) in
  let D := D0 ++ [eq_ty fz; eqv (eq_ty fz) (v 7) (pf (one_r l)); eq_ty us; eqv (eq_ty us) (v 9) (pf (one_r f))] in
  let a := pre_ g fz in let b := path (turn (assoc g l h)) [post_ lk h; us; turn lk] in
  under D (eq_ty a) (pf a) (pf b) [nt ps (S i); push_ ps; X; nt (upsS ps) (S i); recS ps sg; nt sg (S i); pf (lkS ps sg i); pf (fus_ ps sg sg onF); kn_beta 5 (d_ctx SH [] (d_ty fusC d_nil)) (Row 0 9 ++ [pf (one_r (recm ps sg))]); pf (usr ps sg sg onF i); uf1 (6 + i)].
Definition atS i := former (n_st (mk_st s_nat true 5 0)) (d_ctx SH [] (d_ty (atSC i) d_nil)) (list_sub (Row 0 17 ++ [atSb i])).
(* at the components us of push_fuse *)
Definition atF ps sg ta h us KK i : Tm name := let hs := hs3f ps sg ta h us ++ [hcf ps sg ta h us KK] in
  let X := path (turn (assoc (lgS ps i) (recm ps sg) (mp (nt sg 0) (nt ta 0) h))) [post_ (lkS ps sg i) (mp (nt sg 0) (nt ta 0) h)] in let Y := turn (lkS ps ta i) in
  let D : list (Ty name) := [star; star; ob 0 1; ob 0 1; ob 0 1; eqv (ob 0 1) (v 3) (v 4); eqv (ob 0 1) (v 3) (v 4); eqv (eqv (ob 0 1) (v 3) (v 4)) (v 5) (v 6); eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 4) (v 9)] in
  let t i := let e a b c := eqn (v 0) (v 1) (v a) (v b) (v c) in pf (path (e 2 3 8) [e 3 4 i; e 4 9 10]) in
  let c := under D (eqv (ob 0 1) (v 2) (v 9)) (t 5) (t 6) [from X; to X; lhs X; lhs (us i); rhs (us i); pf (u2f ps sg ta h us i); pf (us i); uof ps sg ta h us i; pf X; rhs Y; pf Y] in
  let R u := path X [u; Y] in ctr (subst_tm (atS i) (list_sub (ps ++ sg ++ ta ++ hs))) c (atL ps sg ta hs i) (R (u2f ps sg ta h us i)) (R (us i)).
Definition atFR ps sg ta h (us : nat -> eq_ (K := name)) i := path (turn (assoc (lgS ps i) (recm ps sg) (mp (nt sg 0) (nt ta 0) h))) [post_ (lkS ps sg i) (mp (nt sg 0) (nt ta 0) h); us i; turn (lkS ps ta i)].
Definition PFt i := atF (Row 0 5) (Row 5 4) (Row 9 4) (v 13) usv (v 16) i.
Definition PFty i := let ps := Row 0 5 in eqt_ (pre_ (lgS ps i) SFv) (atFR ps (Row 5 4) (Row 9 4) (v 13) usv i).
Theorem push_fuse_at : (ok_tm name T MS (PFt 0) (PFty 0) * ok_tm name T MS (PFt 1) (PFty 1))%type. Proof. split; apply ctm_sound; vmc. Qed.
Print Assumptions push_fuse_at.
