(* An endomorphism f of L over E (a cell ζ : f ; can ≡ can) fixes each piece: in ≡ in ; f
   ([endo_cell]), by a cell whose composite with can is in ◃ ζ up to associativity ([endo_cell_at]). *)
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
From CaTTExp Require Import Core.PieceEquations Core.PieceUnique Core.PieceFaithful Core.PieceInclusion Core.PieceMaps.
Local Notation esb := LoopOverCover.esb.
(* 1. An endomorphism f of L over E: OSe, 19 f, 20 ζ : f ; can ≡ can *)
Definition pf_ := mpv 5 5 19. Definition pz : eq_ (K := name) := eqn (v 5) (v 1) (tm (cmp pf_ acn)) (v 7) (v 20).
Definition OFl : list (Ty name) := OSe ++ [ob 5 5; eq_ty pz]. Definition OF := ctx_of OFl.
Definition pal := path (turn oci) [turn (pre_ ain pz); turn (assoc ain pf_ acn)].
Definition pue := Row 0 10 ++ [v 17; aP; tm aup; tm adn; pf acl; tm (cmp ain pf_); pf pal; v 10; sub_ onci (Row 0 19)].
Definition pphi := sub_ (pf aphi) (firstn 17 pue). Definition pval := sub_ aefT pue.
Definition pwb := [aP; v 5; v 1; tm ain; v 7; v 19; tm aup; v 10; v 20; tm oj; pf oep; pf ob6; oeT; pphi; pval].
Definition pw := sub_ (pf vw) pwb. Definition pwt := sub_ vt pwb.
Lemma OF_ok : ok_ctx name T OF. Proof. apply closed_sound. vmc. Qed.
Lemma OF_OSe : ok_sub name T OF (list_sub (Row 0 19)) (ctx_of OSe). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma onci_ok : ok_tm name T OF (sub_ onci (Row 0 19)) (typ (ctx_of UEl) 18 pue).
Proof. refine (put _ _ _ _ _ _ OSe_ok OF_OSe inclusion_value _). vm_compute. reflexivity. Qed.
Lemma pue_ok : ok_sub name T OF (list_sub pue) (ctx_of UEl). Proof. apply (args_known _ _ [18]); [vmc|exact (onci_ok, tt)]. Qed.
Lemma pue17_ok : ok_sub name T OF (list_sub (firstn 17 pue)) (ctx_of UF). Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma oeps_ok : ok_sub name T OF (list_sub oeps) PSe. Proof. apply (args_known _ _ []); [vmc|exact tt]. Qed.
Lemma pwb12 : ok_tm name T OF oeT (typ (ctx_of WBl) 12 pwb). Proof. refine (put _ _ _ _ _ _ PSe_ok oeps_ok unit_value _). vm_compute. reflexivity. Qed.
Lemma pwb13 : ok_tm name T OF pphi (typ (ctx_of WBl) 13 pwb). Proof. refine (put _ _ _ _ _ _ UF_ok pue17_ok same_in_piece _). vm_compute. reflexivity. Qed.
Lemma pwb14 : ok_tm name T OF pval (typ (ctx_of WBl) 14 pwb). Proof. refine (put _ _ _ _ _ _ UE_ok pue_ok same_in_piece_at _). vm_compute. reflexivity. Qed.
Lemma pwb_ok : ok_sub name T OF (list_sub pwb) (ctx_of WBl). Proof. apply (args_known _ _ [12; 13; 14]); [vmc|exact (pwb12, (pwb13, (pwb14, tt)))]. Qed.
Definition pwe : eq_ (K := name) := eqn aP (v 5) (tm (cmp ain pf_)) (v 9) pw.
Lemma vw_ok : ok_tm name T (ctx_of WBl) (pf vw) (eq_ty vw). Proof. apply ctm_sound. vmc. Qed.
Theorem endo_cell : ok_tm name T OF pw (eq_ty pwe).
Proof. refine (put _ _ _ _ _ _ (fst WB_ok) pwb_ok vw_ok _). vm_compute. reflexivity. Qed.
Theorem endo_cell_at : ok_tm name T OF pwt (eqt_ (post_ pwe acn) (path (assoc ain pf_ acn) [pre_ ain pz])).
Proof. refine (put _ _ _ _ _ _ (fst WB_ok) pwb_ok (snd WB_ok) _). vm_compute. reflexivity. Qed.
Print Assumptions endo_cell_at.
