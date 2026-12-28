(* Two solutions of a factorisation problem over a cocartesian arrow are joined by a cell with a chosen image in the base (`factorisations_agree` in CocartFactorisations.v). *)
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
From CaTTExp Require Import Core.BaseChange.LaterInduction Core.ContractLater Core.ContractPair Core.BaseChange.CocartSolve Core.BaseChange.CocartRho0 Core.BaseChange.CocartRhoL Core.BaseChange.CocartRho1 Core.BaseChange.CocartRho2.
From CaTTExp Require Import Core.BaseChange.CocartRho3 Core.BaseChange.CocartUnique Core.BaseChange.PairInduction Core.BaseChange.CocartControlA Core.BaseChange.CocartControlB Core.BaseChange.CocartRho.
(* two factorisations (w, μ, κ, ρ), (w', μ', κ', ρ') of one problem (W, t, e, m, k, r) *)
Definition zL := PWl ++ [Hm; eqv Hm m0 (v 13)] ++ zz1.
Definition fac1 := Row 0 12 ++ [v 12; v 14; v 15; v 17; v 18; v 20; v 21]. Definition fac2 := Row 0 12 ++ [v 13; v 14; v 16; v 17; v 19; v 20; v 22].
Definition tyz i l := subst_ty (nth i zL star) (list_sub l).
Definition UUl : list (Ty name) := PWl ++ [Hw; Hm; tyz 14 fac1; tyz 14 fac2; Hk0; tyz 16 fac1; tyz 16 fac2; tyz 17 fac1; tyz 18 fac1; tyz 18 fac2].
Lemma UU_ok : ok_ctx name T (ctx_of UUl) * ok_sub name T (ctx_of UUl) (list_sub fac1) (jD PWl Hm m0 zz1) * ok_sub name T (ctx_of UUl) (list_sub fac2) (jD PWl Hm m0 zz1).
Proof. split; [split|]; [apply closed_sound; vmc|apply (args_known _ _ []); [vmc|exact tt]|apply (args_known _ _ []); [vmc|exact tt]]. Qed.
Theorem factorisations_agree : {u : Tm name & {c : Tm name & (ok_tm name T (ctx_of UUl) u (eqv Hw (v 12) (v 13)) * ok_tm name T (ctx_of UUl) c (eqv (eqv Hk0 (wh_ (v 12)) (v 17)) (v 18) (thk (wh_ (v 12)) (wh_ (v 13)) (v 17) (wpc (v 12) (v 13) u) (v 19))))%type}}.
Proof.
  destruct UU_ok as [[g f1] f2].
  refine (two_factorisations (sw gs) (ska gs) (smu gs) R_ U1 sw_ok ska_ok smu_ok _ _ (ctx_of UUl) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) (v 21) (v 22) _ _ _ f1 _ _ _ f2 _ _ _).
  - exact R_ok.
  - refine (ok_eq _ _ _ _ U1_ok _). vmr.
  - apply (args_known _ _ []); [vmc|exact tt].
  - apply (args_known _ _ []); [vmc|exact tt].
  - apply ctm_sound; vmc.
  - apply (args_known _ _ []); [vmc|exact tt].
  - apply ctm_sound; vmc.
  - apply ctm_sound; vmc.
  - apply (args_known _ _ []); [vmc|exact tt].
  - apply ctm_sound; vmc.
  - apply ctm_sound; vmc.
Qed.
