(* A factorisation problem over a cocartesian arrow has a solution, with its cell over the base. *)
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
From CaTTExp Require Import Core.BaseChange.CocartSolve Core.BaseChange.CocartRho0.
Definition Dr12 : list (Ty name) := let H := arr (ob 0 1) (v 2) (v 3) in let Q := eqv H (v 4) (v 5) in [star; star; ob 0 1; ob 0 1; H; H; Q; Q; eqv Q (v 6) (v 7); Q; eqv Q (v 7) (v 9)].
Definition H23 := arr (ob 0 1) (v 2) (v 3).
Definition r12 := under Dr12 (eqv H23 (v 4) (v 5)) (v 6) (v 9) (Row 0 11).
Definition r21 := under (firstn 9 Dr12) (eqv H23 (v 4) (v 5)) (v 7) (v 6) (Row 0 9).
Lemma r12_ok : ok_ctx name T (ctx_of Dr12) * ok_tm name T (ctx_of Dr12) r12 (eqv (eqv H23 (v 4) (v 5)) (v 6) (v 9)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Lemma r21_ok : ok_ctx name T (ctx_of (firstn 9 Dr12)) * ok_tm name T (ctx_of (firstn 9 Dr12)) r21 (eqv (eqv H23 (v 4) (v 5)) (v 7) (v 6)). Proof. split; [apply closed_sound|apply ctm_sound]; vmc. Qed.
Definition six := [v 9; v 1; rX gR (v 9) (rtc gR (v 9) (v 10) 4); rX gR (v 9) (v 11); rwh gR (v 9) (rtc gR (v 9) (v 10) 4) (v 11) (v 12);
  comp2 (v 9) (v 1) (rX gR (v 9) (rtc gR (v 9) (v 10) 4)) (rX gR (v 9) (rtc gR (v 9) (v 10) 5)) (rA gs gR) (rX gR (v 9) (v 11)) (v 13)].
Definition s12_ := sub_ r12 (six ++ [v 14; mid1; s1_; mid2; s2_]).
Definition l30 := (fix go s := match s with sub_empty => [] | sub_extend s t => go s ++ [t] end) l3_.
