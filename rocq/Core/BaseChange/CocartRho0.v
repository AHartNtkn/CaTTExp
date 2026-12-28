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
From CaTTExp Require Import Core.BaseChange.CocartSolve.
Definition s_ := gs.
Definition cfk Z T T' c := f6' (g0 s_ ++ [Z] ++ T ++ T' ++ c ++ [v 1; v 2]).
Definition l1_ := g0 s_ ++ [v 1] ++ xT s_ (tpN s_ 4) ++ xT s_ (tpN s_ 5) ++ xT s_ (tpE s_) ++ cMs s_ ++ cAs s_ ++ ck_ s_ ++ [nt s_ 5; nt Rall 5; nt (sL) 5; cell_r s_ Rall (hsv s_) gR; cell_r sL Rall hsc gR].
Definition R2l := [v 0; v 1; v 7; hy; v 8; v 10; h4at 8; v 13; v 15; h4at 13; v 18; v 20; h4at 18; v 23; v 25; f3at 8 18 23; v 28; v 30; f3at 8 13 28; v 33; v 35; f3at 13 18 33; v 40].
Definition fM := cfk (v 0) (tpN s_ 4) (tpE s_) (cm_ s_). Definition fA := cfk (v 0) (tpN s_ 4) (tpN s_ 5) (ca_ s_).
Definition rgt_ l := subst_tm f6r (list_sub l).
Definition f6la T T' c := g0 s_ ++ [v 0] ++ T ++ T' ++ c ++ [v 1; v 2].
Definition l2_ := map (fun t => subst_tm t (list_sub l1_)) R2l ++ [rgt_ (f6la (tpN s_ 4) (tpE s_) (cm_ s_)); fM; rgt_ (f6la (tpN s_ 4) (tpN s_ 5) (ca_ s_)); fA].
Definition s1_ := f2' l1_. Definition s2_ := rr_ l2_. Definition s3_ := nt (srho gs) 2.
Definition BRQ := nth 14 PQl star.
Definition RRQ := RR [v 9; v 0; v 1; v 2; rtc gR (v 9) (v 10) 4; rtc gR (v 9) (v 10) 5; v 11; rlw gR (v 9) (v 10); sw gs; v 12; smu gs; v 13; ska gs].
Definition mid1 := subst_tm R2 (list_sub l1_).
Definition mid2 := subst_tm cR2 (list_sub l2_).
Definition l3_ := match s3_ with former _ _ s => s | coh _ _ s => s | _ => sub_empty end.
