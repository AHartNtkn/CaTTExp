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
From CaTTExp Require Import Core.BaseChange.CocartSolve Core.BaseChange.CocartRho0 Core.BaseChange.CocartRhoL Core.BaseChange.CocartRho1 Core.BaseChange.CocartRho2 Core.BaseChange.CocartRho3 Core.BaseChange.CocartUnique Core.BaseChange.PairInduction.
From CaTTExp Require Import Core.BaseChange.CocartControlA Core.BaseChange.CocartControlB.
Lemma ty_same (A B : Ty name) : eqb_ty name Kernel.bare_same A B = true -> A = B. Proof. exact (proj1 (Syntax.eqb_sound name Kernel.bare_same (same_name_sound name T)) A B). Qed.
Lemma tm_same (a b : Tm name) : eqb_tm name Kernel.bare_same a b = true -> a = b. Proof. exact (proj1 (proj2 (Syntax.eqb_sound name Kernel.bare_same (same_name_sound name T))) a b). Qed.
Lemma eqv_parts G A a b t : ok_ctx name T G -> ok_tm name T G t (eqv A a b) -> ok_tm name T G a A * ok_tm name T G b A.
Proof. intros g h. pose proof (typed_type name T _ _ _ g h) as k. inversion k; subst. split; assumption. Qed.
Lemma s12_ok : ok_tm name T PQ s12_ (eqv BRQ (v 14) mid2).
Proof.
  destruct (eqv_parts _ _ _ _ _ PQ_ok s2_ok) as [a1 a2]. pose proof s1_ok as b1. pose proof s2_ok as b2. unfold s12_. set (B := BRQ) in *. revert a1 a2 b1 b2. generalize mid1 mid2 s1_ s2_. intros m1 m2 x1 x2 a1 a2 b1 b2.
  refine (puts _ _ _ _ _ _ (fst r12_ok) _ (snd r12_ok) _); [|vmr]. apply (args_known _ _ [7; 8; 9; 10]); [vmc|].
  refine (ok_eq _ _ _ _ a1 _, (ok_eq _ _ _ _ b1 _, (ok_eq _ _ _ _ a2 _, (ok_eq _ _ _ _ b2 _, tt)))); vmr.
Qed.
Definition s13_ := rh_ (l30 ++ [s12_]).
Lemma s13_ok : ok_tm name T PQ s13_ (eqv BRQ (v 14) RRQ).
Proof.
  assert (o : ok_sub name T PQ (list_sub (l30 ++ [s12_])) (ctx_of Drh)).
  { assert (e : ctx_of Drh = extend (ctx_of (firstn 30 Drh)) (nth 30 Drh star)) by vmr. rewrite e. refine (more_ok _ _ _ _ _ _ l30_ok s12_ok _). apply ty_same. vmc. }
  assert (e : s13_ = subst_tm (rh_ (map v (seq 0 31))) (list_sub (l30 ++ [s12_]))) by (apply tm_same; vmc). rewrite e.
  refine (ok_eq _ _ _ _ (Kernel.kernel_subst _ _ _ PQ _ _ _ Drh_ok o rh_ok) _). apply ty_same. vmc.
Qed.
Definition R_ := sub_ r21 (six ++ [v 14; RRQ; s13_]).
Lemma R_ok : ok_tm name T PQ R_ (eqv BRQ RRQ (v 14)).
Proof.
  destruct (eqv_parts _ _ _ _ _ PQ_ok s13_ok) as [a1 a2]. pose proof s13_ok as b1. unfold R_. set (B := BRQ) in *. revert a2 b1. generalize RRQ s13_. intros m1 x1 a2 b1.
  refine (puts _ _ _ _ _ _ (fst r21_ok) _ (snd r21_ok) _); [|vmr]. apply (args_known _ _ [7; 8]); [vmc|].
  refine (ok_eq _ _ _ _ a2 _, (ok_eq _ _ _ _ b1 _, tt)); vmr.
Qed.
