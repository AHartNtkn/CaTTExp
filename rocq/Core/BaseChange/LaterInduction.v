(* Induction along ≡ over closed contexts given as lists. *)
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
From CaTTExp Require Import Core.CellsTyped Core.ContractLater.
(* Induction with later variables, for closed contexts given as lists. The term is not named: only its type is used. *)
Definition jD (P : list (Ty name)) B a zs := ctx_of (P ++ [B; eqv B a (v (length P))] ++ zs).
Definition jB (P : list (Ty name)) B a zs := later_base n_cell (ctx_of P) B a (rev zs).
Definition jA (P : list (Ty name)) B a zs A := subst_ty A (later_kap n_cell (ctx_of P) B a (rev zs)).
Lemma jD_is P B a zs : later_ctx (ctx_of P) B a (rev zs) = jD P B a zs.
Proof.
  unfold jD, ctx_of. rewrite !fold_left_app. cbn [fold_left]. assert (l : forall Q : list (Ty name), len (fold_left (@extend name) Q empty) = length Q).
  { intros Q. rewrite <- (rev_involutive Q). induction (rev Q) as [|A q IH]; [reflexivity|]. cbn [rev]. rewrite fold_left_app, length_app. cbn. rewrite IH. lia. }
  rewrite <- (rev_involutive zs) at 2. induction (rev zs) as [|A q IH]; cbn [later_ctx rev].
  - unfold motive_ctx. cbn. now rewrite l.
  - rewrite fold_left_app. cbn. now rewrite <- IH.
Qed.
Lemma J_later P B a zs A d :
  ok_ctx name T (ctx_of P) -> ok_ty name T (ctx_of P) B -> ok_tm name T (ctx_of P) a B -> last_gaps B = true ->
  ok_ctx name T (jD P B a zs) -> is_star A = false -> ok_ty name T (jD P B a zs) A -> last_gaps A = true ->
  ok_tm name T (jB P B a zs) d (jA P B a zs A) -> forall G s, ok_sub name T G s (jD P B a zs) -> { t & ok_tm name T G t (subst_ty A s) }.
Proof.
  intros wP dB da lB wD sA dA lA dd G s hs. rewrite <- jD_is in wD, dA, hs.
  refine (later_ok n_cell T (Kernel.kernel_globular _ _) _ (ctx_of P) B a wP dB da lB (rev zs) A d wD sA dA lA dd G s hs).
  exact (Kernel.same_head_refl _ (fun a : Empty_set => match a with end)).
Qed.
