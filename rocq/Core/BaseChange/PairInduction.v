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
(* A pair of terms by induction, over any context CG with two types A1, S1 *)
From CaTTExp Require Import Core.BaseChange.LaterInduction Core.ContractPair Core.ContractLater.
Lemma J_pair P B a zs A S d e :
  ok_ctx name T (ctx_of P) -> ok_ty name T (ctx_of P) B -> ok_tm name T (ctx_of P) a B -> last_gaps B = true ->
  ok_ctx name T (jD P B a zs) -> is_star A = false -> ok_ty name T (jD P B a zs) A -> last_gaps A = true ->
  is_star S = false -> ok_ty name T (extend (jD P B a zs) A) S -> last_gaps S = true ->
  ok_tm name T (jB P B a zs) d (jA P B a zs A) -> ok_tm name T (jB P B a zs) e (subst_ty S (sub_extend (later_kap n_cell (ctx_of P) B a (rev zs)) d)) ->
  forall G s, ok_sub name T G s (jD P B a zs) -> { p & { q & ok_tm name T G p (subst_ty A s) * ok_tm name T G q (subst_ty S (sub_extend s p)) }%type }.
Proof.
  intros wP dB da lB wD sA dA lA sS dS lS dd de G s hs. rewrite <- jD_is in wD, dA, hs, dS.
  refine (later_pair n_cell T (Kernel.kernel_globular _ _) _ (ctx_of P) B a wP dB da lB (rev zs) A S d e wD sA dA lA sS dS lS dd de G s hs).
  exact (Kernel.same_head_refl _ (fun a : Empty_set => match a with end)).
Qed.
Lemma list_sub_len (l : list (Tm name)) : sub_len (list_sub l) = length l.
Proof. assert (g : forall l (r : Sub name), sub_len (fold_left sub_extend l r) = sub_len r + length l) by (clear l; intros l; induction l as [|? l IH]; intros r; cbn [fold_left length]; [lia|rewrite IH; cbn [sub_len]; lia]); apply g. Qed.
Lemma compose_fold (l : list (Tm name)) s : forall r : Sub name, compose (fold_left sub_extend l r) s = fold_left sub_extend (map (fun t => subst_tm t s) l) (compose r s).
Proof. induction l as [|t l IH]; intros r; cbn [fold_left map]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma compose_list (l : list (Tm name)) (s : Sub name) : compose (list_sub l) s = list_sub (map (fun t => subst_tm t s) l). Proof. unfold list_sub. rewrite compose_fold. reflexivity. Qed.
Lemma ty_list (A : Ty name) (l : list (Tm name)) (s : Sub name) : ty_in (length l) A = true -> subst_ty (subst_ty A (list_sub l)) s = subst_ty A (list_sub (map (fun t => subst_tm t s) l)).
Proof. intros h. rewrite (proj1 Syntax.assoc) by (rewrite list_sub_len; exact h). now rewrite compose_list. Qed.
Lemma snoc_sub (l : list (Tm name)) t : list_sub (l ++ [t]) = sub_extend (list_sub l) t. Proof. unfold list_sub. now rewrite fold_left_app. Qed.
Lemma not_star (A : Ty name) l : is_star (subst_ty A l) = is_star A. Proof. now destruct A. Qed.
Section Pair.
Context (CG : Ctx name) (A1 S1 : Ty name) (CG_ok : ok_ctx name T CG) (A1_ty : ok_ty name T CG A1) (S1_ty : ok_ty name T (extend CG A1) S1).
Context (sA1 : is_star A1 = false) (sS1 : is_star S1 = false) (lA1 : last_gaps A1 = true) (lS1 : last_gaps S1 = true).
Lemma CGA_ok : ok_ctx name T (extend CG A1). Proof. now constructor. Qed.
Lemma scA : ty_in (len CG) A1 = true. Proof. exact (ty_scope name T CG _ A1_ty). Qed.
Lemma scS : ty_in (S (len CG)) S1 = true. Proof. exact (ty_scope name T _ _ S1_ty). Qed.
Definition pair_at G z := {p : Tm name & {q : Tm name & (ok_tm name T G p (subst_ty A1 (list_sub z)) * ok_tm name T G q (subst_ty S1 (list_sub (z ++ [p]))))%type}}.
Lemma step P B a zs kl m : m = len (jD P B a zs) -> length kl = len CG -> forallb (tm_in m) kl = true ->
  ok_ctx name T (ctx_of P) -> ok_ty name T (ctx_of P) B -> ok_tm name T (ctx_of P) a B -> last_gaps B = true -> ok_ctx name T (jD P B a zs) -> ok_sub name T (jD P B a zs) (list_sub kl) CG ->
  pair_at (jB P B a zs) (map (fun t => subst_tm t (later_kap n_cell (ctx_of P) B a (rev zs))) kl) ->
  forall G s, ok_sub name T G s (jD P B a zs) -> pair_at G (map (fun t => subst_tm t s) kl).
Proof.
  intros em lk ik wP dB da lB wD hk [d [e [hd he]]] G s hs. set (kp := later_kap n_cell (ctx_of P) B a (rev zs)) in *. set (D := jD P B a zs) in *.
  set (A := subst_ty A1 (list_sub kl)). set (S := subst_ty S1 (list_sub (kl ++ [v m]))).
  assert (dA : ok_ty name T D A) by exact (ty_subst name T _ _ _ hk (ctx_scope name T _ CG_ok) _ A1_ty).
  assert (wDA : ok_ctx name T (extend D A)) by now constructor.
  assert (hk' : ok_sub name T (extend D A) (list_sub (kl ++ [v m])) (extend CG A1)).
  { rewrite snoc_sub. constructor; [exact (wk_sub_any T D A _ _ wD CG_ok hk)|]. rewrite em. exact (last_ok T D A). }
  assert (dS : ok_ty name T (extend D A) S) by exact (ty_subst name T _ _ _ hk' (ctx_scope name T _ CGA_ok) _ S1_ty).
  assert (into : forall r p, sub_len r = m -> map (fun t => subst_tm t (sub_extend r p)) (kl ++ [v m]) = map (fun t => subst_tm t r) kl ++ [p]).
  { intros r p lr. rewrite map_app. f_equal.
    - apply map_ext_in. intros t ht. rewrite forallb_forall in ik. apply (proj1 (proj2 unused)). rewrite lr. exact (ik t ht).
    - cbn [map subst_tm]. f_equal. rewrite <- lr. now apply sub_last. }
  assert (atA : forall r, subst_ty A r = subst_ty A1 (list_sub (map (fun t => subst_tm t r) kl))) by (intros r; apply ty_list; rewrite lk; exact scA).
  assert (atS : forall r p, sub_len r = m -> subst_ty S (sub_extend r p) = subst_ty S1 (list_sub (map (fun t => subst_tm t r) kl ++ [p]))).
  { intros r p lr. unfold S. rewrite ty_list by (rewrite length_app, lk; cbn [length]; rewrite Nat.add_1_r; exact scS). now rewrite into. }
  assert (lkp : sub_len kp = m) by (unfold kp; rewrite later_kap_len, em; unfold D; now rewrite <- jD_is).
  
  assert (lA : last_gaps A = true) by (unfold A; now rewrite last_subst). assert (lS : last_gaps S = true) by (unfold S; now rewrite last_subst).
  assert (zA : is_star A = false) by (unfold A; now rewrite not_star). assert (zS : is_star S = false) by (unfold S; now rewrite not_star).
  destruct (J_pair P B a zs A S d e wP dB da lB wD zA dA lA zS dS lS) with (G := G) (s := s) as [p [q [hp hq]]]; [unfold jA; fold kp; now rewrite atA|fold kp; now rewrite atS|exact hs|].
  exists p, q. rewrite atA in hp. rewrite atS in hq by (rewrite em; exact (sub_length T _ _ _ hs)). split; assumption.
Qed.
End Pair.
