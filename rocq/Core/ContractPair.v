(* Induction on c : a ≡_B y with later variables, for a term and a second term that
   depends on it. [later_ok] of Core/ContractLater.v gives a term of A from one at a,
   refl_a. Here S is a type over the same variables and p : A, and from d : A and
   e : S at a, refl_a, d there are p : A and q : S at p. The kernel has no pair types, so
   this needs the value of the induction at refl: [later_entry] joins it to d, and e is
   moved along that cell. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery Core.ContractLater Core.SameArrow.
Import ListNotations.
Section Pair.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).

(* e : S at p is moved along c : p ≡ r *)
Lemma move G W S p r c e : ok_ctx G -> ok_ty G W -> last_gaps W = true -> is_star S = false -> ok_ty (extend G W) S -> last_gaps S = true ->
  ok_tm G p W -> ok_tm G r W -> ok_tm G c (eqv W p r) -> ok_tm G e (subst_ty S (sub_extend (ids (len G)) p)) ->
  { t & ok_tm G t (subst_ty S (sub_extend (ids (len G)) r)) }.
Proof.
  intros wG dW lW sS dS lS dp dr dc de. pose proof (ty_scope K T _ _ dS) as inS. cbn [len] in inS.
  assert (drop : forall x y, subst_ty S (sub_extend (sub_extend (ids (len G)) x) y) = subst_ty S (sub_extend (ids (len G)) x)).
  { intros x y. apply (proj1 unused). cbn [sub_len]. now rewrite ids_len. }
  eexists. rewrite <- (drop r c).
  apply (J_ok cell T rows name_refl G W p S wG dW dp sS); rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto.
  - unfold motive_ctx. apply wk_ty; [|exact dS]. now constructor.
  - now apply ids_into.
  - unfold at_refl. rewrite drop. exact de.
Qed.

Context (P : Ctx K) (B : Ty K) (a : Tm K).
Hypothesis wP : ok_ctx P. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Hypothesis lB : last_gaps B = true.
Local Notation D zs := (later_ctx P B a zs).
Local Notation base zs := (later_base cell P B a zs).
Local Notation kap zs := (later_kap cell P B a zs).
Theorem later_pair zs A S d e : ok_ctx (D zs) -> forallb last_gaps zs = true -> is_star A = false -> ok_ty (D zs) A -> last_gaps A = true -> is_star S = false -> ok_ty (extend (D zs) A) S -> last_gaps S = true ->
  ok_tm (base zs) d (subst_ty A (kap zs)) -> ok_tm (base zs) e (subst_ty S (sub_extend (kap zs) d)) ->
  forall G s, ok_sub G s (D zs) -> { p & { q & ok_tm G p (subst_ty A s) * ok_tm G q (subst_ty S (sub_extend s p)) }%type }.
Proof.
  intros w lz sA dA lA sS dS lS dd de G s args. destruct (later_kap_ok cell T rows name_refl P B a wP dB da lB zs w) as [wb k]. pose proof (ctx_scope K T _ w) as inD.
  destruct (later_entry cell T rows name_refl P B a wP dB da lB zs A d w lz sA dA lA dd) as [l [top_ [c dc]]].
  assert (typed : forall G s, ok_sub G s (D zs) -> ok_tm G (subst_tm l s) (subst_ty A s)) by (intros G' s' h; exact (tm_subst K T _ _ _ h inD _ _ top_)).
  pose proof (ty_subst K T _ _ _ k inD _ dA) as dA0.
  set (n := len (D zs)). set (S1 := subst_ty S (sub_extend (ids n) l)).
  assert (wA : ok_ctx (extend (D zs) A)) by now constructor. pose proof (ty_scope K T _ _ dS) as inS. cbn [len] in inS.
  assert (into1 : ok_sub (D zs) (sub_extend (ids n) l) (extend (D zs) A)) by (constructor; [now apply ids_into|now rewrite (proj1 (subst_ids _))]).
  assert (dS1 : ok_ty (D zs) S1) by exact (ty_subst K T _ _ _ into1 (ctx_scope K T _ wA) _ dS).
  assert (at_ : forall r, sub_len r = n -> subst_ty S1 r = subst_ty S (sub_extend r (subst_tm l r))).
  { intros r lr. unfold S1. rewrite (proj1 (assoc (K := K))) by (cbn [sub_len]; rewrite ids_len; exact inS). cbn [compose]. now rewrite (ids_through _ _ lr) by lia. }
  (* e at the value of the induction *)
  set (A0 := subst_ty A (kap zs)) in *. set (N := len (base zs)). set (S0 := subst_ty S (sub_extend (kap zs) (var N))). pose proof (sub_length T _ _ _ k) as lk.
  assert (dS0 : ok_ty (extend (base zs) A0) S0).
  { assert (into0 : ok_sub (extend (base zs) A0) (sub_extend (kap zs) (var N)) (extend (D zs) A)) by (constructor; [now apply wk_sub_any|apply last_ok]). exact (ty_subst K T _ _ _ into0 (ctx_scope K T _ wA) _ dS). }
  pose proof (sub_scope K T _ _ _ k) as inK.
  assert (at0 : forall p, subst_ty S0 (sub_extend (ids N) p) = subst_ty S (sub_extend (kap zs) p)).
  { intros p. unfold S0. rewrite (proj1 (assoc (K := K))) by (cbn [sub_len]; rewrite lk; exact inS). cbn [compose subst_tm]. f_equal. f_equal; [|now apply sub_last, ids_len].
    rewrite (proj2 (proj2 unused)) by (rewrite ids_len; apply inK). apply (subst_ids N). }
  assert (dl : ok_tm (base zs) (subst_tm l (kap zs)) A0) by exact (typed _ _ k).
  assert (lA0 : last_gaps A0 = true) by (unfold A0; now rewrite last_subst). assert (lS0 : last_gaps S0 = true) by (unfold S0; now rewrite last_subst).
  destruct (sym cell T rows name_refl (base zs) A0 wb dA0 lA0 _ _ dl dd (existT _ c dc)) as [c' dc'].
  destruct (move (base zs) A0 S0 d (subst_tm l (kap zs)) c' e wb dA0 lA0) as [e' de']; auto; try (unfold S0; now destruct S).
  { fold N. now rewrite at0. }
  fold N in de'. rewrite at0, <- at_ in de' by exact lk.
  assert (sS1 : is_star S1 = false) by (unfold S1; now destruct S).
  assert (lS1 : last_gaps S1 = true) by (unfold S1; now rewrite last_subst).
  destruct (later_ok cell T rows name_refl P B a wP dB da lB zs S1 e' w lz sS1 dS1 lS1 de' G s args) as [q dq].
  exists (subst_tm l s), q. split; [now apply typed|]. rewrite at_ in dq by exact (sub_length T _ _ _ args). exact dq.
Qed.
End Pair.
