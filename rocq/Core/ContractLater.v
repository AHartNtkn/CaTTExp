(* Induction on c : a ≡_B y with later variables that depend on y and c. The context
   is Θ, y : B, c : a ≡ y, followed by any entries. The rule (con) contracts a pair at
   the end of a context. The statement with later entries follows from it, and from its
   value (con-β), by the induction of Core/LaterEntries.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractDeep Core.ContractInduction Core.InductionEvery Core.LaterEntries.
Import ListNotations.

Section Later.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).
Context (P : Ctx K) (B : Ty K) (a : Tm K).
Local Notation n := (len P).
(* The later entries, the last first. κ sends y to a, c to refl, and keeps the rest. *)
Fixpoint later_ctx (zs : list (Ty K)) : Ctx K := match zs with [] => motive_ctx P B a | A :: zs => extend (later_ctx zs) A end.
Fixpoint later_kap (zs : list (Ty K)) : Sub K := match zs with [] => start cell P B a | _ :: zs => sub_extend (later_kap zs) (var (n + length zs)) end.
Fixpoint later_base (zs : list (Ty K)) : Ctx K := match zs with [] => P | A :: zs => extend (later_base zs) (subst_ty A (later_kap zs)) end.
Lemma later_len zs : len (later_ctx zs) = S (S n) + length zs. Proof. induction zs as [|A zs IH]; cbn [later_ctx len length]; [cbn; lia|]. rewrite IH. lia. Qed.
Lemma later_base_len zs : len (later_base zs) = n + length zs. Proof. induction zs as [|A zs IH]; cbn [later_base len length]; lia. Qed.
Lemma later_kap_len zs : sub_len (later_kap zs) = len (later_ctx zs).
Proof. induction zs as [|A zs IH]; cbn [later_kap later_ctx sub_len len]; [unfold start; cbn [sub_len]; now rewrite ids_len|now rewrite IH]. Qed.

(* In the form of Core/LaterEntries.v *)
Lemma later_ext zs : later_ctx zs = ext (motive_ctx P B a) zs. Proof. induction zs as [|A zs IH]; [reflexivity|]. cbn [later_ctx ext]. now rewrite IH. Qed.
Lemma later_up zs : later_kap zs = up n (start cell P B a) (length zs). Proof. induction zs as [|A zs IH]; [reflexivity|]. cbn [later_kap up length]. now rewrite IH. Qed.
Lemma later_tsub zs : later_base zs = ext P (tsub n (start cell P B a) zs). Proof. induction zs as [|A zs IH]; [reflexivity|]. cbn [later_base tsub ext]. now rewrite IH, later_up. Qed.
End Later.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Context (P : Ctx K) (B : Ty K) (a : Tm K).
Hypothesis wP : ok_ctx P. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Hypothesis lB : last_gaps B = true.
Local Notation D zs := (later_ctx P B a zs).
Local Notation base zs := (later_base cell P B a zs).
Local Notation kap zs := (later_kap cell P B a zs).
Lemma later_kap_ok zs : ok_ctx (D zs) -> ok_ctx (base zs) * ok_sub (base zs) (kap zs) (D zs).
Proof.
  induction zs as [|A zs IH]; intros w.
  - split; [exact wP|]. exact (start_ok cell T P B a wP dB da (refl_typed_at cell T P B a (refl_any cell T rows name_refl P B dB lB) (last_low B lB) dB da)).
  - cbn [later_ctx] in w. inversion w as [|? ? w1 t1]; subst. destruct (IH w1) as [wb k]. pose proof (ty_subst K T _ _ _ k (ctx_scope K T _ w1) _ t1) as t2. cbn [later_base later_kap later_ctx].
    assert (w2 : ok_ctx (extend (base zs) (subst_ty A (kap zs)))) by now constructor. split; [exact w2|]. constructor; [now apply wk_sub_any|]. rewrite <- (later_base_len cell P B a zs). apply last_ok.
Qed.
(* From d : A[κ] over what is left, a term of A, and a cell from its value at κ to d *)
Theorem later_entry zs A d : ok_ctx (D zs) -> forallb last_gaps zs = true -> is_star A = false -> ok_ty (D zs) A -> last_gaps A = true -> ok_tm (base zs) d (subst_ty A (kap zs)) ->
  { p & (ok_tm (D zs) p A * { b & ok_tm (base zs) b (eqv (subst_ty A (kap zs)) (subst_tm p (kap zs)) d) })%type }.
Proof.
  intros w lz sA dA lA dd. rewrite later_tsub, later_up in *. rewrite later_ext in *.
  apply (entries cell T (fun co ix r h => rows (con_name co) ix r h eq_refl) name_refl last_gaps) with (k := length zs); auto.
  - exact last_subst.
  - intros G C x wG dC lC dx. exact (refl_typed_at cell T G C x (refl_any cell T rows name_refl G C dC lC) (last_low C lC) dC dx).
  - intros G C x s _ lC. apply refl_subst, low_lists, last_low, lC.
Qed.
(* The same at any arguments *)
Theorem later_ok zs A d : ok_ctx (D zs) -> forallb last_gaps zs = true -> is_star A = false -> ok_ty (D zs) A -> last_gaps A = true -> ok_tm (base zs) d (subst_ty A (kap zs)) ->
  forall G s, ok_sub G s (D zs) -> { t & ok_tm G t (subst_ty A s) }.
Proof.
  intros w lz sA dA lA dd G s args. destruct (later_entry zs A d w lz sA dA lA dd) as [p [dp _]].
  exists (subst_tm p s). exact (tm_subst K T _ _ _ args (ctx_scope K T _ w) _ _ dp).
Qed.
End Typed.
