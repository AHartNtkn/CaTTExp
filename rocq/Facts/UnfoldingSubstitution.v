(* Expansion of a checked application is capture-avoiding. *)
From CaTTExp.Kernel Require Import Syntax Scope Unfolding.
From CaTTExp.Facts Require Import FiniteSubstitution RenamingSyntax Substitution UnfoldingTraversal.

Section Distribute.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).

Local Lemma rename_opaque_application f s :
  ren f (sub (opaque_argument s) b) =
  sub (opaque_argument (map (ren f) s)) b.
Proof.
  rewrite ren_tm_as_sub at 1. apply sub_tm_comp.
  intros i. rewrite <- (opaque_argument_map (ren f) s i) by reflexivity.
  symmetry. apply ren_tm_as_sub.
Qed.

Local Definition unfold_rename :=
  unfold_traversal h b (fun f i => var (f i)) up_ren eq
    (fun _ _ (same : _ = _) i => f_equal (fun g => var (g i)) same)
    (fun n _ _ (same : _ = _) => f_equal (up_ren n) same)
    rename_opaque_application.

Lemma unfold_ren_ty f A : T (ren_ty f A) = ren_ty f (T A).
Proof. exact (Logic.proj1 unfold_rename A f f eq_refl). Qed.

Lemma unfold_ren_tm f t : U (ren f t) = ren f (U t).
Proof. exact (Logic.proj1 (Logic.proj2 unfold_rename) t f f eq_refl). Qed.

Lemma unfold_ren_value f w :
  unfold_value h b (tr_value (nat -> nat) (fun g i => var (g i)) up_ren f w) =
  tr_value (nat -> nat) (fun g i => var (g i)) up_ren f (unfold_value h b w).
Proof.
  destruct unfold_rename as (_ & _ & _ & _ & _ & same & _).
  exact (same w f f eq_refl).
Qed.

Lemma unfold_wk_value n w :
  unfold_value h b (wk_value n w) = wk_value n (unfold_value h b w).
Proof. apply unfold_ren_value. Qed.

Lemma unfold_wk_ty n A : T (wk_ty n A) = wk_ty n (T A).
Proof. apply unfold_ren_ty. Qed.

Lemma unfold_wk n t : U (wk n t) = wk n (U t).
Proof. apply unfold_ren_tm. Qed.

Local Lemma unfold_under n f g :
  (forall i, U (f i) = g i) ->
  forall i, U (up_sub n f i) = up_sub n g i.
Proof.
  intros agree i. unfold up_sub. destruct (i <? n); [reflexivity|].
  now rewrite unfold_wk, agree.
Qed.

Local Lemma substitute_opaque_application f s :
  sub f (sub (opaque_argument s) b) =
  sub (opaque_argument (map (sub f) s)) b.
Proof. apply sub_tm_comp. intros i. now apply opaque_argument_map. Qed.

Definition unfold_substitution :=
  unfold_traversal h b (fun f i => f i) up_sub (fun f g => forall i, U (f i) = g i)
    (fun _ _ agree i => agree i) unfold_under substitute_opaque_application.

Lemma unfold_sub_ty A f : T (sub_ty f A) = sub_ty (fun i => U (f i)) (T A).
Proof. exact (Logic.proj1 unfold_substitution A f _ (fun _ => eq_refl)). Qed.

Lemma unfold_sub_tm t f : U (sub f t) = sub (fun i => U (f i)) (U t).
Proof. exact (Logic.proj1 (Logic.proj2 unfold_substitution) t f _ (fun _ => eq_refl)). Qed.

Lemma unfold_sub_ctx Γ f :
  unfold_ctx h b (sub_ctx f Γ) = sub_ctx (fun i => U (f i)) (unfold_ctx h b Γ).
Proof.
  induction Γ as [|A Γ IH]; [reflexivity|].
  unfold unfold_ctx in *. cbn [sub_ctx map]. rewrite IH, length_map.
  f_equal. apply (Logic.proj1 unfold_substitution).
  now apply unfold_under.
Qed.

Lemma unfold_at s i : U (at_ s i) = at_ (map U s) i.
Proof.
  unfold at_. rewrite length_map.
  induction s as [|t s IH] in i |- *; destruct i; cbn [map length nth]; try reflexivity.
  exact (IH i).
Qed.

Lemma unfold_instantiate_ty A s :
  T (A[^ s]) = (T A)[^ map U s].
Proof.
  apply (Logic.proj1 unfold_substitution), unfold_at.
Qed.

Lemma unfold_instantiate_tm t s :
  U (t[! s]) = (U t)[! map U s].
Proof.
  apply (Logic.proj1 (Logic.proj2 unfold_substitution)), unfold_at.
Qed.

Lemma opaque_application_substitution s :
  scoped_tm (length s) b -> sub (opaque_argument s) b = b[! s].
Proof.
  intros scope. apply (sub_tm_agree b (length s)); [exact scope|].
  intros i within. unfold opaque_argument, at_.
  now apply nth_indep.
Qed.
End Distribute.
