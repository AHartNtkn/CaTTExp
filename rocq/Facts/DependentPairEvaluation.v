(* Evaluate a term on a point and its two dependent fields. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentEqualityFields DependentPairApplication EqualityCongruenceTyping
  Presupposition RenamingSound RenamingSyntax SignatureContextSubstitution SourceSubstitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Section Evaluation.
Context (A C R K : ty) (F : tm).

Theorem dependent_pair_evaluation_typed Sigma Gamma x e r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) F K) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma e (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r (R[^ [e;x]])) ->
  derivable Sigma (j_tm Gamma (F[! [r;e;x]]) (K[^ [r;e;x]])).
Proof.
  intros checked Ft xt et rt.
  assert (args : derivable Sigma (j_args Gamma [r;e;x] [R;C;A])).
  { apply arguments_ext_iff. split; [|exact rt].
    apply arguments_ext_iff. split; [|exact et].
    apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact (term_context _ _ _ _ xt).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  exact (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [R;C;A]
    [r;e;x] F K checked args Ft).
Qed.

Local Definition shift n i := var (n+i).
Theorem dependent_pair_evaluation_weaken Sigma Gamma E :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) F K) ->
  let rho := shift (length E) in
  derivable Sigma (j_tm (sub_ty (up_sub 2 rho) R :: sub_ty (up_sub 1 rho) C :: sub_ty rho A :: E ++ Gamma)
    (sub (up_sub 3 rho) F) (sub_ty (up_sub 3 rho) K)).
Proof.
  intros checked frame Ft rho.
  pose proof (derivable_renaming_aligned Sigma checked _ Ft Gamma (E ++ Gamma) [R;C;A] (Nat.add (length E))
    eq_refl (typed_renaming_weaken Sigma Gamma E frame)) as moved.
  change (derivable Sigma (j_tm
    (sub_ty (up_sub 2 rho) R :: sub_ty (up_sub 1 rho) C :: sub_ty (up_sub 0 rho) A :: E ++ Gamma)
    (ren (up_ren 3 (Nat.add (length E))) F) (ren_ty (up_ren 3 (Nat.add (length E))) K))) in moved.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in moved.
  rewrite ren_tm_as_sub, ren_ty_as_sub,
    <- (SourceSubstitution.sub_agree _ _ _ (up_sub_ren_as_sub 3 (Nat.add (length E)))),
    <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 3 (Nat.add (length E)))) in moved.
  exact moved.
Qed.
End Evaluation.

Section AtFixedPoint.
Context (A C R V : ty) (F x : tm).
Definition dependent_pair_at_point := sub (up_sub 2 (at_ [x])) F.
Definition dependent_pair_over_at_point := sub_ty (up_sub 1 (at_ [x])) R.

Lemma dependent_pair_over_at_point_type e :
  dependent_pair_over_at_point[^ [e]] = R[^ [e;x]].
Proof.
  unfold dependent_pair_over_at_point.
  apply sub_ty_comp. intros [|i]; [reflexivity|].
  rewrite up_sub_shift, (SourceSubstitution.subst_args_cancel_wk [e]). reflexivity.
Qed.

Lemma dependent_pair_at_point_term e r :
  dependent_pair_at_point[! [r;e]] = F[! [r;e;x]].
Proof.
  unfold dependent_pair_at_point.
  apply sub_tm_comp. intros [|[|i]]; [reflexivity|reflexivity|].
  change ((up_sub 2 (at_ [x]) (2+i))[! [r;e]] = at_ [r;e;x] (2+i)).
  rewrite up_sub_shift, (SourceSubstitution.subst_args_cancel_wk [r;e]). reflexivity.
Qed.

Theorem dependent_pair_at_point_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (R :: C :: A :: Gamma) F (wk_ty 2 V)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm (dependent_pair_over_at_point :: C[^ [x]] :: Gamma) dependent_pair_at_point
    (wk_ty 2 (V[^ [x]]))).
Proof.
  intros checked Ft xt.
  pose proof (dependent_pair_map_at_point Sigma Gamma A C R (wk_ty 2 V) F x checked Ft xt) as typed.
  cbv zeta in typed.
  rewrite subst_wk_ty in typed. exact typed.
Qed.
End AtFixedPoint.
