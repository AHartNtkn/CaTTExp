(* The actual generators of the ordinary comma signature. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation PasteSubstitution SourceSubstitution
  SubstitutionJudgment TermFormation.
Import ListNotations.

Theorem comma_generators_typed Σ Γ g N X P n x :
  definitions_ok Σ -> g <= 1 ->
  derivable Σ (j_tm Γ N star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ P star) ->
  derivable Σ (j_tm Γ n (maps [N] P)) ->
  derivable Σ (j_tm Γ x (maps [X] P)) ->
  let Q := comma_ob_sg false g N X P n x in
  let H := gen Q 0 in let a := gen Q 1 in let b := gen Q 2 in
  derivable Σ (j_tm Γ H star) /\
  derivable Σ (j_tm Γ a (maps [H] N)) /\
  derivable Σ (j_tm Γ b (maps [H] X)) /\
  derivable Σ (j_tm Γ (gen Q 3) (cell To g (maps [H] P) (thenm H N P a n) (thenm H X P b x))).
Proof.
  intros checked gap N_typed X_typed P_typed n_typed x_typed Q H a b.
  pose proof (comma_signature_formed Σ Γ false g N X P n x
    checked gap N_typed X_typed P_typed n_typed x_typed) as signature.
  pose proof (generated_structure_typed Σ Γ Last _ signature) as generators.
  change (derivable Σ (j_args Γ [gen Q 3; b; a; H]
    [cell To g (maps [var 2] (wk 3 P))
      (thenm (var 2) (wk 3 N) (wk 3 P) (var 1) (wk 3 n))
      (thenm (var 2) (wk 3 X) (wk 3 P) (var 0) (wk 3 x));
     maps [var 1] (wk 2 X); maps [var 0] (wk 1 N); star])) in generators.
  apply arguments_ext_iff in generators as [generators c_typed].
  apply arguments_ext_iff in generators as [generators b_typed].
  apply arguments_ext_iff in generators as [generators a_typed].
  apply arguments_ext_iff in generators as [_ H_typed].
  change (derivable Σ (j_tm Γ a (maps [H] ((wk (length [H]) N)[! [H]])))) in a_typed.
  change (derivable Σ (j_tm Γ b (maps [H] ((wk (length [a; H]) X)[! [a; H]])))) in b_typed.
  change (derivable Σ (j_tm Γ (gen Q 3)
    (cell To g (maps [H] ((wk (length [b; a; H]) P)[! [b; a; H]]))
      ((thenm (var 2) (wk 3 N) (wk 3 P) (var 1) (wk 3 n))[! [b; a; H]])
      ((thenm (var 2) (wk 3 X) (wk 3 P) (var 0) (wk 3 x))[! [b; a; H]])))) in c_typed.
  rewrite !subst_thenm in c_typed.
  change (derivable Σ (j_tm Γ (gen Q 3)
    (cell To g (maps [H] ((wk (length [b; a; H]) P)[! [b; a; H]]))
      (thenm H ((wk (length [b; a; H]) N)[! [b; a; H]])
        ((wk (length [b; a; H]) P)[! [b; a; H]]) a ((wk (length [b; a; H]) n)[! [b; a; H]]))
      (thenm H ((wk (length [b; a; H]) X)[! [b; a; H]])
        ((wk (length [b; a; H]) P)[! [b; a; H]]) b ((wk (length [b; a; H]) x)[! [b; a; H]]))))) in c_typed.
  rewrite SourceSubstitution.subst_args_cancel_wk in a_typed, b_typed.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [b; a; H]) in c_typed.
  exact (conj H_typed (conj a_typed (conj b_typed c_typed))).
Qed.
