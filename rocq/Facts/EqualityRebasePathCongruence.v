(* Congruence in the comparison used to rebase a path. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping EqualityDifferenceReadback
  EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation NamedTermSubstitution Presupposition RenamingInduction
  RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SourceSubstitution StructureSourceSubstitution SquareResultCongruence TermFormation TypedRenaming.
Import ListNotations.

Section Congruence.
Context (g : nat) (A : ty) (u v w r : tm).
Local Definition before := cell Eq g A w v.
Local Definition after := cell Eq g A u w.
Local Definition body :=
  equality_path_rebase false g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w) (wk 1 r) (var 0).

Definition equality_path_rebase_path_change f h c :=
  square_result_congruence g before after body f h c.

Local Lemma body_at q : body[! [q]] = equality_path_rebase false g A u v w r q.
Proof.
  unfold body. rewrite equality_path_rebase_substitution, EqualityPointElimination.substitute_at_one_weakening.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [q]).
Qed.

Lemma equality_path_rebase_path_change_typed Sigma Gamma f h c :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma w A) ->
  derivable Sigma (j_tm Gamma r (cell Eq g A u v)) ->
  derivable Sigma (j_tm Gamma f before) ->
  derivable Sigma (j_tm Gamma h before) ->
  derivable Sigma (j_tm Gamma c (eqT before f h)) ->
  derivable Sigma (j_tm Gamma (equality_path_rebase_path_change f h c)
    (eqT after (equality_path_rebase false g A u v w r f) (equality_path_rebase false g A u v w r h))).
Proof.
  intros checked A_type gap u_type v_type w_type r_type f_type h_type c_type.
  assert (before_type : derivable Sigma (j_ty Gamma before))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)).
  assert (after_type : derivable Sigma (j_ty Gamma after)).
  { apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (before_gap : derivable Sigma (j_side (s_gap Eq g before)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (frame : derivable Sigma (j_ctx (before :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [before] _ _ checked frame u_type) as u'.
  pose proof (weaken_typed_term_aligned _ _ [before] _ _ checked frame v_type) as v'.
  pose proof (weaken_typed_term_aligned _ _ [before] _ _ checked frame w_type) as w'.
  pose proof (weaken_typed_term_aligned _ _ [before] _ _ checked frame r_type) as r'.
  pose proof (variable_derivable Sigma (before :: Gamma) 0 before frame eq_refl) as variable.
  assert (A' : derivable Sigma (j_ty (before :: Gamma) (wk_ty 1 A)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked u')).
  assert (gap' : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (body_type : derivable Sigma (j_tm (before :: Gamma) body (wk_ty 1 after)))
    by exact (equality_path_rebase_typed Sigma (before :: Gamma) false g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 w)
      (wk 1 r) (var 0) checked A' gap' u' v' w' r' variable).
  unfold before in before_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ before_type) in c_type.
  pose proof (constant_result_congruence_typed Sigma Gamma g before after body f h c
    checked before_type after_type before_gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t after_type)
    body_type f_type h_type c_type) as result.
  now rewrite !body_at in result.
Qed.
End Congruence.
