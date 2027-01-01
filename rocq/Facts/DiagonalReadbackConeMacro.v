(* A checked substitution template for the cone map comparison on a diagonal. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution DiagonalIdentityComparison
  DiagonalRetractionPasting DiagonalPathSubstitution NamedTermSubstitution PasteSubstitution
  Presupposition PullbackFormation PullbackProjectionComparison PullbackConeSquareEndpointRebase
  RuleScope RunSound PullbackSquareSubstitution SourceSubstitution SubstitutionJudgment TermFormation TypingScope.
Import ListNotations.
Local Abbreviation v := var.

Local Definition D X B p := pull X X B p p.
Local Definition leg X B p i := gen (pull_sg X X B p p) i.
Local Definition projected W X B p f i := thenm W (D X B p) X f (leg X B p i).
Local Definition on_base W X B p a := thenm W X B a p.
Local Definition seed W X B p b := reflT (mapT W B) (on_base W X B p b).
Local Definition center W X B p b := into_pull X X B p p W b b (seed W X B p b).
Local Definition square W X B p f :=
  cone_square_path W (D X B p) X X B f (leg X B p 1) (leg X B p 2) p p (leg X B p 3).
Local Definition H W X B p b f l r :=
  let a0 := projected W X B p f 1 in let a1 := projected W X B p f 2 in
  DiagonalRetractionPasting.route W B (on_base W X B p a0) (on_base W X B p a1) (on_base W X B p b)
    (DiagonalRetractionPasting.post W X B a0 b p l) (DiagonalRetractionPasting.post W X B a1 b p r)
    (square W X B p f).
Local Definition parameters :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (D (v 1) (v 2) (v 3));
   eqm (v 0) (v 1) (projected (v 0) (v 1) (v 2) (v 3) (v 5) 1) (v 4);
   eqm (v 0) (v 1) (projected (v 0) (v 1) (v 2) (v 3) (v 5) 2) (v 4);
   H (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)].
Local Definition macro_context :=
  H (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) :: tel_ctx (firstn 8 parameters).
Local Definition template :=
  pullback_comparison_from_commuting_projections (v 7) (v 7) (v 6) (v 5) (v 5) (v 8) (v 4) (v 4)
    (seed (v 8) (v 7) (v 6) (v 5) (v 4)) (v 3) (v 2) (v 1) (v 0).
Local Definition template_type := eqm (v 8) (D (v 7) (v 6) (v 5))
  (center (v 8) (v 7) (v 6) (v 5) (v 4)) (v 3).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma template_typed :
  derivable [] (j_tm macro_context template template_type).
Proof.
  assert (checked : definitions_ok []) by constructor.
  unfold template, template_type, center.
  apply pullback_comparison_from_commuting_projections_typed; [exact checked|..].
  all: try solve [apply (run_sound [] 24 [] _ empty_context); vm_compute; reflexivity].
  all: apply (run_sound [] 32 [] _ empty_context); vm_compute; reflexivity.
Qed.

Definition diagonal_readback_cone W X B p b f l r h :=
  template[! [h;r;l;f;b;p;B;X;W]].

Local Lemma subst_D rho X B p :
  sub rho (D X B p) = D (sub rho X) (sub rho B) (sub rho p).
Proof. unfold D. apply pull_substitution. Qed.
Local Lemma subst_projected rho W X B p f i :
  sub rho (projected W X B p f i) =
    projected (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho f) i.
Proof. unfold projected, leg. now rewrite subst_thenm, subst_D, subst_pull_part. Qed.
Local Lemma subst_seed rho W X B p b :
  sub rho (seed W X B p b) = seed (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho b).
Proof.
  unfold seed, on_base. rewrite subst_reflT, subst_thenm. reflexivity.
Qed.
Local Lemma subst_H rho W X B p b f l r :
  sub_ty rho (H W X B p b f l r) =
    H (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho b) (sub rho f) (sub rho l) (sub rho r).
Proof.
  unfold H, DiagonalRetractionPasting.route, DiagonalRetractionPasting.chain,
    DiagonalRetractionPasting.loop. cbv zeta.
  rewrite subst_eqq, !DiagonalPathSubstitution.sub_chain, subst_reflT.
  unfold DiagonalRetractionPasting.post, on_base, square, leg.
  rewrite !DiagonalPathSubstitution.post_equation_substitution,
    cone_square_path_substitution, !subst_thenm, !subst_projected, subst_D, !subst_pull_part.
  reflexivity.
Qed.

Theorem diagonal_readback_cone_typed Sigma Gamma W X B p b f l r h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W (D X B p))) ->
  derivable Sigma (j_tm Gamma l (eqm W X (projected W X B p f 1) b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X (projected W X B p f 2) b)) ->
  derivable Sigma (j_tm Gamma h (H W X B p b f l r)) ->
  derivable Sigma (j_tm Gamma (diagonal_readback_cone W X B p b f l r h)
    (eqm W (D X B p) (center W X B p b) f)).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type l_type r_type h_type.
  pose proof (derivable_registry_extension [] Sigma _ template_typed) as typed.
  assert (args : derivable Sigma (j_sub Gamma [h;r;l;f;b;p;B;X;W] macro_context)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ typed)|].
    apply arguments_ext_iff. split.
    2: change (derivable Sigma (j_tm Gamma h
      (sub_ty (at_ [r;l;f;b;p;B;X;W]) (H (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))))).
    2: rewrite subst_H; exact h_type.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args typed) as result.
  unfold template_type in result. rewrite subst_eqm, subst_D in result.
  unfold center at 1 in result.
  unfold into_pull in result.
  rewrite PullbackSquareSubstitution.sub_pull_lift in result. cbn [sub_args map] in result.
  rewrite subst_seed in result.
  exact result.
Qed.

Local Lemma template_scoped : scoped_tm 9 template.
Proof.
  assert (results : term_result_scope []).
  { apply scoped_registry_term_results. constructor. }
  exact (Logic.proj1 (Logic.proj2 (derivable_term_scope [] results _ _ _ template_typed))).
Qed.

Lemma diagonal_readback_cone_substitution rho W X B p b f l r h :
  sub rho (diagonal_readback_cone W X B p b f l r h) =
  diagonal_readback_cone (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho b) (sub rho f) (sub rho l) (sub rho r) (sub rho h).
Proof.
  unfold diagonal_readback_cone. rewrite subst_scoped_macro; [reflexivity|exact template_scoped].
Qed.
