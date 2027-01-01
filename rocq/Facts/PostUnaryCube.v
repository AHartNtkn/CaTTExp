(* Unary postcomposition on equalities between parallel squares. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution PostcompositionSubstitution Presupposition RunSound
  PostUnaryEqComparison SubstitutionJudgment TermFormation.
Import ListNotations.

Local Abbreviation v := var.
Local Definition unary_equality W X a b := eqm W X a b.
Local Definition unary_eq_comparison W X a b t u := eqq W X a b t u.

Definition post_unary_cube W X L a b t u h k e p :=
  postc (Cel (view (eqT (unary_eq_comparison W X a b t u) h k)) e) L p.

Lemma post_unary_cube_substitution f W X L a b t u h k e p :
  sub_cel f (post_unary_cube W X L a b t u h k e p) =
  post_unary_cube (sub f W) (sub f X) (sub f L) (sub f a) (sub f b)
    (sub f t) (sub f u) (sub f h) (sub f k) (sub f e) (sub f p).
Proof.
  unfold post_unary_cube.
  rewrite postc_substitution by discriminate.
  now rewrite <- view_substitution.
Qed.

Local Definition comparison_parameters : list ty :=
  tel_ctx [star;star;star;maps [v 1] (v 2);maps [v 0] (v 1);maps [v 0] (v 1);
    unary_equality (v 0) (v 1) (v 4) (v 5); unary_equality (v 0) (v 1) (v 4) (v 5);
    unary_eq_comparison (v 0) (v 1) (v 4) (v 5) (v 6) (v 7);
    unary_eq_comparison (v 0) (v 1) (v 4) (v 5) (v 6) (v 7);
    eqT (unary_eq_comparison (v 0) (v 1) (v 4) (v 5) (v 6) (v 7)) (v 8) (v 9)].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma post_unary_cube_template Σ :
  let e := post_unary_cube (v 10) (v 9) (v 8) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) (v 7) in
  derivable Σ (j_tm comparison_parameters (term e) (ty_of (hom_of e))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem post_unary_cube_typed Σ Γ W X L a b t u h k e p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  derivable Σ (j_tm Γ a (maps [W] X)) ->
  derivable Σ (j_tm Γ b (maps [W] X)) ->
  derivable Σ (j_tm Γ t (unary_equality W X a b)) ->
  derivable Σ (j_tm Γ u (unary_equality W X a b)) ->
  derivable Σ (j_tm Γ h (unary_eq_comparison W X a b t u)) ->
  derivable Σ (j_tm Γ k (unary_eq_comparison W X a b t u)) ->
  derivable Σ (j_tm Γ e (eqT (unary_eq_comparison W X a b t u) h k)) ->
  let image := post_unary_cube W X L a b t u h k e p in
  derivable Σ (j_tm Γ (term image) (ty_of (hom_of image))).
Proof.
  intros registry W_typed X_typed L_typed p_typed a_typed b_typed t_typed u_typed h_typed k_typed e_typed image.
  pose proof (post_unary_cube_template Σ) as template.
  assert (args : derivable Σ (j_sub Γ [e;k;h;u;t;b;a;p;L;X;W] comparison_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  set (T := post_unary_cube (v 10) (v 9) (v 8) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0) (v 7)).
  change (derivable Σ (j_tm comparison_parameters (term T) (ty_of (hom_of T)))) in template.
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  set (f := at_ [e;k;h;u;t;b;a;p;L;X;W]).
  change (derivable Σ (j_tm Γ (term (sub_cel f T)) (sub_ty f (ty_of (hom_of T))))) in instance.
  rewrite <- ty_of_substitution in instance.
  change (derivable Σ (j_tm Γ (term (sub_cel f T)) (ty_of (hom_of (sub_cel f T))))) in instance.
  unfold T in instance. rewrite post_unary_cube_substitution in instance. exact instance.
Qed.


Lemma post_unary_cube_type W X B a b t u h k e p :
  ty_of (hom_of (post_unary_cube W X B a b t u h k e p)) =
  eqT (ty_of (hom_of (post_unary_eq_comparison W X B a b t u h p)))
    (term (post_unary_eq_comparison W X B a b t u h p))
    (term (post_unary_eq_comparison W X B a b t u k p)).
Proof. cbv; reflexivity. Qed.
