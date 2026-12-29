(* Formation, the lift, and the diagonal of an ordinary pullback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution Presupposition PullConeSubstitution
  RunSound SignatureProjectionTyping SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* The reflected judgments have variable parameters. Typed substitution
   instantiates them over arbitrary well-typed inputs. *)
Local Definition pull_parameters : list ty :=
  [maps [var 2] (var 1); maps [var 2] (var 0); star; star; star].

Local Lemma pull_template_typed Σ :
  derivable Σ (j_tm pull_parameters (pull (var 4) (var 3) (var 2) (var 1) (var 0)) star).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 30 [] _ empty_context). vm_compute. reflexivity.
Qed.

Lemma pull_substitution f E S X p q :
  sub f (pull E S X p q) = pull (sub f E) (sub f S) (sub f X) (sub f p) (sub f q).
Proof. apply subst_pull_part. Qed.

Theorem pull_typed Σ Γ E S X p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  derivable Σ (j_tm Γ (pull E S X p q) star).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed.
  pose proof (pull_template_typed Σ) as template.
  assert (args : derivable Σ (j_sub Γ [q;p;X;S;E] pull_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ E star E_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  change (derivable Σ (j_tm Γ (sub (at_ [q;p;X;S;E]) (pull (var 4) (var 3) (var 2) (var 1) (var 0))) star)) in instance.
  now rewrite pull_substitution in instance.
Qed.

Theorem pull_signature_formed Σ Γ E S X p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  last_signature_over Σ Γ (entries (pull_sg E S X p q)).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed.
  apply (generated_signature_over Σ Γ (pull_sg E S X p q) 0 star).
  now apply pull_typed.
Qed.

Local Definition lift_parameters : list ty :=
  [eqT (maps [var 2] (var 5))
     (thenm (var 2) (var 7) (var 5) (var 1) (var 4))
     (thenm (var 2) (var 6) (var 5) (var 0) (var 3));
   maps [var 1] (var 5); maps [var 0] (var 5); star] ++ pull_parameters.

Local Lemma pull_lift_template_typed Σ :
  derivable Σ (j_tm lift_parameters
    (into_pull (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))
    (maps [var 3] (pull (var 8) (var 7) (var 6) (var 5) (var 4)))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem into_pull_typed Σ Γ E S X p q W e x i :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps [E] X)) ->
  derivable Σ (j_tm Γ q (maps [S] X)) ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ e (maps [W] E)) ->
  derivable Σ (j_tm Γ x (maps [W] S)) ->
  derivable Σ (j_tm Γ i (eqT (maps [W] X) (thenm W E X e p) (thenm W S X x q))) ->
  derivable Σ (j_tm Γ (into_pull E S X p q W e x i) (maps [W] (pull E S X p q))).
Proof.
  intros registry E_typed S_typed X_typed p_typed q_typed W_typed e_typed x_typed i_typed.
  pose proof (pull_lift_template_typed Σ) as template.
  assert (args : derivable Σ (j_sub Γ [i;x;e;W;q;p;X;S;E] lift_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ E star E_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  change (derivable Σ (j_tm Γ
    (sub (at_ [i;x;e;W;q;p;X;S;E]) (into_pull (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)))
    (maps [W] (sub (at_ [i;x;e;W;q;p;X;S;E]) (pull (var 8) (var 7) (var 6) (var 5) (var 4)))))) in instance.
  now rewrite subst_into_pull, pull_substitution in instance.
Qed.

Lemma diagonal_substitution f G Y g :
  sub f (diagonal G Y g) = diagonal (sub f G) (sub f Y) (sub f g).
Proof. unfold diagonal. now rewrite subst_into_pull. Qed.

Local Definition diagonal_parameters : list ty := [maps [var 1] (var 0); star; star].

Local Lemma diagonal_template_typed Σ :
  derivable Σ (j_tm diagonal_parameters (diagonal (var 2) (var 1) (var 0))
    (maps [var 2] (pull (var 2) (var 2) (var 1) (var 0) (var 0)))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem diagonal_typed Σ Γ G Y g :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ G star) ->
  derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ g (maps [G] Y)) ->
  derivable Σ (j_tm Γ (diagonal G Y g) (maps [G] (pull G G Y g g))).
Proof.
  intros registry G_typed Y_typed g_typed.
  pose proof (diagonal_template_typed Σ) as template.
  assert (args : derivable Σ (j_sub Γ [g;Y;G] diagonal_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ G star G_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  change (derivable Σ (j_tm Γ
    (sub (at_ [g;Y;G]) (diagonal (var 2) (var 1) (var 0)))
    (maps [G] (sub (at_ [g;Y;G]) (pull (var 2) (var 2) (var 1) (var 0) (var 0)))))) in instance.
  now rewrite diagonal_substitution, pull_substitution in instance.
Qed.
