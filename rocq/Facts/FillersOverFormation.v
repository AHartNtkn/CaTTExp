(* Formation of the ordinary filler signature. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution Presupposition RunSound SignatureProjectionTyping
  ScopeReflection SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition fillers_parameters := [maps [var 1] (var 0); star; star].
Local Definition fillers_template := gen (fillers_over (var 2) (var 1) (var 0)) 0.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

(* Reflection is only on the fixed signature template with three variables. *)
Local Lemma fillers_template_typed : derivable [] (j_tm fillers_parameters fillers_template star).
Proof. apply (run_sound [] 36 [] _ empty_context). vm_compute. reflexivity. Qed.

Lemma fillers_over_substitution f X L p :
  sub_sg f (fillers_over X L p) = fillers_over (sub f X) (sub f L) (sub f p).
Proof.
  unfold fillers_over, sig, sig_with. cbn zeta.
  match goal with |- sub_sg _ (sub_sg _ ?P) = _ => set (template := P) end.
  assert (scope : scoped_tm 3 (gen template 0)).
  { unfold template. apply check_tm_scope_sound. vm_compute. reflexivity. }
  pose proof (subst_scoped_macro f (gen template 0) [p; L; X] scope) as same.
  exact (f_equal (fun t => match t with gen P _ => P | _ => Sg Last [] end) same).
Qed.

Local Lemma fillers_template_instance X L p :
  fillers_template[! [p; L; X]] = gen (fillers_over X L p) 0.
Proof.
  change (gen (sub_sg (at_ [p; L; X]) (fillers_over (var 2) (var 1) (var 0))) 0 =
    gen (fillers_over X L p) 0).
  now rewrite fillers_over_substitution.
Qed.

Theorem fillers_over_object_typed Σ Γ X L p :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  derivable Σ (j_tm Γ (gen (fillers_over X L p) 0) star).
Proof.
  intros checked X_typed L_typed p_typed.
  pose proof (derivable_registry_extension [] Σ _ fillers_template_typed) as template.
  assert (args : derivable Σ (j_sub Γ [p; L; X] fillers_parameters)).
  { apply substitution_iff. split; [exact (term_context Σ _ _ _ template)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ X star X_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as instance.
  rewrite fillers_template_instance in instance. exact instance.
Qed.

Theorem fillers_over_signature_formed Σ Γ X L p :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ L star) ->
  derivable Σ (j_tm Γ p (maps [X] L)) ->
  last_signature_over Σ Γ (entries (fillers_over X L p)).
Proof.
  intros checked X_typed L_typed p_typed.
  apply (generated_signature_over Σ Γ (fillers_over X L p) 0 star).
  now apply fillers_over_object_typed.
Qed.
