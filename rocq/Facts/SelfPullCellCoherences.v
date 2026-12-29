(* Whiskering and composing the equality cells used in the self-pull comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound CompleteSubstitution ConeSubstitution ContractionReflexivityTyping
  PasteSubstitution Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition whisk_parameters :=
  [eqm (v 4) (v 3) (v 1) (v 0); mapT (v 3) (v 2); mapT (v 2) (v 1);
   mapT (v 2) (v 1); star; star; star].

Local Lemma wh_template Σ : derivable Σ (j_tm whisk_parameters (wh (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
  (eqm (v 6) (v 4) (thenm (v 6) (v 5) (v 4) (v 3) (v 2)) (thenm (v 6) (v 5) (v 4) (v 3) (v 1)))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 28 [] _ empty_context). vm_compute. reflexivity.
Qed.

Lemma wh_typed Σ Γ W E X u f g i :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ u (mapT W E)) ->
  derivable Σ (j_tm Γ f (mapT E X)) -> derivable Σ (j_tm Γ g (mapT E X)) ->
  derivable Σ (j_tm Γ i (eqm E X f g)) ->
  derivable Σ (j_tm Γ (wh W E X u f g i) (eqm W X (thenm W E X u f) (thenm W E X u g))).
Proof.
  intros registry W_typed E_typed X_typed u_typed f_typed g_typed i_typed.
  pose proof (wh_template Σ) as template.
  assert (args : derivable Σ (j_sub Γ [i; g; f; u; X; E; W] whisk_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  rewrite subst_wh, subst_eqm in instance. repeat rewrite subst_thenm in instance. exact instance.
Qed.

Local Definition equality_span_template := glue (Hm (v 8) (v 7) (v 6) (v 5))
  [v 4; v 3; v 2] [(1, 0, v 1); (1, 2, v 0)] 0 2.
Local Definition equality_span_domain := match equality_span_template with coh D _ _ => D | _ => [] end.
Local Definition equality_span_codomain := match equality_span_template with coh _ A _ => A | _ => star end.

Local Lemma equality_span_codomain_formed Σ : derivable Σ (j_ty equality_span_domain equality_span_codomain).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 24 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem equality_span_typed Σ Γ W X f g a c b e d :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W X)) -> derivable Σ (j_tm Γ g (mapT W X)) ->
  derivable Σ (j_tm Γ a (eqm W X f g)) -> derivable Σ (j_tm Γ c (eqm W X f g)) ->
  derivable Σ (j_tm Γ b (eqm W X f g)) -> derivable Σ (j_tm Γ e (eqq W X f g c a)) ->
  derivable Σ (j_tm Γ d (eqq W X f g c b)) ->
  derivable Σ (j_tm Γ (glue (Hm W X f g) [a; c; b] [(1, 0, e); (1, 2, d)] 0 2) (eqq W X f g a b)).
Proof.
  intros W_typed X_typed f_typed g_typed a_typed c_typed b_typed e_typed d_typed.
  set (args := [d; e; b; c; a; g; f; X; W]).
  change (derivable Σ (j_tm Γ (coh equality_span_domain equality_span_codomain args) (equality_span_codomain[^ args]))).
  apply reflexivity_apply_coherence.
  - apply equality_span_codomain_formed.
  - apply (coherent_b_sound 12). vm_compute. reflexivity.
  - apply (Logic.proj2 (substitution_iff Σ Γ args equality_span_domain)).
    refine (conj (type_context Σ _ _ (equality_span_codomain_formed Σ)) _).
    do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 5 (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.
