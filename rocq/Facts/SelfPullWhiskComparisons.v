(* Comparisons for deleting the right unit and combining two input whiskerings. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution PasteSubstitution Presupposition RunSound
  SelfPullDataSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition around_parameters :=
  [eqm (v 5) (v 3) (thenm (v 5) (v 4) (v 3) (v 2) (v 1))
    (thenm (v 5) (v 3) (v 3) (v 0) (id_ob (v 3)));
   mapT (v 4) (v 2); mapT (v 2) (v 1); mapT (v 2) (v 1); star; star; star].

Local Lemma around_template Σ :
  let W := v 6 in let E := v 5 in let X := v 4 in let u := v 3 in let p := v 2 in let q := v 1 in let i := v 0 in
  let f := thenm W E X u p in let g := thenm W X X q (id_ob X) in
  derivable Σ (j_tm around_parameters (around_eq W E X u p q i)
    (eqq W X f g i (around W E X u p q (strip W X f q i)))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem around_eq_typed Σ Γ W E X u p q i :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ u (mapT W E)) -> derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ q (mapT W X)) ->
  let f := thenm W E X u p in let g := thenm W X X q (id_ob X) in
  derivable Σ (j_tm Γ i (eqm W X f g)) ->
  derivable Σ (j_tm Γ (around_eq W E X u p q i) (eqq W X f g i (around W E X u p q (strip W X f q i)))).
Proof.
  intros registry W_typed E_typed X_typed u_typed p_typed q_typed f g i_typed.
  pose proof (around_template Σ) as template.
  assert (args : derivable Σ (j_sub Γ [i; q; p; u; X; E; W] around_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - do 3 (apply arguments_ext_iff; split; [|assumption]).
      do 4 (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  cbv zeta in instance. rewrite subst_around_eq, subst_eqq, subst_around, subst_strip in instance.
  repeat rewrite subst_thenm in instance. now rewrite subst_identity in instance.
Qed.

Local Definition whisk_two_parameters :=
  [eqm (v 5) (v 4) (v 1) (v 0); mapT (v 4) (v 3); mapT (v 3) (v 2);
   mapT (v 3) (v 2); mapT (v 3) (v 2); star; star; star; star].

Local Lemma whisk_two_template Σ :
  let W := v 8 in let E := v 7 in let U := v 6 in let X := v 5 in
  let u := v 4 in let m := v 3 in let f := v 2 in let g := v 1 in let i := v 0 in
  let k := thenm W E U u m in let kf := thenm W U X k f in let kg := thenm W U X k g in
  derivable Σ (j_tm whisk_two_parameters (whisk2 W E U X u m f g i)
    (eqq W X kf kg (Fw W E X u (thenm E U X m f) (thenm E U X m g)
      (wh E U X m f g i) kf (assoc3 W E U X u m f) kg (assoc3 W E U X u m g))
      (wh W U X k f g i))).
Proof.
  cbn zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem whisk2_typed Σ Γ W E U X u m f g i :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ u (mapT W E)) -> derivable Σ (j_tm Γ m (mapT E U)) ->
  derivable Σ (j_tm Γ f (mapT U X)) -> derivable Σ (j_tm Γ g (mapT U X)) ->
  derivable Σ (j_tm Γ i (eqm U X f g)) ->
  let k := thenm W E U u m in let kf := thenm W U X k f in let kg := thenm W U X k g in
  derivable Σ (j_tm Γ (whisk2 W E U X u m f g i)
    (eqq W X kf kg (Fw W E X u (thenm E U X m f) (thenm E U X m g)
      (wh E U X m f g i) kf (assoc3 W E U X u m f) kg (assoc3 W E U X u m g))
      (wh W U X k f g i))).
Proof.
  intros registry W_typed E_typed U_typed X_typed u_typed m_typed f_typed g_typed i_typed k kf kg.
  pose proof (whisk_two_template Σ) as template.
  assert (args : derivable Σ (j_sub Γ [i; g; f; m; u; X; U; E; W] whisk_two_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - do 4 (apply arguments_ext_iff; split; [|assumption]).
      do 5 (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  cbv zeta in instance. rewrite subst_whisk2, subst_eqq, subst_Fw in instance.
  repeat rewrite subst_wh in instance. repeat rewrite subst_assoc3 in instance.
  repeat rewrite subst_thenm in instance. exact instance.
Qed.
