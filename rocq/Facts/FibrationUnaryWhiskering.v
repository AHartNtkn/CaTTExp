(* Whiskering a unary lift cell in either variance and at either side. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationSubstitution PasteSubstitution
  Presupposition RunSound SubstitutionJudgment TermFormation UnaryCellCompositionTyping.
Import ListNotations.
Local Abbreviation v := var.

Local Definition whisker_type_substitution f variance side W E a b :
  sub_ty f (arrv variance side W E a b) =
  arrv variance side (sub f W) (sub f E) (sub f a) (sub f b).
Proof. now destruct variance. Qed.

Local Definition pre_parameters variance side :=
  [arrv variance side (v 4) (v 3) (v 1) (v 0); mapT (v 3) (v 2); mapT (v 2) (v 1);
   mapT (v 2) (v 1); star; star; star].

Local Definition post_parameters variance side :=
  [arrv variance side (v 5) (v 4) (v 1) (v 0); mapT (v 4) (v 3); mapT (v 3) (v 2);
   mapT (v 1) (v 0); star; star; star].

Definition pre_lift_cell variance side W T E h a b ell :=
  term (pre W h (celv variance side T E a b ell)).

Definition post_lift_cell variance side W E S a b ell p :=
  term (postc (celv variance side W E a b ell) S p).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma pre_template variance :
  derivable [] (j_tm (pre_parameters variance Before)
    (pre_lift_cell variance Before (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (arrv variance Before (v 6) (v 4)
      (thenm (v 6) (v 5) (v 4) (v 3) (v 2)) (thenm (v 6) (v 5) (v 4) (v 3) (v 1)))).
Proof.
  apply (run_sound [] 30 [] _ empty_context). destruct variance; vm_compute; reflexivity.
Qed.

Local Lemma post_template variance :
  derivable [] (j_tm (post_parameters variance Before)
    (post_lift_cell variance Before (v 6) (v 5) (v 4) (v 2) (v 1) (v 0) (v 3))
    (arrv variance Before (v 6) (v 4)
      (thenm (v 6) (v 5) (v 4) (v 2) (v 3)) (thenm (v 6) (v 5) (v 4) (v 1) (v 3)))).
Proof.
  apply (run_sound [] 30 [] _ empty_context). destruct variance; vm_compute; reflexivity.
Qed.

Theorem pre_lift_cell_typed Σ Γ variance side W T E h a b ell :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ h (mapT W T)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ b (mapT T E)) ->
  derivable Σ (j_tm Γ ell (arrv variance side T E a b)) ->
  derivable Σ (j_tm Γ (pre_lift_cell variance side W T E h a b ell)
    (arrv variance side W E (thenm W T E h a) (thenm W T E h b))).
Proof.
  intros registry W_type T_type E_type h_type a_type b_type ell_type.
  destruct side.
  { destruct variance.
    - exact (pre_unary_arrow_typed Σ Γ W T E h a b ell registry W_type T_type E_type h_type a_type b_type ell_type).
    - exact (pre_unary_arrow_typed Σ Γ W T E h b a ell registry W_type T_type E_type h_type b_type a_type ell_type). }
  pose proof (derivable_registry_extension [] Σ _ (pre_template variance)) as template.
  assert (args : derivable Σ (j_sub Γ [ell; b; a; h; E; T; W] (pre_parameters variance Before))).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - destruct variance; repeat (apply arguments_ext_iff; split; [|assumption]);
        apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  set (f := at_ [ell; b; a; h; E; T; W]) in *.
  unfold pre_lift_cell in instance.
  change (sub f (term (pre (v 6) (v 3) (celv variance Before (v 5) (v 4) (v 2) (v 1) (v 0)))))
    with (term (sub_cel f (pre (v 6) (v 3) (celv variance Before (v 5) (v 4) (v 2) (v 1) (v 0))))) in instance.
  rewrite pre_celv_substitution, whisker_type_substitution, !subst_thenm in instance.
  exact instance.
Qed.

Theorem post_lift_cell_typed Σ Γ variance side W E S a b ell p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ a (mapT W E)) ->
  derivable Σ (j_tm Γ b (mapT W E)) ->
  derivable Σ (j_tm Γ ell (arrv variance side W E a b)) ->
  derivable Σ (j_tm Γ p (mapT E S)) ->
  derivable Σ (j_tm Γ (post_lift_cell variance side W E S a b ell p)
    (arrv variance side W S (thenm W E S a p) (thenm W E S b p))).
Proof.
  intros registry W_type E_type S_type a_type b_type ell_type p_type.
  destruct side.
  { destruct variance.
    - exact (post_unary_arrow_typed Σ Γ W E S a b ell p registry W_type E_type S_type a_type b_type ell_type p_type).
    - exact (post_unary_arrow_typed Σ Γ W E S b a ell p registry W_type E_type S_type b_type a_type ell_type p_type). }
  pose proof (derivable_registry_extension [] Σ _ (post_template variance)) as template.
  assert (args : derivable Σ (j_sub Γ [ell; b; a; p; S; E; W] (post_parameters variance Before))).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - destruct variance; repeat (apply arguments_ext_iff; split; [|assumption]);
        apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args template) as instance.
  set (f := at_ [ell; b; a; p; S; E; W]) in *.
  unfold post_lift_cell in instance.
  change (sub f (term (postc (celv variance Before (v 6) (v 5) (v 2) (v 1) (v 0)) (v 4) (v 3))))
    with (term (sub_cel f (postc (celv variance Before (v 6) (v 5) (v 2) (v 1) (v 0)) (v 4) (v 3)))) in instance.
  rewrite postc_celv_substitution, whisker_type_substitution, !subst_thenm in instance.
  exact instance.
Qed.
