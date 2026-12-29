(* Comparisons for composing the two maps of a cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution PasteSubstitution Presupposition RunSound
  SelfPullDataSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition composition_result W E U Y Z u m t o g c' h' d' a y c d :=
  let k := thenm W E U u m in let f := thenm U Y Z t o in
  let z := thenm W U Z k f in let e := thenm W Y Z a o in let mt := thenm E U Y m t in
  eqq W Z z e
    (Lc W U Y Z k t o c a (SelfPull.Hc W E U Y u m t g (span (mH E Y) c' mt g h' d') a y c d) d)
    (Psi W E Z u (thenm E U Z m f) (thenm E Y Z g o) (Lc E U Y Z m t o c' g h' d')
      z (assoc3 W E U Z u m f) e (Wc W E Y Z u g o a y)).

Local Definition composition_template_subject := L_comp
  (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
  (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition composition_parameters := match composition_template_subject with coh D _ _ => D | _ => [] end.

Local Lemma composition_template Σ :
  derivable Σ (j_tm composition_parameters composition_template_subject
    (composition_result (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
      (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 50 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem L_comp_typed Σ Γ W E U Y Z u m t o g c' h' d' a y c d :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ u (mapT W E)) -> derivable Σ (j_tm Γ m (mapT E U)) -> derivable Σ (j_tm Γ t (mapT U Y)) ->
  derivable Σ (j_tm Γ o (mapT Y Z)) -> derivable Σ (j_tm Γ g (mapT E Y)) -> derivable Σ (j_tm Γ c' (mapT E Y)) ->
  derivable Σ (j_tm Γ h' (eqm E Y c' (thenm E U Y m t))) -> derivable Σ (j_tm Γ d' (eqm E Y c' g)) ->
  derivable Σ (j_tm Γ a (mapT W Y)) -> derivable Σ (j_tm Γ y (eqm W Y (thenm W E Y u g) a)) ->
  derivable Σ (j_tm Γ c (mapT W Y)) -> derivable Σ (j_tm Γ d (eqm W Y c a)) ->
  derivable Σ (j_tm Γ (L_comp W E U Y Z u m t o g c' h' d' a y c d)
    (composition_result W E U Y Z u m t o g c' h' d' a y c d)).
Proof.
  intros registry W_typed E_typed U_typed Y_typed Z_typed u_typed m_typed t_typed o_typed
    g_typed c'_typed h'_typed d'_typed a_typed y_typed c_typed d_typed.
  pose proof (composition_template Σ) as template.
  set (args := [d; c; y; a; d'; h'; c'; g; o; t; m; u; Z; Y; U; E; W]).
  assert (actual : derivable Σ (j_sub Γ args composition_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - do 4 (apply arguments_ext_iff; split; [|assumption]).
      do 4 (apply arguments_ext_iff; split; [|assumption]).
      do 4 (apply arguments_ext_iff; split; [|assumption]).
      do 5 (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ actual template) as instance.
  unfold composition_template_subject, composition_result in instance. cbn zeta in instance.
  rewrite subst_L_comp, subst_eqq in instance.
  repeat rewrite subst_Lc in instance. rewrite subst_Psi, subst_assoc3 in instance.
  rewrite SelfPullDataSubstitution.subst_Hc, SelfPullDataSubstitution.subst_span, subst_mH in instance.
  assert (wc : forall F W E Y Z u g o a y, sub F (Wc W E Y Z u g o a y) =
    Wc (sub F W) (sub F E) (sub F Y) (sub F Z) (sub F u) (sub F g) (sub F o) (sub F a) (sub F y)) by reflexivity.
  rewrite wc in instance.
  repeat rewrite subst_thenm in instance.
  exact instance.
Qed.

Definition push_result W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2 :=
  let on f := thenm W E Z u f in let H := mH W Z in
  eqq W Z z0 z3
    (three H z0 a1 a2 z3 (Psi W E Z u x0 g1 l1 z0 s0 a1 w1)
      (glue H [a1; on g1; on g2; a2] [(1, 0, w1); (1, 2, wh W E Z u g1 g2 i0); (2, 3, w2)] 0 3)
      (Psi W E Z u x3 g2 l2 z3 s3 a2 w2))
    (Fw W E Z u x0 x3 (three (mH E Z) x0 g1 g2 x3 l1 i0 l2) z0 s0 z3 s3).

Local Definition push_subject := push (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
  (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition push_parameters := match push_subject with coh D _ _ => D | _ => [] end.

Local Lemma push_template Σ :
  derivable Σ (j_tm push_parameters push_subject
    (push_result (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10)
      (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 60 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem push_typed Σ Γ W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ u (mapT W E)) ->
  derivable Σ (j_tm Γ x0 (mapT E Z)) -> derivable Σ (j_tm Γ g1 (mapT E Z)) -> derivable Σ (j_tm Γ l1 (eqm E Z x0 g1)) ->
  derivable Σ (j_tm Γ g2 (mapT E Z)) -> derivable Σ (j_tm Γ i0 (eqm E Z g1 g2)) ->
  derivable Σ (j_tm Γ x3 (mapT E Z)) -> derivable Σ (j_tm Γ l2 (eqm E Z x3 g2)) ->
  derivable Σ (j_tm Γ z0 (mapT W Z)) -> derivable Σ (j_tm Γ s0 (eqm W Z z0 (thenm W E Z u x0))) ->
  derivable Σ (j_tm Γ z3 (mapT W Z)) -> derivable Σ (j_tm Γ s3 (eqm W Z z3 (thenm W E Z u x3))) ->
  derivable Σ (j_tm Γ a1 (mapT W Z)) -> derivable Σ (j_tm Γ w1 (eqm W Z (thenm W E Z u g1) a1)) ->
  derivable Σ (j_tm Γ a2 (mapT W Z)) -> derivable Σ (j_tm Γ w2 (eqm W Z (thenm W E Z u g2) a2)) ->
  derivable Σ (j_tm Γ (push W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2)
    (push_result W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2)).
Proof.
  intros registry W_typed E_typed Z_typed u_typed x0_typed g1_typed l1_typed g2_typed i0_typed x3_typed
    l2_typed z0_typed s0_typed z3_typed s3_typed a1_typed w1_typed a2_typed w2_typed.
  pose proof (push_template Σ) as template.
  set (args := [w2; a2; w1; a1; s3; z3; s0; z0; l2; x3; i0; g2; l1; g1; x0; u; Z; E; W]).
  assert (actual : derivable Σ (j_sub Γ args push_parameters)).
  { apply substitution_iff. split.
    - eapply term_context. exact template.
    - do 4 (apply arguments_ext_iff; split; [|assumption]).
      do 4 (apply arguments_ext_iff; split; [|assumption]).
      do 4 (apply arguments_ext_iff; split; [|assumption]).
      do 4 (apply arguments_ext_iff; split; [|assumption]).
      do 3 (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ actual template) as instance.
  unfold push_subject, push_result in instance. cbn zeta in instance.
  rewrite subst_push, subst_eqq, subst_Fw in instance. repeat rewrite subst_three in instance.
  rewrite subst_glue, !subst_Psi in instance. repeat rewrite subst_mH in instance.
  cbn [sub_args map snd] in instance. rewrite subst_wh in instance. repeat rewrite subst_thenm in instance.
  exact instance.
Qed.
