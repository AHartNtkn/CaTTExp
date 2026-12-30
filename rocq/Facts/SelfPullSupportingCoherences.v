(* Unary coherence terms used in the two projection paths and their comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping PasteSubstitution
  Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma checked_coherence_with_arguments Σ Γ D A s :
  Check.run [] 30 [] (j_ty D A) = Check.fine ->
  Decide.coherent_b 16 D A = true -> derivable Σ (j_args Γ s D) ->
  derivable Σ (j_tm Γ (coh D A s) (A[^ s])).
Proof.
  intros formed coherent args.
  assert (domain_typed : derivable Σ (j_ty D A)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    exact (run_sound [] 30 [] _ empty_context formed). }
  apply reflexivity_apply_coherence; [exact domain_typed|now apply (coherent_b_sound 16)|].
  apply substitution_iff. split; [exact (type_context _ _ _ domain_typed)|exact args].
Qed.

Local Definition assoc_template := assoc3 (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition assoc_domain := match assoc_template with coh D _ _ => D | _ => [] end.
Local Definition assoc_codomain := match assoc_template with coh _ A _ => A | _ => star end.

Lemma assoc3_typed Σ Γ W E U X u m f :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ u (mapT W E)) ->
  derivable Σ (j_tm Γ m (mapT E U)) -> derivable Σ (j_tm Γ f (mapT U X)) ->
  derivable Σ (j_tm Γ (assoc3 W E U X u m f)
    (eqm W X (thenm W U X (thenm W E U u m) f) (thenm W E X u (thenm E U X m f)))).
Proof.
  intros W_typed E_typed U_typed X_typed u_typed m_typed f_typed.
  set (s := [f; m; u; X; U; E; W]).
  change (assoc3 W E U X u m f) with (coh assoc_domain assoc_codomain s).
  replace (eqm W X (thenm W U X (thenm W E U u m) f) (thenm W E X u (thenm E U X m f))) with
    (assoc_codomain[^ s]).
  2: { change ((eqm (v 6) (v 3) (thenm (v 6) (v 4) (v 3) (thenm (v 6) (v 5) (v 4) (v 2) (v 1)) (v 0))
         (thenm (v 6) (v 5) (v 3) (v 2) (thenm (v 5) (v 4) (v 3) (v 1) (v 0))))[^ s] =
         eqm W X (thenm W U X (thenm W E U u m) f) (thenm W E X u (thenm E U X m f))).
       rewrite subst_eqm. repeat rewrite subst_thenm. reflexivity. }
  apply checked_coherence_with_arguments.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Local Definition wc_template := Wc (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition wc_domain := match wc_template with coh D _ _ => D | _ => [] end.
Local Definition wc_codomain := match wc_template with coh _ A _ => A | _ => star end.

Lemma Wc_typed Σ Γ W E Y Z u g o a y :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ Z star) -> derivable Σ (j_tm Γ u (mapT W E)) -> derivable Σ (j_tm Γ g (mapT E Y)) ->
  derivable Σ (j_tm Γ o (mapT Y Z)) -> derivable Σ (j_tm Γ a (mapT W Y)) ->
  derivable Σ (j_tm Γ y (eqm W Y (thenm W E Y u g) a)) ->
  derivable Σ (j_tm Γ (Wc W E Y Z u g o a y)
    (eqm W Z (thenm W E Z u (thenm E Y Z g o)) (thenm W Y Z a o))).
Proof.
  intros W_typed E_typed Y_typed Z_typed u_typed g_typed o_typed a_typed y_typed.
  set (s := [y; a; o; g; u; Z; Y; E; W]).
  change (Wc W E Y Z u g o a y) with (coh wc_domain wc_codomain s).
  replace (eqm W Z (thenm W E Z u (thenm E Y Z g o)) (thenm W Y Z a o)) with (wc_codomain[^ s]).
  2: { change ((eqm (v 8) (v 5) (thenm (v 8) (v 7) (v 5) (v 4) (thenm (v 7) (v 6) (v 5) (v 3) (v 2)))
         (thenm (v 8) (v 6) (v 5) (v 1) (v 2)))[^ s] =
         eqm W Z (thenm W E Z u (thenm E Y Z g o)) (thenm W Y Z a o)).
       rewrite subst_eqm. repeat rewrite subst_thenm. reflexivity. }
  apply checked_coherence_with_arguments.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 5 (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Local Definition fw_template := Fw (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition fw_domain := match fw_template with coh D _ _ => D | _ => [] end.
Local Definition fw_codomain := match fw_template with coh _ A _ => A | _ => star end.

Lemma Fw_typed Σ Γ W E Z u x x' l z s z' s' :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ u (mapT W E)) -> derivable Σ (j_tm Γ x (mapT E Z)) -> derivable Σ (j_tm Γ x' (mapT E Z)) ->
  derivable Σ (j_tm Γ l (eqm E Z x x')) -> derivable Σ (j_tm Γ z (mapT W Z)) ->
  derivable Σ (j_tm Γ s (eqm W Z z (thenm W E Z u x))) -> derivable Σ (j_tm Γ z' (mapT W Z)) ->
  derivable Σ (j_tm Γ s' (eqm W Z z' (thenm W E Z u x'))) ->
  derivable Σ (j_tm Γ (Fw W E Z u x x' l z s z' s') (eqm W Z z z')).
Proof.
  intros W_typed E_typed Z_typed u_typed x_typed x'_typed l_typed z_typed s_typed z'_typed s'_typed.
  set (args := [s'; z'; s; z; l; x'; x; u; Z; E; W]).
  change (derivable Σ (j_tm Γ (coh fw_domain fw_codomain args) (fw_codomain[^ args]))).
  apply checked_coherence_with_arguments.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 3 (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.
