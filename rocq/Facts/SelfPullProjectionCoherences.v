(* The ordinary coherence steps in the projection comparisons of self_pull. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping PasteSubstitution Presupposition ProductProjectionTyping RunSound
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition hc_template := SelfPull.Hc (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)
  (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition hc_domain := match hc_template with coh D _ _ => D | _ => [] end.
Local Definition hc_codomain := match hc_template with coh _ A _ => A | _ => star end.

Local Lemma hc_codomain_formed Σ : derivable Σ (j_ty hc_domain hc_codomain).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 25 [] _ empty_context). vm_compute. reflexivity.
Qed.

Theorem Hc_typed Σ Γ W E U Y u m t g b a y c d :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ u (maps [W] E)) -> derivable Σ (j_tm Γ m (maps [E] U)) ->
  derivable Σ (j_tm Γ t (maps [U] Y)) -> derivable Σ (j_tm Γ g (maps [E] Y)) ->
  derivable Σ (j_tm Γ b (eqm E Y (thenm E U Y m t) g)) ->
  derivable Σ (j_tm Γ a (maps [W] Y)) ->
  derivable Σ (j_tm Γ y (eqm W Y (thenm W E Y u g) a)) ->
  derivable Σ (j_tm Γ c (maps [W] Y)) -> derivable Σ (j_tm Γ d (eqm W Y c a)) ->
  derivable Σ (j_tm Γ (SelfPull.Hc W E U Y u m t g b a y c d)
    (eqm W Y c (thenm W U Y (thenm W E U u m) t))).
Proof.
  intros W_typed E_typed U_typed Y_typed u_typed m_typed t_typed g_typed b_typed a_typed y_typed c_typed d_typed.
  set (args := [d; c; y; a; b; g; t; m; u; Y; U; E; W]).
  change (SelfPull.Hc W E U Y u m t g b a y c d) with (coh hc_domain hc_codomain args).
  replace (eqm W Y c (thenm W U Y (thenm W E U u m) t)) with (hc_codomain[^ args]).
  2: { change ((eqm (v 12) (v 9) (v 1) (thenm (v 12) (v 10) (v 9)
         (thenm (v 12) (v 11) (v 10) (v 8) (v 7)) (v 6)))[^ args] = eqm W Y c (thenm W U Y (thenm W E U u m) t)).
       unfold eqm. rewrite subst_eqT. repeat rewrite subst_thenm. reflexivity. }
  apply reflexivity_apply_coherence.
  - apply hc_codomain_formed.
  - apply (coherent_b_sound 16). vm_compute. reflexivity.
  - apply (Logic.proj2 (substitution_iff Σ Γ args hc_domain)).
    refine (conj (type_context Σ _ _ (hc_codomain_formed Σ)) _).
    do 2 (apply arguments_ext_iff; split; [|assumption]).
    do 2 (apply arguments_ext_iff; split; [|assumption]).
    do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 5 (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Local Definition strip_template := SelfPull.strip (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition strip_domain := match strip_template with coh D _ _ => D | _ => [] end.
(* The general glue context also has the composite q ; 1 as a point. *)
Local Definition strip_codomain := match strip_template with coh _ A _ => A | _ => star end.

Local Lemma strip_codomain_formed Σ : derivable Σ (j_ty strip_domain strip_codomain).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 20 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Definition unit_r_template := SelfPull.unit_r (v 2) (v 1) (v 0).
Local Definition unit_r_domain := match unit_r_template with coh D _ _ => D | _ => [] end.
Local Definition unit_r_codomain := match unit_r_template with coh _ A _ => A | _ => star end.

Local Lemma unit_r_codomain_formed Σ : derivable Σ (j_ty unit_r_domain unit_r_codomain).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 20 [] _ empty_context). vm_compute. reflexivity.
Qed.

Lemma unit_r_typed Σ Γ W X q :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ q (maps [W] X)) ->
  derivable Σ (j_tm Γ (SelfPull.unit_r W X q) (eqm W X (thenm W X X q (id_ob X)) q)).
Proof.
  intros W_typed X_typed q_typed.
  change (derivable Σ (j_tm Γ (coh unit_r_domain unit_r_codomain [q; X; W]) (unit_r_codomain[^ [q; X; W]]))).
  apply reflexivity_apply_coherence.
  - apply unit_r_codomain_formed.
  - apply (coherent_b_sound 9). vm_compute. reflexivity.
  - apply substitution_iff. split.
    + eapply type_context. exact (unit_r_codomain_formed Σ).
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Theorem strip_typed Σ Γ W X f q i :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (maps [W] X)) -> derivable Σ (j_tm Γ q (maps [W] X)) ->
  derivable Σ (j_tm Γ i (eqm W X f (thenm W X X q (id_ob X)))) ->
  derivable Σ (j_tm Γ (SelfPull.strip W X f q i) (eqm W X f q)).
Proof.
  intros W_typed X_typed f_typed q_typed i_typed.
  pose proof (unit_r_typed Σ Γ W X q W_typed X_typed q_typed) as unit.
  assert (composite : derivable Σ (j_tm Γ (thenm W X X q (id_ob X)) (maps [W] X))).
  { apply thenm_typed; auto using object_identity_typed. }
  change (derivable Σ (j_tm Γ
    (coh strip_domain strip_codomain [unit_r W X q; i; q; thenm W X X q (id_ob X); f; X; W])
    (strip_codomain[^ [unit_r W X q; i; q; thenm W X X q (id_ob X); f; X; W]]))).
  apply reflexivity_apply_coherence.
  - apply strip_codomain_formed.
  - apply (coherent_b_sound 9). vm_compute. reflexivity.
  - apply substitution_iff. split.
    + eapply type_context. exact (strip_codomain_formed Σ).
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.
