(* Typing the pasted map comparison of an identity pullback cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeProjectionFormation ConeSubstitution
  ContractionReflexivityTyping PasteSubstitution Presupposition ProductProjectionTyping RunSound
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition left_comparison_template := Lc (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition left_comparison_domain := match left_comparison_template with coh D _ _ => D | _ => [] end.
Local Definition left_comparison_codomain := match left_comparison_template with coh _ A _ => A | _ => star end.

Local Lemma left_comparison_codomain_formed Σ : derivable Σ (j_ty left_comparison_domain left_comparison_codomain).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 25 [] _ empty_context). vm_compute. reflexivity.
Qed.

Lemma Lc_typed Σ Γ W U Y Z k t o c a h d :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ Y star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ k (mapT W U)) -> derivable Σ (j_tm Γ t (mapT U Y)) ->
  derivable Σ (j_tm Γ o (mapT Y Z)) -> derivable Σ (j_tm Γ c (mapT W Y)) ->
  derivable Σ (j_tm Γ a (mapT W Y)) ->
  derivable Σ (j_tm Γ h (eqm W Y c (thenm W U Y k t))) ->
  derivable Σ (j_tm Γ d (eqm W Y c a)) ->
  derivable Σ (j_tm Γ (Lc W U Y Z k t o c a h d)
    (eqm W Z (thenm W U Z k (thenm U Y Z t o)) (thenm W Y Z a o))).
Proof.
  intros W_typed U_typed Y_typed Z_typed k_typed t_typed o_typed c_typed a_typed h_typed d_typed.
  set (args := [d; h; a; c; o; t; k; Z; Y; U; W]).
  change (Lc W U Y Z k t o c a h d) with (coh left_comparison_domain left_comparison_codomain args).
  replace (eqm W Z (thenm W U Z k (thenm U Y Z t o)) (thenm W Y Z a o)) with (left_comparison_codomain[^ args]).
  2: { change ((eqm (v 10) (v 7) (thenm (v 10) (v 9) (v 7) (v 6)
         (thenm (v 9) (v 8) (v 7) (v 5) (v 4))) (thenm (v 10) (v 8) (v 7) (v 2) (v 4)))[^ args] =
         eqm W Z (thenm W U Z k (thenm U Y Z t o)) (thenm W Y Z a o)).
       unfold eqm. rewrite subst_eqT. repeat rewrite subst_thenm. reflexivity. }
  apply reflexivity_apply_coherence.
  - apply left_comparison_codomain_formed.
  - apply (coherent_b_sound 14). vm_compute. reflexivity.
  - apply (Logic.proj2 (substitution_iff Σ Γ args left_comparison_domain)).
    refine (conj (type_context Σ _ _ (left_comparison_codomain_formed Σ)) _).
    do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 3 (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Local Definition three_template := three (mH (v 8) (v 7)) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition three_domain := match three_template with coh D _ _ => D | _ => [] end.
Local Definition three_codomain := match three_template with coh _ A _ => A | _ => star end.

Local Lemma three_codomain_formed Σ : derivable Σ (j_ty three_domain three_codomain).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 20 [] _ empty_context). vm_compute. reflexivity.
Qed.

Lemma three_typed Σ Γ W X x0 x1 x2 x3 a b c :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ x0 (mapT W X)) -> derivable Σ (j_tm Γ x1 (mapT W X)) ->
  derivable Σ (j_tm Γ x2 (mapT W X)) -> derivable Σ (j_tm Γ x3 (mapT W X)) ->
  derivable Σ (j_tm Γ a (eqm W X x0 x1)) -> derivable Σ (j_tm Γ b (eqm W X x1 x2)) ->
  derivable Σ (j_tm Γ c (eqm W X x3 x2)) ->
  derivable Σ (j_tm Γ (three (mH W X) x0 x1 x2 x3 a b c) (eqm W X x0 x3)).
Proof.
  intros W_typed X_typed x0_typed x1_typed x2_typed x3_typed a_typed b_typed c_typed.
  set (args := [c; b; a; x3; x2; x1; x0; X; W]).
  change (derivable Σ (j_tm Γ (coh three_domain three_codomain args) (three_codomain[^ args]))).
  apply reflexivity_apply_coherence.
  - apply three_codomain_formed.
  - apply (coherent_b_sound 12). vm_compute. reflexivity.
  - apply (Logic.proj2 (substitution_iff Σ Γ args three_domain)).
    refine (conj (type_context Σ _ _ (three_codomain_formed Σ)) _).
    do 4 (apply arguments_ext_iff; split; [|assumption]).
    do 5 (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context Σ Γ W star W_typed).
Qed.

Theorem paste_typed Σ Γ E X p W a b i U t s k h1 h2 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W E)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ i (eqm W X (thenm W E X a p) (thenm W X X b (id_ob X)))) ->
  derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ t (mapT U E)) ->
  derivable Σ (j_tm Γ s (mapT U X)) -> derivable Σ (j_tm Γ k (mapT W U)) ->
  let P := pull_sg E X X p (id_ob X) in let σ := [i; b; a; W] in
  derivable Σ (j_tm Γ h1 (eqm W E (carried_ (part_at P σ 1) [k; U]) (thenm W U E k t))) ->
  derivable Σ (j_tm Γ h2 (eqm W X (carried_ (part_at P σ 2) [h1; k; t; U]) (thenm W U X k s))) ->
  derivable Σ (j_tm Γ (paste E X p σ [h2; h1; k; s; t; U])
    (eqm W X (thenm W U X k (thenm U E X t p)) (thenm W U X k (thenm U X X s (id_ob X))))).
Proof.
  intros registry E_typed X_typed p_typed W_typed a_typed b_typed i_typed U_typed
    t_typed s_typed k_typed P σ h1_typed h2_typed.
  pose proof (object_identity_typed _ _ _ X_typed) as one.
  destruct (pull_first_part_drop_typed Σ Γ E X p W a b i U k registry E_typed W_typed a_typed U_typed k_typed)
    as [first_carried first_drop].
  destruct (pull_second_part_drop_typed Σ Γ E X p W a b i U t k h1
    registry E_typed X_typed W_typed a_typed b_typed U_typed t_typed k_typed h1_typed)
    as [second_carried second_drop].
  unfold paste. cbv beta iota zeta. cbn [nth].
  apply three_typed; try assumption.
  - apply thenm_typed; try assumption. now apply thenm_typed.
  - now apply thenm_typed.
  - now apply thenm_typed.
  - apply thenm_typed; try assumption. now apply thenm_typed.
  - now apply Lc_typed.
  - now apply Lc_typed.
Qed.
