(* Compare the native binary span to an operation-free coherence. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping CoherenceSound CylinderEndpointProjection CompleteSubstitution ConeSubstitution
  InverseResidualSubstitution OrderedTensorDirectBeta Presupposition RunSound SourceSubstitution SelfPullDataSubstitution
  SubstitutionContractions SubstitutionJudgment TermFormation NamedTermSubstitution.
Import ListNotations.
Local Abbreviation v := var.
Local Definition inputs := CylinderEndpointProjection.shape.
Local Definition B s W J X := maps (inputs s W J) X.

Local Definition span_params s :=
  let T := B s (v 0) (v 1) (v 2) in
  [star;star;star;T;T;T;eqT T (v 3) (v 4);eqT T (v 3) (v 5)].
Definition pure_binary_span s W J X a b c p q :=
  gencoh (span_params s) (eqT (B s (v 0) (v 1) (v 2)) (v 4) (v 5)) [W;J;X;a;b;c;p;q].
Local Definition native s W J X a b c p q := equality_span_map (inputs s W J) X a b c p q.
Definition binary_equality_span_normalization_type s W J X a b c p q :=
  eqT (eqT (B s W J X) b c) (native s W J X a b c p q) (pure_binary_span s W J X a b c p q).

Local Definition base_params s :=
  let T := B s (v 0) (v 1) (v 2) in
  [star;star;star;T;T;eqT T (v 3) (v 4)].
Local Definition pure_unit_type s W J X a c q :=
  let T := B s W J X in
  eqT (eqT T a c) q (pure_binary_span s W J X a a c (reflT T a) q).
Local Definition pure_unit s W J X a c q :=
  gencoh (base_params s) (pure_unit_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) [W;J;X;a;c;q].
Local Definition chain_params s :=
  let A := eqT (B s (v 0) (v 1) (v 2)) (v 3) (v 4) in
  [star;star;star;B s (v 0) (v 1) (v 2);B s (v 0) (v 1) (v 2);A;A;A;eqT A (v 5) (v 6);eqT A (v 6) (v 7)].
Local Definition chain s W J X a c x y z p q :=
  gencoh (chain_params s) (eqT (eqT (B s (v 0) (v 1) (v 2)) (v 3) (v 4)) (v 5) (v 7)) [W;J;X;a;c;x;y;z;p;q].
Local Definition at_refl s W J X a c q :=
  let T := B s W J X in
  let loop := reflT T a in
  chain s W J X a c (native s W J X a a c loop q) q (pure_binary_span s W J X a a c loop q)
    (conb (ordinary_motive (path_from T a)) (eqT (wk_ty 2 T) (v 1) (wk 2 c)) q)
    (pure_unit s W J X a c q).
Local Definition motive s W J X a c q :=
  binary_equality_span_normalization_type s (wk 2 W) (wk 2 J) (wk 2 X) (wk 2 a) (v 1) (wk 2 c) (v 0) (wk 2 q).
Local Definition comparison s W J X a b c p q :=
  con (ordinary_motive (path_from (B s W J X) a)) (motive s W J X a c q) (at_refl s W J X a c q) [p;b].
Local Definition frame s :=
  [eqT (wk_ty 1 (B s (v 5) (v 4) (v 3))) (wk 1 (v 2)) (v 0); B s (v 5) (v 4) (v 3)] ++ tel_ctx (base_params s).
Local Definition generic_term s := comparison s (v 7) (v 6) (v 5) (v 4) (v 1) (v 3) (v 0) (v 2).
Local Definition generic_type s :=
  binary_equality_span_normalization_type s (v 7) (v 6) (v 5) (v 4) (v 1) (v 3) (v 0) (v 2).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma generic_typed s : derivable [] (j_tm (frame s) (generic_term s) (generic_type s)).
Proof.
  destruct s.
  - apply (run_sound [] 89 [] _ empty_context). vm_compute. reflexivity.
  - apply (run_sound [] 89 [] _ empty_context). vm_compute. reflexivity.
Qed.

Local Lemma normalization_type_substitution rho s W J X a b c p q :
  sub_ty rho (binary_equality_span_normalization_type s W J X a b c p q) =
  binary_equality_span_normalization_type s (sub rho W) (sub rho J) (sub rho X)
    (sub rho a) (sub rho b) (sub rho c) (sub rho p) (sub rho q).
Proof.
  unfold binary_equality_span_normalization_type, B, native, pure_binary_span, equality_span_map.
  cbv zeta. rewrite !subst_eqT, !InverseResidualSubstitution.subst_maps, subst_gencoh.
  rewrite SubstitutionContractions.substitute_con_syntax, subst_eqT, subst_wk_ty, sub_wk_ambient.
  now destruct s.
Qed.

Definition binary_equality_span_normalization s W J X a b c p q :=
  (generic_term s)[! [p;b;q;c;a;X;J;W]].

Theorem binary_equality_span_normalization_typed Σ Γ s W J X a b c p q :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (B s W J X)) -> derivable Σ (j_tm Γ b (B s W J X)) ->
  derivable Σ (j_tm Γ c (B s W J X)) -> derivable Σ (j_tm Γ p (eqT (B s W J X) a b)) ->
  derivable Σ (j_tm Γ q (eqT (B s W J X) a c)) ->
  derivable Σ (j_tm Γ (binary_equality_span_normalization s W J X a b c p q)
    (binary_equality_span_normalization_type s W J X a b c p q)).
Proof.
  intros registry Wt Jt Xt atype bt ct pt qt.
  pose proof (derivable_registry_extension [] Σ _ (generic_typed s)) as generic.
  assert (actual : derivable Σ (j_sub Γ [p;b;q;c;a;X;J;W] (frame s))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff. all: exact (term_context _ _ _ _ Wt). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ actual generic) as result.
  unfold generic_type in result. rewrite normalization_type_substitution in result.
  exact result.
Qed.

Local Lemma chain_typed Σ Γ s W J X a c x y z p q :
  let T := B s W J X in let A := eqT T a c in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a T) -> derivable Σ (j_tm Γ c T) ->
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) -> derivable Σ (j_tm Γ z A) ->
  derivable Σ (j_tm Γ p (eqT A x y)) -> derivable Σ (j_tm Γ q (eqT A y z)) ->
  derivable Σ (j_tm Γ (chain s W J X a c x y z p q) (eqT A x z)).
Proof.
  intros T A Wt Jt Xt atype ct xt yt zt pt qt.
  set (D := tel_ctx (chain_params s)).
  set (C := eqT (eqT (B s (v 9) (v 8) (v 7)) (v 6) (v 5)) (v 4) (v 2)).
  set (args := [q;p;z;y;x;c;a;X;J;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty_context). destruct s; vm_compute; reflexivity. }
  replace (eqT A x z) with (C[^ args]) by (now destruct s).
  replace (chain s W J X a c x y z p q) with (coh D C args) by (now destruct s).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (CoherenceSound.coherent_b_sound 16). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
