(* Compare the two groupings of an arrow comparison after rebasing its source. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality
  LaxCommaProjectionTransport Presupposition RunSound SubstitutionJudgment TermFormation.
Import ListNotations.

Section Rebase.
Context (v : sign) (s : side) (W X a b x0 x1 x2 x3 x4 change first middle last : tm).
Local Definition arrow := arrv v s W X a b.
Local Definition chain := directed_arrow_equality_chain v s W X a b.
Local Definition back := directed_arrow_equality_reverse v s W X a b x0 x1 change.
Local Definition original := chain x0 x3 x4 (chain x0 x2 x3 first middle) last.
Local Definition rebased (span : bool) :=
  if span then LaxCommaProjectionTransport.chain v s W X a b x0 x1 x4 change original
  else chain x1 x0 x4 back original.
Local Definition grouped := chain x1 x3 x4 (chain x1 x2 x3 (chain x1 x0 x2 back first) middle) last.
Definition directed_arrow_rebase_pasting_type span :=
  eqT (eqT arrow x1 x4) (rebased span) grouped.
End Rebase.

Local Definition parameters v s :=
  let D := arrv v s (var 0) (var 1) (var 2) (var 3) in
  [star; star; mapT (var 0) (var 1); mapT (var 0) (var 1);
   D; D; D; D; D; eqT D (var 4) (var 5); eqT D (var 4) (var 6);
   eqT D (var 6) (var 7); eqT D (var 7) (var 8)].
Local Definition template v s span :=
  directed_arrow_rebase_pasting_type v s (var 12) (var 11) (var 10) (var 9)
    (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) span.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma model_typed v s span : derivable [] (j_ty (tel_ctx (parameters v s)) (template v s span)).
Proof. apply (run_sound [] 75 [] _ empty_context). destruct v, s, span; vm_compute; reflexivity. Qed.

Definition directed_arrow_rebase_pasting v s W X a b x0 x1 x2 x3 x4 change first middle last span :=
  coh (tel_ctx (parameters v s)) (template v s span) [last;middle;first;change;x4;x3;x2;x1;x0;b;a;X;W].

Theorem directed_arrow_rebase_pasting_typed Σ Γ v s W X a b x0 x1 x2 x3 x4 change first middle last span :
  let D := arrv v s W X a b in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x0 D) -> derivable Σ (j_tm Γ x1 D) -> derivable Σ (j_tm Γ x2 D) ->
  derivable Σ (j_tm Γ x3 D) -> derivable Σ (j_tm Γ x4 D) ->
  derivable Σ (j_tm Γ change (eqT D x0 x1)) -> derivable Σ (j_tm Γ first (eqT D x0 x2)) ->
  derivable Σ (j_tm Γ middle (eqT D x2 x3)) -> derivable Σ (j_tm Γ last (eqT D x3 x4)) ->
  derivable Σ (j_tm Γ (directed_arrow_rebase_pasting v s W X a b x0 x1 x2 x3 x4 change first middle last span)
    (directed_arrow_rebase_pasting_type v s W X a b x0 x1 x2 x3 x4 change first middle last span)).
Proof.
  intros D Wt Xt atype bt x0t x1t x2t x3t x4t change_t first_t middle_t last_t.
  set (Θ := tel_ctx (parameters v s)).
  set (T := template v s span).
  set (args := [last;middle;first;change;x4;x3;x2;x1;x0;b;a;X;W]).
  assert (formed : derivable Σ (j_ty Θ T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_arrow_rebase_pasting_type v s W X a b x0 x1 x2 x3 x4 change first middle last span)
    with (T[^ args]).
  2: { destruct v, s, span; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_arrow_rebase_pasting.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 75). destruct v, s, span; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.

Local Definition return_parameters v s :=
  let D := arrv v s (var 0) (var 1) (var 2) (var 3) in
  [star; star; mapT (var 0) (var 1); mapT (var 0) (var 1); D; D; eqT D (var 4) (var 5)].
Definition directed_arrow_double_reverse_type v s W X a b x y h :=
  eqT (eqT (arrv v s W X a b) x y)
    (directed_arrow_equality_reverse v s W X a b y x (directed_arrow_equality_reverse v s W X a b x y h)) h.
Local Definition return_template v s :=
  directed_arrow_double_reverse_type v s (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).
Definition directed_arrow_double_reverse v s W X a b x y h :=
  coh (tel_ctx (return_parameters v s)) (return_template v s) [h;y;x;b;a;X;W].

Theorem directed_arrow_double_reverse_typed Σ Γ v s W X a b x y h :
  let D := arrv v s W X a b in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ x D) -> derivable Σ (j_tm Γ y D) ->
  derivable Σ (j_tm Γ h (eqT D x y)) ->
  derivable Σ (j_tm Γ (directed_arrow_double_reverse v s W X a b x y h) (directed_arrow_double_reverse_type v s W X a b x y h)).
Proof.
  intros D Wt Xt atype bt xt yt ht.
  set (Θ := tel_ctx (return_parameters v s)).
  set (T := return_template v s).
  set (args := [h;y;x;b;a;X;W]).
  assert (formed : derivable Σ (j_ty Θ T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 [] _ empty_context). destruct v, s; vm_compute; reflexivity. }
  replace (directed_arrow_double_reverse_type v s W X a b x y h) with (T[^ args]) by (now destruct v, s).
  unfold directed_arrow_double_reverse.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 55). destruct v, s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.

Theorem directed_arrow_reverse_typed Σ Γ v s W X a b x y h :
  definitions_ok Σ -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ h (eqT (arrv v s W X a b) x y)) ->
  derivable Σ (j_tm Γ (directed_arrow_equality_reverse v s W X a b x y h)
    (eqT (arrv v s W X a b) y x)).
Proof.
  intros registry Wt Xt atype bt ht.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X a b x y h registry ht) as [xt yt].
  pose proof (directed_arrow_refl_typed Σ Γ v s W X a b x registry xt) as id.
  exact (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X a b x y x h _ Wt Xt atype bt xt yt xt ht id).
Qed.
