(* The native binary path composite has an operation-free representative. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryEqualitySpanNormalization CoherenceSound ContractionReflexivity ContractionReflexivityTyping
  CylinderEndpointBinaryChain EqualityTelescopeFormation Presupposition
  PureCylinderEquationEvaluationChain ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition T := BinaryEqualitySpanNormalization.B.
Local Definition span := pure_binary_span.
Local Definition native := BinaryEqualitySpanNormalization.native.
Local Definition chain := BinaryEqualitySpanNormalization.chain.

Local Definition params s :=
  let B := T s (v 0) (v 1) (v 2) in
  [star;star;star;B;B;B;eqT B (v 3) (v 4);eqT B (v 3) (v 4);eqT B (v 3) (v 5);
    eqT (eqT B (v 3) (v 4)) (v 6) (v 7)].
Local Definition compare_type s W J X a b c p p' q :=
  eqT (eqT (T s W J X) b c) (span s W J X a b c p q) (span s W J X a b c p' q).
Local Definition compare s W J X a b c p p' q h :=
  gencoh (params s) (compare_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;J;X;a;b;c;p;p';q;h].
Local Lemma compare_typed s Σ Γ W J X a b c p p' q h :
  let B := T s W J X in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a B) -> derivable Σ (j_tm Γ b B) -> derivable Σ (j_tm Γ c B) ->
  derivable Σ (j_tm Γ p (eqT B a b)) -> derivable Σ (j_tm Γ p' (eqT B a b)) ->
  derivable Σ (j_tm Γ q (eqT B a c)) ->
  derivable Σ (j_tm Γ h (eqT (eqT B a b) p p')) ->
  derivable Σ (j_tm Γ (compare s W J X a b c p p' q h) (compare_type s W J X a b c p p' q)).
Proof.
  intros B Wt Jt Xt atype bt ct pt p't qt ht.
  set (D := tel_ctx (params s)).
  set (C  := compare_type s (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).
  set (args := [h;q;p';p;c;b;a;X;J;W]).
  assert (frame : derivable [] (j_ctx D)).
  { apply (run_sound [] 24 []); [eapply derive; [apply r_empty|constructor]|].
    destruct s; vm_compute; reflexivity. }
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_at_sound [] 24 24 _ _ frame).
    destruct s.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity. }
  replace (compare_type s W J X a b c p p' q) with (C[^ args]) by (destruct s; vm_compute; reflexivity).
  replace (compare s W J X a b c p p' q h) with (coh D C args) by (destruct s; vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 34). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.

Section Chain.
Context (s : side) (W J X m n k e f : tm).
Local Definition B := T s W J X.
Local Definition refl := reflT B m.
Local Definition nrev := native s W J X m n m e refl.
Local Definition prev := span s W J X m n m e refl.
Local Definition before := native s W J X n m k nrev f.
Local Definition middle := span s W J X n m k nrev f.
Local Definition after := span s W J X n m k prev f.
Local Definition pure := pure_binary_chain s W J X m n k e f.

Local Definition middle_change :=
  compare s W J X n m k nrev prev f (binary_equality_span_normalization s W J X m n m e refl).

Definition binary_equality_chain_normalization_finish :=
  gencoh (PureCylinderEquationEvaluationChain.span_parameters s)
    (eqT (eqT (T s (v 0) (v 1) (v 2)) (v 3) (v 5))
      (span s (v 0) (v 1) (v 2) (v 4) (v 3) (v 5)
        (span s (v 0) (v 1) (v 2) (v 3) (v 4) (v 3) (v 6) (reflT (T s (v 0) (v 1) (v 2)) (v 3))) (v 7))
      (pure_binary_chain s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)))
    [W;J;X;m;n;k;e;f].
Definition binary_equality_chain_normalization :=
  chain s W J X m k before after pure
    (chain s W J X m k before middle after (binary_equality_span_normalization s W J X n m k nrev f) middle_change)
    binary_equality_chain_normalization_finish.
End Chain.

Local Lemma chain_finish_typed Σ Γ s W J X m n k e f :
  let B := T s W J X in
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m B) -> derivable Σ (j_tm Γ n B) -> derivable Σ (j_tm Γ k B) ->
  derivable Σ (j_tm Γ e (eqT B m n)) -> derivable Σ (j_tm Γ f (eqT B n k)) ->
  derivable Σ (j_tm Γ (binary_equality_chain_normalization_finish s W J X m n k e f)
    (eqT (eqT B m k) (after s W J X m n k e f) (pure s W J X m n k e f))).
Proof.
  intros B Wt Jt Xt mt nt kt et ft.
  set (D := tel_ctx (PureCylinderEquationEvaluationChain.span_parameters s)).
  set (C := eqT (eqT (T s (v 7) (v 6) (v 5)) (v 4) (v 2))
    (after s (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (pure s (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
  set (args := [f;e;k;n;m;X;J;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 36 []); [eapply derive; [apply r_empty|constructor]|].
    destruct s.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity. }
  replace (eqT (eqT B m k) (after s W J X m n k e f) (pure s W J X m n k e f)) with (C[^ args])
    by (destruct s; vm_compute; reflexivity).
  replace (binary_equality_chain_normalization_finish s W J X m n k e f)
    with (coh D C args) by (destruct s; vm_compute; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 34). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.

Theorem binary_equality_chain_normalization_typed Σ Γ s W J X m n k e f :
  let B := T s W J X in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m B) -> derivable Σ (j_tm Γ n B) -> derivable Σ (j_tm Γ k B) ->
  derivable Σ (j_tm Γ e (eqT B m n)) -> derivable Σ (j_tm Γ f (eqT B n k)) ->
  derivable Σ (j_tm Γ (binary_equality_chain_normalization s W J X m n k e f)
    (eqT (eqT B m k) (CylinderEndpointBinaryChain.binary_chain s W J X m n k e f)
      (pure_binary_chain s W J X m n k e f))).
Proof.
  intros B registry Wt Jt Xt mt nt kt et ft.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry mt)) as Bt.
  assert (rt : derivable Σ (j_tm Γ (reflT B m) (eqT B m m))).
  { assert (formed : derivable Σ (j_ty Γ (eqT B m m))) by now apply equality_type_formation_at_last_gap.
    unfold B in *. destruct s; exact (refl_at_typed Σ Γ 2 _ m m formed). }
  pose proof (binary_equality_span_normalization_typed Σ Γ s W J X m n m e (reflT B m)
    registry Wt Jt Xt mt nt mt et rt) as nrev_eq.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry nrev_eq)) as nrev_type.
  assert (native_t : derivable Σ (j_tm Γ (nrev s W J X m n e) (eqT B n m))).
  { unfold nrev. unfold binary_equality_span_normalization_type in nrev_type.
    destruct s; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ nrev_type)). }
  assert (pure_rev_t : derivable Σ (j_tm Γ (prev s W J X m n e) (eqT B n m))).
  { unfold prev. unfold binary_equality_span_normalization_type in nrev_type.
    destruct s; exact (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _ nrev_type)). }
  pose proof (binary_equality_span_normalization_typed Σ Γ s W J X n m k (nrev s W J X m n e) f
    registry Wt Jt Xt nt mt kt native_t ft) as first.
  pose proof (compare_typed s Σ Γ W J X n m k (nrev s W J X m n e) (prev s W J X m n e) f _
    Wt Jt Xt nt mt kt native_t pure_rev_t ft nrev_eq) as second.
  pose proof (chain_finish_typed Σ Γ s W J X m n k e f Wt Jt Xt mt nt kt et ft) as last.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last)) as last_type.
  assert (inputs : derivable Σ (j_tm Γ (before s W J X m n k e f) (eqT B m k)) /\
    derivable Σ (j_tm Γ (middle s W J X m n k e f) (eqT B m k)) /\
    derivable Σ (j_tm Γ (after s W J X m n k e f) (eqT B m k)) /\
    derivable Σ (j_tm Γ (pure s W J X m n k e f) (eqT B m k))).
  { unfold binary_equality_span_normalization_type in first_type.
    destruct s.
    all: split; [exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ first_type))|
      split; [exact (Logic.proj2 (typed_cell_endpoints _ _ _ _ _ _ _ first_type))|
        exact (typed_cell_endpoints _ _ _ _ _ _ _ last_type)]]. }
  destruct inputs as (before_t & middle_t & after_t & pure_t).
  pose proof (BinaryEqualitySpanNormalization.chain_typed Σ Γ s W J X m k _ _ _ _ _
    Wt Jt Xt mt kt before_t middle_t after_t first second) as prefix.
  assert (boundary : before s W J X m n k e f = CylinderEndpointBinaryChain.binary_chain s W J X m n k e f)
    by (destruct s; vm_compute; reflexivity).
  rewrite <- boundary.
  exact (BinaryEqualitySpanNormalization.chain_typed Σ Γ s W J X m k _ _ _ _ _
    Wt Jt Xt mt kt before_t after_t pure_t prefix last).
Qed.
