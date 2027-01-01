(* Cancelling endpoint transports that pass through a common span. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance s :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 4) (v 6);eqm (v 0) (v 1) (v 5) (v 7);
   arrv variance s (v 0) (v 1) (v 6) (v 7)].

Definition directed_endpoint_span_cancellation_type variance s W X a b c d A B l r m n z :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance s W X in
  let flat := move A B c d m n z in
  let raw := move c d a b l r flat in
  let left := unary_map_span W X c A a m (reverse_map_equality W X a c l) in
  let right := unary_map_span W X d B b n (reverse_map_equality W X b d r) in
  eqT (arrv variance s W X A B) (move a b A B left right raw) z.

Local Definition template variance s :=
  directed_endpoint_span_cancellation_type variance s (v 12) (v 11)
    (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Definition directed_endpoint_span_cancellation variance s W X a b c d A B l r m n z :=
  coh (tel_ctx (parameters variance s)) (template variance s) [z;n;m;r;l;B;A;d;c;b;a;X;W].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem directed_endpoint_span_cancellation_typed Σ Γ variance s W X a b c d A B l r m n z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ c (mapT W X)) -> derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a c)) -> derivable Σ (j_tm Γ r (eqm W X b d)) ->
  derivable Σ (j_tm Γ m (eqm W X c A)) -> derivable Σ (j_tm Γ n (eqm W X d B)) ->
  derivable Σ (j_tm Γ z (arrv variance s W X A B)) ->
  derivable Σ (j_tm Γ (directed_endpoint_span_cancellation variance s W X a b c d A B l r m n z)
    (directed_endpoint_span_cancellation_type variance s W X a b c d A B l r m n z)).
Proof.
  intros Wt Xt atype bt ct dt At Bt lt rt mt nt zt.
  set (D := tel_ctx (parameters variance s)).
  set (T := template variance s).
  set (args := [z;n;m;r;l;B;A;d;c;b;a;X;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 45 [] _ empty_context). destruct variance, s; vm_compute; reflexivity. }
  replace (directed_endpoint_span_cancellation_type variance s W X a b c d A B l r m n z) with (T[^ args])
    by (now destruct variance, s).
  unfold directed_endpoint_span_cancellation.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 27). destruct variance, s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
