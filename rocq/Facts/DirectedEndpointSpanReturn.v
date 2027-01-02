(* Cancelling the first edge of a directed transport through a span. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.

Definition directed_endpoint_span_return_type variance s W X A a B b C c l m n p z :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance s W X in
  let changed := cylinder_endpoint_chain W X a B b (unary_map_span W X A a B l m) n in
  let direct := cylinder_endpoint_chain W X A B b m n in
  let loop := reflT (mapT W X) C in
  eqT (arrv variance s W X A C)
    (move b c A C direct p z) (move a C A C l loop (move b c a C changed p z)).

Local Definition parameters variance s :=
  [star; star;
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 6) (v 7);
   arrv variance s (v 0) (v 1) (v 5) (v 7)].

Local Definition template variance s :=
  directed_endpoint_span_return_type variance s (v 12) (v 11)
    (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Definition directed_endpoint_span_return variance s W X A a B b C c l m n p z :=
  coh (tel_ctx (parameters variance s)) (template variance s) [z;p;n;m;l;c;C;b;B;a;A;X;W].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem directed_endpoint_span_return_typed Σ Γ variance s W X A a B b C c l m n p z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ B (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) -> derivable Σ (j_tm Γ c (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X A a)) -> derivable Σ (j_tm Γ m (eqm W X A B)) ->
  derivable Σ (j_tm Γ n (eqm W X B b)) -> derivable Σ (j_tm Γ p (eqm W X C c)) ->
  derivable Σ (j_tm Γ z (arrv variance s W X b c)) ->
  derivable Σ (j_tm Γ (directed_endpoint_span_return variance s W X A a B b C c l m n p z)
    (directed_endpoint_span_return_type variance s W X A a B b C c l m n p z)).
Proof.
  intros Wt Xt At atype Bt bt Ct ct lt mt nt pt zt.
  set (D := tel_ctx (parameters variance s)).
  set (T := template variance s).
  set (args := [z;p;n;m;l;c;C;b;B;a;A;X;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 55 [] _ empty_context). destruct variance, s; vm_compute; reflexivity. }
  replace (directed_endpoint_span_return_type variance s W X A a B b C c l m n p z)
    with (T[^ args]) by (now destruct variance, s).
  unfold directed_endpoint_span_return.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 35). destruct variance, s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
