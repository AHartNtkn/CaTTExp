(* Composing map equations with a common left-hand end. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivity
  EqualityTelescopeFormation Presupposition ResidualFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition span_context :=
  [eqT (maps [var 5] (var 4)) (var 3) (var 1); eqT (maps [var 4] (var 3)) (var 2) (var 1);
   maps [var 3] (var 2); maps [var 2] (var 1); maps [var 1] (var 0); star; star].

Definition unary_map_span W Z t p q e f :=
  coh span_context (eqT (maps [var 6] (var 5)) (var 3) (var 2)) [f; e; q; p; t; Z; W].

Local Lemma empty_ctx : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma span_template :
  let W := var 6 in let Z := var 5 in let t := var 4 in let p := var 3 in let q := var 2 in
  let e := var 1 in let f := var 0 in
  derivable [] (j_tm span_context (unary_map_span W Z t p q e f) (eqT (maps [W] Z) p q)).
Proof. cbn zeta. apply (run_sound [] 15 [] _ empty_ctx). vm_compute. reflexivity. Qed.

Theorem unary_map_span_typed Σ Γ W Z t p q e f :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ t (maps [W] Z)) -> derivable Σ (j_tm Γ p (maps [W] Z)) ->
  derivable Σ (j_tm Γ q (maps [W] Z)) ->
  derivable Σ (j_tm Γ e (eqT (maps [W] Z) t p)) ->
  derivable Σ (j_tm Γ f (eqT (maps [W] Z) t q)) ->
  derivable Σ (j_tm Γ (unary_map_span W Z t p q e f) (eqT (maps [W] Z) p q)).
Proof.
  intros checked W_typed Z_typed t_typed p_typed q_typed e_typed f_typed.
  pose proof (derivable_registry_extension [] Σ _ span_template) as template.
  assert (args : derivable Σ (j_sub Γ [f; e; q; p; t; Z; W] span_context)).
  { apply substitution_iff. split; [eapply term_context; exact template|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_typed). }
  exact (substitute_complete_term Σ checked _ _ _ _ _ args template).
Qed.

Lemma unary_map_refl_typed Σ Γ W Z f :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ f (maps [W] Z)) ->
  derivable Σ (j_tm Γ (reflT (maps [W] Z) f) (eqT (maps [W] Z) f f)).
Proof.
  intros W_typed Z_typed f_typed.
  apply (refl_at_typed Σ Γ 1 (maps [W] Z) f f).
  apply (equality_type_formation_at_last_gap Σ Γ (maps [W] Z) f f); try assumption.
  apply maps_formation_iff. split; [exact (term_context _ _ _ _ W_typed)|].
  split; [exact Z_typed|now constructor].
Qed.
