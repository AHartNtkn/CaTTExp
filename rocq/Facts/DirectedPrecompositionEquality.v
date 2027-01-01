(* Precomposition respects an equality between the two maps of input objects. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping DiagonalPathSubstitution
  PasteSubstitution UnaryArrowTransport UnaryWhiskeringEquations
  FibrationUnaryWhiskering Presupposition PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters variance s :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 3) (v 4);
   mapT (v 1) (v 2);mapT (v 1) (v 2);arrv variance s (v 1) (v 2) (v 6) (v 7)].

Definition directed_precomposition_equality_type variance s W U X f g path a b z :=
  let fa := thenm W U X f a in let fb := thenm W U X f b in
  let ga := thenm W U X g a in let gb := thenm W U X g b in
  let endpoint p := term (postc (Cel (Hm W U f g) path) X p) in
  eqT (arrv variance s W X fa fb)
    (pre_lift_cell variance s W U X f a b z)
    (PullbackLiftTotalArrow.move_lift_leg variance s W X ga gb fa fb (endpoint a) (endpoint b)
      (pre_lift_cell variance s W U X g a b z)).

Local Definition template variance s :=
  directed_precomposition_equality_type variance s (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Definition directed_precomposition_equality variance s W U X f g path a b z :=
  coh (tel_ctx (parameters variance s)) (template variance s) [z;b;a;path;g;f;X;U;W].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem directed_precomposition_equality_typed Σ Γ variance s W U X f g path a b z :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W U)) -> derivable Σ (j_tm Γ g (mapT W U)) ->
  derivable Σ (j_tm Γ path (eqm W U f g)) ->
  derivable Σ (j_tm Γ a (mapT U X)) -> derivable Σ (j_tm Γ b (mapT U X)) ->
  derivable Σ (j_tm Γ z (arrv variance s U X a b)) ->
  derivable Σ (j_tm Γ (directed_precomposition_equality variance s W U X f g path a b z)
    (directed_precomposition_equality_type variance s W U X f g path a b z)).
Proof.
  intros Wt Ut Xt ft gt path_t atype bt zt.
  set (D := tel_ctx (parameters variance s)).
  set (T := template variance s).
  set (args := [z;b;a;path;g;f;X;U;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct variance, s; vm_compute; reflexivity. }
  replace (directed_precomposition_equality_type variance s W U X f g path a b z)
    with (T[^ args]) by (unfold T, template, directed_precomposition_equality_type;
      rewrite subst_eqT; destruct variance; cbn beta iota zeta;
      unfold PullbackLiftTotalArrow.move_lift_leg;
      rewrite move_unary_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution,
        !DiagonalPathSubstitution.post_equation_substitution;
      cbn [cellT sub_ty tr_ty]; fold sub; now rewrite !subst_thenm).
  unfold directed_precomposition_equality.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). destruct variance, s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
