(* A map equation identifies postcomposition of an arrow after moving its endpoints. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationUnaryWhiskering Presupposition
  PullbackLiftTotalArrow RunSound SubstitutionJudgment TermFormation PasteSubstitution ConeSubstitution
  SelfPullDataSubstitution UnaryArrowTransport UnaryWhiskeringEquations.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma move_lift_leg_substitution f variance s W X a b A B l r z :
  sub f (PullbackLiftTotalArrow.move_lift_leg variance s W X a b A B l r z) =
  PullbackLiftTotalArrow.move_lift_leg variance s (sub f W) (sub f X)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z).
Proof. destruct variance; apply move_unary_arrow_substitution. Qed.

Local Definition parameters variance s :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); arrv variance s (v 0) (v 1) (v 3) (v 4);
   mapT (v 1) (v 2); mapT (v 1) (v 2); eqm (v 1) (v 2) (v 6) (v 7)].

Definition directed_postcomposition_equality_type variance s W U X a b r p q path :=
  let pa := thenm W U X a p in let pb := thenm W U X b p in
  let qa := thenm W U X a q in let qb := thenm W U X b q in
  let ap := wh W U X a p q path in let bp := wh W U X b p q path in
  let rp := post_lift_cell variance s W U X a b r p in
  let rq := post_lift_cell variance s W U X a b r q in
  eqT (arrv variance s W X pa pb)
    rp (PullbackLiftTotalArrow.move_lift_leg variance s W X qa qb pa pb ap bp rq).

Definition directed_postcomposition_equality variance s W U X a b r p q path :=
  coh (tel_ctx (parameters variance s))
    (directed_postcomposition_equality_type variance s (v 8) (v 7) (v 6) (v 5) (v 4)
      (v 3) (v 2) (v 1) (v 0))
    [path;q;p;r;b;a;X;U;W].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Theorem directed_postcomposition_equality_typed Σ Γ variance s W U X a b r p q path :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ r (arrv variance s W U a b)) ->
  derivable Σ (j_tm Γ p (mapT U X)) -> derivable Σ (j_tm Γ q (mapT U X)) ->
  derivable Σ (j_tm Γ path (eqm U X p q)) ->
  derivable Σ (j_tm Γ (directed_postcomposition_equality variance s W U X a b r p q path)
    (directed_postcomposition_equality_type variance s W U X a b r p q path)).
Proof.
  intros Wt Ut Xt atype btype rt pt qt path_type.
  set (D := tel_ctx (parameters variance s)).
  set (T := directed_postcomposition_equality_type variance s (v 8) (v 7) (v 6) (v 5) (v 4)
    (v 3) (v 2) (v 1) (v 0)).
  set (args := [path;q;p;r;b;a;X;U;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct variance, s; vm_compute; reflexivity. }
  replace (directed_postcomposition_equality_type variance s W U X a b r p q path) with (T[^ args])
    by (unfold T; unfold directed_postcomposition_equality_type;
      rewrite subst_eqT, move_lift_leg_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution,
        !subst_wh;
      destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub; now rewrite !subst_thenm).
  unfold directed_postcomposition_equality.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). destruct variance, s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.

Local Definition composite_parameters variance s :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
   arrv variance s (v 0) (v 1) (v 4) (v 5); mapT (v 1) (v 2); mapT (v 2) (v 3)].

Definition directed_postcomposition_associativity_type reverse variance s W U E X a b r p q :=
  let ap := thenm W U E a p in let bp := thenm W U E b p in
  let left_a := thenm W E X ap q in let left_b := thenm W E X bp q in
  let pq := thenm U E X p q in
  let right_a := thenm W U X a pq in let right_b := thenm W U X b pq in
  let rp := post_lift_cell variance s W U E a b r p in
  let left := post_lift_cell variance s W E X ap bp rp q in
  let right := post_lift_cell variance s W U X a b r pq in
  if (reverse : bool) then
    eqT (arrv variance s W X right_a right_b) right
      (PullbackLiftTotalArrow.move_lift_leg variance s W X left_a left_b right_a right_b
        (reverse_map_equality W X left_a right_a (assoc3 W U E X a p q))
        (reverse_map_equality W X left_b right_b (assoc3 W U E X b p q)) left)
  else
    eqT (arrv variance s W X left_a left_b) left
      (PullbackLiftTotalArrow.move_lift_leg variance s W X right_a right_b left_a left_b
        (assoc3 W U E X a p q) (assoc3 W U E X b p q) right).


Definition directed_postcomposition_associativity reverse variance s W U E X a b r p q :=
  coh (tel_ctx (composite_parameters variance s))
    (directed_postcomposition_associativity_type reverse variance s (v 8) (v 7) (v 6) (v 5) (v 4)
      (v 3) (v 2) (v 1) (v 0))
    [q;p;r;b;a;X;E;U;W].

Theorem directed_postcomposition_associativity_typed Σ Γ reverse variance s W U E X a b r p q :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) ->
  derivable Σ (j_tm Γ r (arrv variance s W U a b)) ->
  derivable Σ (j_tm Γ p (mapT U E)) -> derivable Σ (j_tm Γ q (mapT E X)) ->
  derivable Σ (j_tm Γ (directed_postcomposition_associativity reverse variance s W U E X a b r p q)
    (directed_postcomposition_associativity_type reverse variance s W U E X a b r p q)).
Proof.
  intros Wt Ut Et Xt atype btype rt pt qt.
  set (D := tel_ctx (composite_parameters variance s)).
  set (T := directed_postcomposition_associativity_type reverse variance s (v 8) (v 7) (v 6) (v 5) (v 4)
    (v 3) (v 2) (v 1) (v 0)).
  set (args := [q;p;r;b;a;X;E;U;W]).
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 [] _ empty_context). destruct reverse, variance, s; vm_compute; reflexivity. }
  replace (directed_postcomposition_associativity_type reverse variance s W U E X a b r p q) with (T[^ args])
    by (destruct reverse; unfold T; unfold directed_postcomposition_associativity_type; cbv iota zeta;
      rewrite subst_eqT, move_lift_leg_substitution, !UnaryWhiskeringEquations.post_lift_cell_substitution,
        ?reverse_map_equality_substitution, !subst_assoc3;
      destruct variance; cbn [arrv cellT sub_ty tr_ty]; fold sub; now rewrite !subst_thenm).
  unfold directed_postcomposition_associativity.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 25). destruct reverse, variance, s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
