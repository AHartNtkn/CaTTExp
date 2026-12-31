(* The chosen lift target of Fib after base change. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping FibrationSubstitution
  NamedTermSubstitution PasteSubstitution Presupposition ProductProjectionTyping PullbackFormation
  RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition change_arrow_source v s W X a b c i h :=
  gencoh [star; star; mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
    eqm (var 0) (var 1) (var 2) (var 3); arrv v s (var 0) (var 1) (var 3) (var 4)]
    (arrv v s (var 0) (var 1) (var 2) (var 4)) [W; X; a; b; c; i; h].

Definition pullback_comma_cell v s W B E S X g e q p t square f phi :=
  let ge := thenm W B E g e in let gq := thenm W B S g q in
  let onE := thenm W E X ge p in let onS := thenm W S X gq t in
  let pE := thenm B E X e p in let tS := thenm B S X q t in
  let left := thenm W B X g pE in let right := thenm W B X g tS in
  let i := glue (mH W X) [onE; left; right; onS]
    [(0, 1, assoc3 W B E X g e p); (1, 2, wh W B X g pE tS square);
     (3, 2, assoc3 W B S X g q t)] 0 3 in
  let ft := thenm W S X f t in
  let phi := term (postc (celv v s W S gq f phi) X t) in
  change_arrow_source v s W X onE onS ft i phi.

Lemma pullback_comma_cell_substitution f o s W B E S X g e q p t square cod phi :
  sub f (pullback_comma_cell o s W B E S X g e q p t square cod phi) =
  pullback_comma_cell o s (sub f W) (sub f B) (sub f E) (sub f S) (sub f X)
    (sub f g) (sub f e) (sub f q) (sub f p) (sub f t) (sub f square) (sub f cod) (sub f phi).
Proof.
  unfold pullback_comma_cell, change_arrow_source. cbn zeta.
  rewrite subst_gencoh. cbn [sub_args map].
  match goal with
  | |- context [sub f (term ?C)] => change (sub f (term C)) with (term (sub_cel f C))
  end.
  rewrite postc_celv_substitution, subst_glue, subst_mH. cbn [sub_args map].
  rewrite !subst_assoc3, !subst_wh, !subst_thenm. reflexivity.
Qed.

Definition pullback_comma_args v s E S X p t : list tm :=
  let P := pull_sg E S X p t in
  let B := gen P 0 in let e := gen P 1 in let q := gen P 2 in
  let Q := comma_sg v s B S q in
  let W := gen Q 0 in let g := gen Q 1 in let f := gen Q 2 in
  [pullback_comma_cell v s W B E S X g e q p t (gen P 3) f (gen Q 3);
   thenm W S X f t; thenm W B E g e; W].

Definition pullback_comma_map v s E S X p t : tm :=
  lft (comma_sg v s E X p) (pullback_comma_args v s E S X p t) 0.

Local Definition lift_comparison_parameters :=
  [star; star; star; star; mapT (var 0) (var 1); mapT (var 1) (var 2);
    mapT (var 2) (var 3); mapT (var 1) (var 3); mapT (var 0) (var 3);
    eqm (var 1) (var 3) (thenm (var 1) (var 2) (var 3) (var 5) (var 6)) (var 7);
    eqm (var 0) (var 3) (thenm (var 0) (var 1) (var 3) (var 4) (var 7)) (var 8)].

Local Definition lift_comparison_type :=
    eqm (var 0) (var 3)
      (thenm (var 0) (var 2) (var 3) (thenm (var 0) (var 1) (var 2) (var 4) (var 5)) (var 6))
      (var 8).

Local Definition lift_comparison W T E X h a p b d o k :=
  gencoh lift_comparison_parameters lift_comparison_type
    [W; T; E; X; h; a; p; b; d; o; k].

Definition pullback_lift_args v s E S X p t a o : list tm :=
  let P := pull_sg E S X p t in
  let Q := comma_sg v s (gen P 0) S (gen P 2) in
  let R := comma_sg v s E X p in
  let W := gen Q 0 in let f := gen Q 2 in
  let h := pullback_comma_map v s E S X p t in
  let k := cone_beta R (pullback_comma_args v s E S X p t) 2 in
  let lift := thenm W (gen R 0) E h a in
  let over := lift_comparison W (gen R 0) E X h a p (gen R 2) (thenm W S X f t) o k in
  [over; f; lift; W].

Definition pullback_lift_target v s E S X p t a o : tm :=
  lft (pull_sg E S X p t) (pullback_lift_args v s E S X p t a o) 0.

Definition pullback_lift_target_over v s E S X p t a o : tm :=
  cone_beta (pull_sg E S X p t) (pullback_lift_args v s E S X p t a o) 2.

Definition pullback_lift_target_to_total v s E S X p t a o : tm :=
  cone_beta (pull_sg E S X p t) (pullback_lift_args v s E S X p t a o) 1.


Local Lemma lift_comparison_formed Σ :
  derivable Σ (j_ty (tel_ctx lift_comparison_parameters)
    (lower_ty (length lift_comparison_parameters) lift_comparison_type)).
Proof.
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 45 []); [eapply derive; [apply r_empty|constructor]|].
  vm_compute. reflexivity.
Qed.

Local Lemma lift_comparison_typed Σ Γ W T E X h a p b d o k :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ h (mapT W T)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ b (mapT T X)) ->
  derivable Σ (j_tm Γ d (mapT W X)) ->
  derivable Σ (j_tm Γ o (eqm T X (thenm T E X a p) b)) ->
  derivable Σ (j_tm Γ k (eqm W X (thenm W T X h b) d)) ->
  derivable Σ (j_tm Γ (lift_comparison W T E X h a p b d o k)
    (eqm W X (thenm W E X (thenm W T E h a) p) d)).
Proof.
  intros W_type T_type E_type X_type h_type a_type p_type b_type d_type o_type k_type.
  change (derivable Σ (j_tm Γ (lift_comparison W T E X h a p b d o k)
    ((lower_ty (length lift_comparison_parameters) lift_comparison_type)
      [^ [k; o; d; b; p; a; h; X; E; T; W]]))).
  apply reflexivity_apply_coherence.
  - apply lift_comparison_formed.
  - apply (coherent_b_sound 16). vm_compute. reflexivity.
  - apply substitution_iff. split.
    + exact (type_context _ _ _ (lift_comparison_formed Σ)).
    + repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Theorem family_pullback_lift_targets_from_comma Σ Γ v s E S X p t a o :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  let R := comma_sg v s E X p in
  let P := pull_sg E S X p t in
  let Q := comma_sg v s (gen P 0) S (gen P 2) in
  let W := gen Q 0 in let f := gen Q 2 in
  let T := gen R 0 in let b := gen R 2 in
  let h := pullback_comma_map v s E S X p t in
  let k := cone_beta R (pullback_comma_args v s E S X p t) 2 in
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ f (mapT W S)) ->
  derivable Σ (j_tm Γ b (mapT T X)) ->
  derivable Σ (j_tm Γ h (mapT W T)) ->
  derivable Σ (j_tm Γ k (eqm W X (thenm W T X h b) (thenm W S X f t))) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ o (eqm T X (thenm T E X a p) b)) ->
  let lift := pullback_lift_target v s E S X p t a o in
  derivable Σ (j_tm Γ lift (mapT W (gen P 0))) /\
  derivable Σ (j_tm Γ (pullback_lift_target_over v s E S X p t a o)
      (eqm W S (thenm W (gen P 0) S lift (gen P 2)) f)) /\
  derivable Σ (j_tm Γ (pullback_lift_target_to_total v s E S X p t a o)
      (eqm W E (thenm W (gen P 0) E lift (gen P 1)) (thenm W T E h a))).
Proof.
  intros registry total source base projection change_base R P Q W f T b h k
    W_type T_type f_type b_type h_type k_type lift_type over_type lift.
  pose proof (thenm_typed Σ Γ W T E h a W_type T_type total h_type lift_type) as a_typed.
  pose proof (thenm_typed Σ Γ W S X f t W_type source base f_type change_base) as f_typed.
  pose proof (lift_comparison_typed Σ Γ W T E X h a p b (thenm W S X f t) o k
    W_type T_type total base h_type lift_type projection b_type f_typed over_type k_type) as comparison.
  set (c := lift_comparison W T E X h a p b (thenm W S X f t) o k) in *.
  change (pullback_lift_args v s E S X p t a o) with [c; f; thenm W T E h a; W] in *.
  split.
  - exact (into_pull_typed Σ Γ E S X p t W (thenm W T E h a) f c
      registry total source base projection change_base W_type a_typed f_type comparison).
  - split.
    + exact (pull_projection_beta_typed Σ Γ E S X p t W (thenm W T E h a) f c false
        registry total source base projection change_base W_type a_typed f_type comparison).
    + exact (pull_first_beta_typed Σ Γ E S X p t W (thenm W T E h a) f c
        registry total source base projection change_base W_type a_typed f_type comparison).
Qed.
