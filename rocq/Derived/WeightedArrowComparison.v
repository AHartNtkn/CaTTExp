(* Transport an equality along a change to the argument of an identity action. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationSubstitution
  NamedTermSubstitution Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import InvertibleUnaryLift UnaryInverseTransport.
Import ListNotations.
Local Abbreviation v := var.

Definition weighted_arrow sign side W X a b i k :=
  term (thenv sign (celv sign side W X a a i) (celv sign side W X a b k)).

Definition compared_with_weight sign side W X a b i M k :=
  eqT (arrv sign side W X a b) M (weighted_arrow sign side W X a b i k).

Definition weight_base_parameters sign side :=
  [star; star; mapT (v 0) (v 1); cellT side (v 0) (v 1) (v 2) (v 2);
   eqT (cellT side (v 0) (v 1) (v 2) (v 2)) (v 3) (identity_lift_arrow side (v 0) (v 1) (v 2));
   mapT (v 0) (v 1); arrv sign side (v 0) (v 1) (v 2) (v 5)].

Definition weight_parameters sign side :=
  weight_base_parameters sign side ++ [arrv sign side (v 0) (v 1) (v 2) (v 5);
    compared_with_weight sign side (v 0) (v 1) (v 2) (v 5) (v 3) (v 6) (v 7)].

Definition cancel_weighted_map sign side W X a b i u M k r :=
  gencoh (weight_parameters sign side) (eqT (arrv sign side (v 0) (v 1) (v 2) (v 5)) (v 7) (v 6))
    [W; X; a; i; u; b; M; k; r].

Definition canonical_weighted_map sign side W X a b i u M :=
  gencoh (weight_base_parameters sign side) (compared_with_weight sign side (v 0) (v 1) (v 2) (v 5) (v 3) (v 6) (v 6))
    [W; X; a; i; u; b; M].

Definition composed_arrow sign side W X a a' b i k :=
  term (thenv sign (celv sign side W X a a' i) (celv sign side W X a' b k)).

Definition weighted_congruence sign side W X a a' b i k k' κ :=
  gencoh
    [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
      arrv sign side (v 0) (v 1) (v 2) (v 3);
      arrv sign side (v 0) (v 1) (v 3) (v 4); arrv sign side (v 0) (v 1) (v 3) (v 4);
      eqT (arrv sign side (v 0) (v 1) (v 3) (v 4)) (v 6) (v 7)]
    (eqT (arrv sign side (v 0) (v 1) (v 2) (v 4))
      (composed_arrow sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
      (composed_arrow sign side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7)))
    [W; X; a; a'; b; i; k; k'; κ].

Definition transport_weighted_at sign side W X a b i M k k' r κ :=
  unary_arrow_two (gap_at side) true W X (InvertibleUnaryLift.source_end sign a b) (InvertibleUnaryLift.target_end sign a b)
    M (weighted_arrow sign side W X a b i k) (weighted_arrow sign side W X a b i k') r
    (weighted_congruence sign side W X a a b i k k' κ).

Definition transported_weighted_map sign side W X a b i u M k r :=
  transport_weighted_at sign side W X a b i M k M r (cancel_weighted_map sign side W X a b i u M k r).

Definition compare_weighted_type sign side W X a b i u M k r :=
  eqT (compared_with_weight sign side W X a b i M M)
    (transported_weighted_map sign side W X a b i u M k r)
    (canonical_weighted_map sign side W X a b i u M).

Definition compare_weighted_map sign side W X a b i u M k r :=
  gencoh (weight_parameters sign side)
    (compare_weighted_type sign side (v 0) (v 1) (v 2) (v 5) (v 3) (v 4) (v 6) (v 7) (v 8))
    [W; X; a; i; u; b; M; k; r].

Local Definition weighted_comparison_template sign side :=
  j_tm (tel_ctx (weight_parameters sign side))
    (compare_weighted_map sign side (v 8) (v 7) (v 6) (v 3) (v 5) (v 4) (v 2) (v 1) (v 0))
    (compare_weighted_type sign side (v 8) (v 7) (v 6) (v 3) (v 5) (v 4) (v 2) (v 1) (v 0)).

Local Lemma weighted_comparison_template_typed Σ sign side :
  derivable Σ (weighted_comparison_template sign side).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 100 [] _ empty). destruct sign, side; vm_compute; reflexivity.
Qed.

Local Lemma arrv_substitution f sign side W X a b :
  sub_ty f (arrv sign side W X a b) = arrv sign side (sub f W) (sub f X) (sub f a) (sub f b).
Proof. now destruct sign. Qed.

Local Lemma composed_arrow_substitution f sign side W X a a' b i k :
  sub f (composed_arrow sign side W X a a' b i k) =
  composed_arrow sign side (sub f W) (sub f X) (sub f a) (sub f a') (sub f b) (sub f i) (sub f k).
Proof.
  unfold composed_arrow.
  pose proof (thenv_one_substitution f sign (celv sign side W X a a' i) (celv sign side W X a' b k)
    (celv_dimension _ _ _ _ _ _ _) (celv_dimension _ _ _ _ _ _ _)) as same.
  rewrite !celv_substitution in same. exact (f_equal term same).
Qed.

Local Lemma compared_with_weight_substitution f sign side W X a b i M k :
  sub_ty f (compared_with_weight sign side W X a b i M k) =
  compared_with_weight sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f i) (sub f M) (sub f k).
Proof.
  unfold compared_with_weight. rewrite ConeSubstitution.subst_eqT, arrv_substitution.
  change (sub f (weighted_arrow sign side W X a b i k))
    with (sub f (composed_arrow sign side W X a a b i k)).
  now rewrite composed_arrow_substitution.
Qed.

Local Lemma transport_weighted_at_substitution f sign side W X a b i M k k' r κ :
  sub f (transport_weighted_at sign side W X a b i M k k' r κ) =
  transport_weighted_at sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f i) (sub f M)
    (sub f k) (sub f k') (sub f r) (sub f κ).
Proof.
  unfold transport_weighted_at, unary_arrow_two. cbn [sub tr_tm map]. fold sub.
  change (sub f (weighted_arrow sign side W X a b i k)) with (sub f (composed_arrow sign side W X a a b i k)).
  change (sub f (weighted_arrow sign side W X a b i k')) with (sub f (composed_arrow sign side W X a a b i k')).
  rewrite !composed_arrow_substitution.
  unfold weighted_congruence. rewrite subst_gencoh. now destruct sign.
Qed.

Local Lemma transported_weighted_map_substitution f sign side W X a b i u M k r :
  sub f (transported_weighted_map sign side W X a b i u M k r) =
  transported_weighted_map sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f i) (sub f u) (sub f M) (sub f k) (sub f r).
Proof. unfold transported_weighted_map. rewrite transport_weighted_at_substitution. unfold cancel_weighted_map. now rewrite subst_gencoh. Qed.

Local Lemma compare_weighted_type_substitution f sign side W X a b i u M k r :
  sub_ty f (compare_weighted_type sign side W X a b i u M k r) =
  compare_weighted_type sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f i) (sub f u) (sub f M) (sub f k) (sub f r).
Proof.
  unfold compare_weighted_type. rewrite ConeSubstitution.subst_eqT, compared_with_weight_substitution,
    transported_weighted_map_substitution.
  unfold canonical_weighted_map. now rewrite subst_gencoh.
Qed.

Local Lemma compare_weighted_map_substitution f sign side W X a b i u M k r :
  sub f (compare_weighted_map sign side W X a b i u M k r) =
  compare_weighted_map sign side (sub f W) (sub f X) (sub f a) (sub f b) (sub f i) (sub f u) (sub f M) (sub f k) (sub f r).
Proof. unfold compare_weighted_map. now rewrite subst_gencoh. Qed.

Theorem compare_weighted_map_typed Σ Γ sign side W X a b i u M k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ i (cellT side W X a a)) ->
  derivable Σ (j_tm Γ u (eqT (cellT side W X a a) i (identity_lift_arrow side W X a))) ->
  derivable Σ (j_tm Γ M (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ k (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ r (compared_with_weight sign side W X a b i M k)) ->
  derivable Σ (j_tm Γ (compare_weighted_map sign side W X a b i u M k r)
    (compare_weighted_type sign side W X a b i u M k r)).
Proof.
  intros checked W_typed X_typed a_typed b_typed i_typed u_typed M_typed k_typed r_typed.
  pose proof (weighted_comparison_template_typed Σ sign side) as template.
  unfold weighted_comparison_template in template.
  set (args := [r; k; M; b; u; i; a; X; W]).
  assert (values : derivable Σ (j_sub Γ args (tel_ctx (weight_parameters sign side)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold args, weight_parameters, weight_base_parameters.
    destruct sign, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ values template) as instance.
  now rewrite compare_weighted_map_substitution, compare_weighted_type_substitution in instance.
Qed.

Local Definition transport_parameters sign side :=
  weight_parameters sign side ++ [arrv sign side (v 0) (v 1) (v 2) (v 5);
    eqT (arrv sign side (v 0) (v 1) (v 2) (v 5)) (v 7) (v 9)].

Local Lemma transport_template_typed Σ sign side :
  derivable Σ (j_tm (tel_ctx (transport_parameters sign side))
    (transport_weighted_at sign side (v 10) (v 9) (v 8) (v 5) (v 7) (v 4) (v 3) (v 1) (v 2) (v 0))
    (compared_with_weight sign side (v 10) (v 9) (v 8) (v 5) (v 7) (v 4) (v 1))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 90 [] _ empty). destruct sign, side; vm_compute; reflexivity.
Qed.

Theorem transport_weighted_at_typed Σ Γ sign side W X a b i u M k k' r κ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ i (cellT side W X a a)) ->
  derivable Σ (j_tm Γ u (eqT (cellT side W X a a) i (identity_lift_arrow side W X a))) ->
  derivable Σ (j_tm Γ M (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ k (arrv sign side W X a b)) -> derivable Σ (j_tm Γ k' (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ r (compared_with_weight sign side W X a b i M k)) ->
  derivable Σ (j_tm Γ κ (eqT (arrv sign side W X a b) k k')) ->
  derivable Σ (j_tm Γ (transport_weighted_at sign side W X a b i M k k' r κ)
    (compared_with_weight sign side W X a b i M k')).
Proof.
  intros checked W_typed X_typed a_typed b_typed i_typed u_typed M_typed k_typed k'_typed r_typed κ_typed.
  pose proof (transport_template_typed Σ sign side) as template.
  assert (values : derivable Σ (j_sub Γ [κ; k'; r; k; M; b; u; i; a; X; W] (tel_ctx (transport_parameters sign side)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold transport_parameters, weight_parameters, weight_base_parameters.
    destruct sign, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ values template) as instance.
  now rewrite transport_weighted_at_substitution, compared_with_weight_substitution in instance.
Qed.

Definition transport_weighted_refl_type sign side W X a b i M k r :=
  eqT (compared_with_weight sign side W X a b i M k) r
    (transport_weighted_at sign side W X a b i M k k r (reflT (arrv sign side W X a b) k)).

Definition transport_weighted_refl sign side W X a b i u M k r :=
  gencoh (weight_parameters sign side)
    (transport_weighted_refl_type sign side (v 0) (v 1) (v 2) (v 5) (v 3) (v 6) (v 7) (v 8))
    [W; X; a; i; u; b; M; k; r].

Local Lemma transport_refl_template_typed Σ sign side :
  derivable Σ (j_tm (tel_ctx (weight_parameters sign side))
    (transport_weighted_refl sign side (v 8) (v 7) (v 6) (v 3) (v 5) (v 4) (v 2) (v 1) (v 0))
    (transport_weighted_refl_type sign side (v 8) (v 7) (v 6) (v 3) (v 5) (v 2) (v 1) (v 0))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 100 [] _ empty). destruct sign, side; vm_compute; reflexivity.
Qed.

Theorem transport_weighted_refl_typed Σ Γ sign side W X a b i u M k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ i (cellT side W X a a)) ->
  derivable Σ (j_tm Γ u (eqT (cellT side W X a a) i (identity_lift_arrow side W X a))) ->
  derivable Σ (j_tm Γ M (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ k (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ r (compared_with_weight sign side W X a b i M k)) ->
  derivable Σ (j_tm Γ (transport_weighted_refl sign side W X a b i u M k r)
    (transport_weighted_refl_type sign side W X a b i M k r)).
Proof.
  intros checked W_typed X_typed a_typed b_typed i_typed u_typed M_typed k_typed r_typed.
  pose proof (transport_refl_template_typed Σ sign side) as template.
  assert (values : derivable Σ (j_sub Γ [r; k; M; b; u; i; a; X; W] (tel_ctx (weight_parameters sign side)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold weight_parameters, weight_base_parameters.
    destruct sign, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ values template) as instance.
  unfold transport_weighted_refl at 1 in instance. rewrite subst_gencoh in instance.
  unfold transport_weighted_refl_type in instance |- *.
  rewrite ConeSubstitution.subst_eqT, compared_with_weight_substitution, transport_weighted_at_substitution,
    subst_reflT, arrv_substitution in instance. exact instance.
Qed.
