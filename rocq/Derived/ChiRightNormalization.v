(* Relate the normalized weighted-arrow data to the exact fields of R. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivityTyping JudgmentPresentations
  NamedTermSubstitution Presupposition RunSound SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiIdentityCancellation ChiRightConeTyping InvertibleUnaryLift
  WeightedArrowComparison.
Import ListNotations.
Local Abbreviation v := var.

Definition chi_right_base_source W T E X t u p := thenm W E X (thenm W T E t u) p.
Definition chi_right_base_target W E X z p := thenm W E X z p.
Definition chi_right_image sign side W T E X t u p z m :=
  term (postc (celv sign side W E (thenm W T E t u) z m) X p).

Lemma chi_right_comparison_is_weighted sign side E X p T u W t z m k :
  chi_right_comparison_type sign side E X p T u W t z m k =
  compared_with_weight sign side W X (chi_right_base_source W T E X t u p)
    (chi_right_base_target W E X z p) (term (ChiIdentityCancellation.base_whisk sign side W T E X t u p))
    (chi_right_image sign side W T E X t u p z m) k.
Proof.
  unfold chi_right_comparison_type, compared_with_weight, chi_right_base_source, chi_right_base_target, chi_right_image.
  unfold ChiIdentityCancellation.weighted_base_arrow, weighted_arrow. cbv zeta.
  rewrite (ChiIdentityCancellation.base_whisk_as_cell sign side W T E X t u p) at 1.
  unfold eqc. rewrite ChiIdentityCancellation.post_arrv_hom.
  generalize (term (ChiIdentityCancellation.base_whisk sign side W T E X t u p)).
  generalize (term (postc (celv sign side W E (thenm W T E t u) z m) X p)).
  intros. destruct sign, side; reflexivity.
Qed.

Local Lemma cancel_template_typed Σ sign side :
  derivable Σ (j_tm (tel_ctx (weight_parameters sign side))
    (cancel_weighted_map sign side (v 8) (v 7) (v 6) (v 3) (v 5) (v 4) (v 2) (v 1) (v 0))
    (eqT (arrv sign side (v 8) (v 7) (v 6) (v 3)) (v 1) (v 2))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 55 [] _ empty). destruct sign, side; vm_compute; reflexivity.
Qed.

Lemma cancel_weighted_map_typed Σ Γ sign side W X a b i u M k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ i (cellT side W X a a)) ->
  derivable Σ (j_tm Γ u (eqT (cellT side W X a a) i (identity_lift_arrow side W X a))) ->
  derivable Σ (j_tm Γ M (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ k (arrv sign side W X a b)) ->
  derivable Σ (j_tm Γ r (compared_with_weight sign side W X a b i M k)) ->
  derivable Σ (j_tm Γ (cancel_weighted_map sign side W X a b i u M k r) (eqT (arrv sign side W X a b) k M)).
Proof.
  intros checked W_typed X_typed a_typed b_typed i_typed u_typed M_typed k_typed r_typed.
  pose proof (cancel_template_typed Σ sign side) as template.
  assert (values : derivable Σ (j_sub Γ [r; k; M; b; u; i; a; X; W] (tel_ctx (weight_parameters sign side)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    unfold weight_parameters, weight_base_parameters.
    destruct sign, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ values template) as instance.
  unfold cancel_weighted_map at 1 in instance.
  now rewrite subst_gencoh, ConeSubstitution.subst_eqT, WeightedArrowComparison.arrv_substitution in instance.
Qed.

Definition chi_right_normalize_k sign side E X p T u W t z m k r :=
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let unit := ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p in
  let M := chi_right_image sign side W T E X t u p z m in
  cancel_weighted_map sign side W X (chi_right_base_source W T E X t u p) (chi_right_base_target W E X z p)
    i unit M k r.

Local Lemma unary_path_fields Σ Γ sign side W X a b x y :
  let A := arrv sign side W X a b in derivable Σ (j_ty Γ (eqT A x y)) ->
  derivable Σ (j_ty Γ A) /\ derivable Σ (j_tm Γ x A) /\ derivable Σ (j_tm Γ y A).
Proof. cbv zeta. destruct sign, side; intro formed; destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as (? & ? & ? & _); now repeat split. Qed.

Lemma chi_right_weights_typed Σ Γ sign side E X p T u W t z m k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_ty Γ (chi_right_comparison_type sign side E X p T u W t z m k)) ->
  let a := chi_right_base_source W T E X t u p in let b := chi_right_base_target W E X z p in
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let unit := ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p in
  let M := chi_right_image sign side W T E X t u p z m in
  derivable Σ (j_tm Γ a (mapT W X)) /\ derivable Σ (j_tm Γ b (mapT W X)) /\
  derivable Σ (j_tm Γ i (cellT side W X a a)) /\
  derivable Σ (j_tm Γ unit (eqT (cellT side W X a a) i (identity_lift_arrow side W X a))) /\
  derivable Σ (j_tm Γ M (arrv sign side W X a b)).
Proof.
  intros checked W_typed T_typed E_typed X_typed t_typed u_typed p_typed z_typed r_formed a b i unit M.
  assert (a_typed : derivable Σ (j_tm Γ a (mapT W X))).
  { unfold a, chi_right_base_source. apply ProductProjectionTyping.thenm_typed; try assumption.
    now apply ProductProjectionTyping.thenm_typed. }
  assert (b_typed : derivable Σ (j_tm Γ b (mapT W X)))
    by (unfold b, chi_right_base_target; now apply ProductProjectionTyping.thenm_typed).
  pose proof (ChiIdentityCancellation.base_whisk_identity_typed Σ Γ sign side W T E X t u p
    W_typed T_typed E_typed X_typed t_typed u_typed p_typed) as i_cmp.
  assert (unit_typed : derivable Σ (j_tm Γ unit (eqT (cellT side W X a a) i (identity_lift_arrow side W X a))))
    by (destruct side; exact i_cmp).
  assert (i_formed : derivable Σ (j_ty Γ (eqT (cellT side W X a a) i (identity_lift_arrow side W X a)))).
  { unfold unit, ChiIdentityCancellation.base_whisk_identity, gencoh in unit_typed.
    apply term_derivation_iff in unit_typed as (ps & row & premises).
    exact (coherence_rule_formation _ _ _ _ _ _ _ checked row premises). }
  assert (i_typed : derivable Σ (j_tm Γ i (cellT side W X a a)))
    by (destruct side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ i_formed))).
  rewrite chi_right_comparison_is_weighted in r_formed. fold a b i M in r_formed.
  destruct (unary_path_fields Σ Γ sign side W X a b M (weighted_arrow sign side W X a b i k) r_formed)
    as (_ & M_typed & _).
  now repeat split.
Qed.

Theorem chi_right_normalization_data Σ Γ sign side E X p T u W t z m k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ t (mapT W T)) ->
  derivable Σ (j_tm Γ u (mapT T E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ z (mapT W E)) ->
  derivable Σ (j_tm Γ k (chi_right_base_type sign side E X p T u W t z)) ->
  derivable Σ (j_ty Γ (chi_right_comparison_type sign side E X p T u W t z m k)) ->
  derivable Σ (j_tm Γ r (chi_right_comparison_type sign side E X p T u W t z m k)) ->
  let a := chi_right_base_source W T E X t u p in let b := chi_right_base_target W E X z p in
  let i := term (ChiIdentityCancellation.base_whisk sign side W T E X t u p) in
  let unit := ChiIdentityCancellation.base_whisk_identity sign side W T E X t u p in
  let M := chi_right_image sign side W T E X t u p z m in
  derivable Σ (j_tm Γ (chi_right_normalize_k sign side E X p T u W t z m k r)
    (eqT (chi_right_base_type sign side E X p T u W t z) k M)) /\
  derivable Σ (j_tm Γ (compare_weighted_map sign side W X a b i unit M k r)
    (compare_weighted_type sign side W X a b i unit M k r)).
Proof.
  intros checked W_typed T_typed E_typed X_typed t_typed u_typed p_typed z_typed k_typed r_formed r_typed a b i unit M.
  destruct (chi_right_weights_typed Σ Γ sign side E X p T u W t z m k checked W_typed T_typed E_typed X_typed
    t_typed u_typed p_typed z_typed r_formed) as (a_typed & b_typed & i_typed & unit_typed & M_typed).
  rewrite chi_right_comparison_is_weighted in r_typed. fold a b i M in r_typed.
  split.
  - exact (cancel_weighted_map_typed Σ Γ sign side W X a b i unit M k r checked W_typed X_typed a_typed b_typed
      i_typed unit_typed M_typed k_typed r_typed).
  - exact (compare_weighted_map_typed Σ Γ sign side W X a b i unit M k r checked W_typed X_typed a_typed b_typed
      i_typed unit_typed M_typed k_typed r_typed).
Qed.
