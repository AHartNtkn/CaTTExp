(* Formed First and Last placements supply the general morphism and lift premises. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation CheckedSignaturePrefixes JudgmentPresentations
  LastCommaCovariance LiftCarrierFormation MorphismPrefixFormation Presupposition
  RelativePlacementTransport StructuredLiftFormation StructuredSignatureFormation
  TermFormation TypedLastRecordedSources TypedLastStarCovariance.
Import ListNotations.

Local Lemma formed_last_star_entry_covariant_source Σ Γ es bz k F G r bs :
  all_entries LastOnly [] [] bz es ->
  star_term es [] bz F -> star_term es [] bz G -> val_source F = val_source G ->
  from_carrier [] [] bz es (val_source F) ->
  derivable Σ (j_ctx (sg_ctx (star_cell k F G r bs :: es) ++ Γ)) ->
  cov es [] bz (val_source F).
Proof.
  intros earlier left right same local formed.
  pose proof (last_prefix_has_no_base _ _ _ _ _ earlier eq_refl) as no_base.
  pose proof (formed_star_entry_types_total_target _ _ _ _ _ _ _ _ formed) as typed.
  remember (snd (star_ends F G)) as w eqn:ordered in typed.
  assert (term : star_term es [] bz w).
  { rewrite ordered. unfold star_ends. now destruct (star_sign F G). }
  assert (source_eq : val_source w = val_source F).
  { rewrite ordered. unfold star_ends. destruct (star_sign F G); cbn [snd]; congruence. }
  assert (where_from : from_carrier [] [] bz es (val_source w)) by now rewrite source_eq.
  rewrite <- source_eq. clear ordered source_eq.
  inversion term as [vis hid b S t N H family|vis hid b N H family|vis hid b Z P m mode base place slice_core sliced]; subst.
  - apply (covariance_after_arbitrary_cut_at_base [canonical_first (fam_total H); carrier]).
    eapply (checked_covariance_of_from_carrier_after_prefix Σ
      ([maps [var 0] (wk 1 (fam_total H)); star] ++ sg_ctx es ++ Γ)
      [canonical_first (fam_total H); carrier] es bz S).
    + repeat constructor.
    + exact no_base.
    + exact where_from.
    + exact (TypedLastStarCovariance.checked_pull_source_under_prefix _ _ _ _ _ _ _ typed).
  - destruct (family_base_and_total_over_last _ _ _ _ no_base family) as [N_over _].
    apply cov_fixed, fixed_over. now rewrite app_nil_r.
  - exfalso. apply (TypedLastStarCovariance.core_is_not_from_carrier es bz Z).
    now rewrite <- (structure_source_is_core Z P slice_core).
Qed.

Local Lemma last_entry_cases es bz e :
  entry_ok LastOnly [] [] bz es e ->
  e = carrier \/ (exists A R, e = field A R) \/
  (exists k F G r bs, e = star_cell k F G r bs).
Proof.
  intro placed. inversion placed; subst; try contradiction.
  - now left.
  - right; left. now do 2 eexists.
  - right; right. now do 5 eexists.
Qed.

Theorem formed_last_placement_in_any Σ Γ es bz :
  all_entries LastOnly [] [] bz es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  all_entries AnySignature [] [] bz es.
Proof.
  induction es as [|e es IH]; intros placed formed; [constructor|].
  assert (tail : all_entries LastOnly [] [] bz es) by now inversion placed.
  assert (head : entry_ok LastOnly [] [] bz es e) by now inversion placed.
  assert (formed_tail : derivable Σ (j_ctx (sg_ctx es ++ Γ))).
  {
    change (derivable Σ (j_ctx ((map (part_ty es e) (rev (seq 0 (entry_size e))) ++ sg_ctx es) ++ Γ))) in formed.
    rewrite <- app_assoc in formed. exact (context_suffix Σ _ (sg_ctx es ++ Γ) formed).
  }
  constructor; [exact (IH tail formed_tail)|].
  destruct (last_entry_cases es bz e head) as [-> | [(A & R & ->) | (k & F & G & r & bs & ->)]].
  - inversion head; subst. now apply ok_carrier.
  - pose proof (last_prefix_has_no_base _ _ _ _ _ tail eq_refl) as no_base.
    pose proof (typed_last_operation_covariance Σ Γ es bz A R no_base head formed) as sources.
    inversion head as [| | |? ? ? ? ? ? ? closed_prefix based records boundaries total_target| | | | | | |]; subst.
    apply ok_field; try assumption.
    inversion boundaries; subst; try discriminate.
    apply between_any; rewrite ?app_nil_r in *; try assumption; try reflexivity.
    match goal with layout : _ = fst (base_type A) |- _ => now rewrite layout end.
  - inversion head; subst. rewrite !app_nil_r in *.
    assert (covariant : cov es [] bz (val_source F)).
    {
      eapply formed_last_star_entry_covariant_source;
        [exact tail|eassumption|eassumption|eassumption| |exact formed].
      match goal with local : LastOnly = LastOnly -> _ |- _ => exact (local eq_refl) end.
    }
    apply ok_star_cell; try rewrite app_nil_r; try solve [assumption|discriminate].
    all: intro mode; first [discriminate mode|exact covariant].
Qed.

Theorem formed_signature_placement_in_any Σ Γ d es :
  signature_over Σ Γ d es -> any_signature (Sg d es).
Proof.
  intros signature. inversion signature as [P placement premises]; subst P.
  pose proof (Forall_inv premises) as formed.
  assert (convert : forall bz, placed (mode_of (Sg d es)) [] [] bz (Sg d es) ->
    all_entries AnySignature [] [] bz es /\
    match es with [] => True | _ :: earlier => Forall full_entry earlier end).
  {
    intros bz placed. inversion placed as [? ? ? ? ? all full _]; subst.
    split.
    - destruct d; [now apply first_placement_in_any|now apply (formed_last_placement_in_any Σ Γ)].
    - destruct es; [exact I|now apply Forall_inv_tail in full].
  }
  destruct placement as [plain|Z slice core_projection sliced].
  - destruct (convert None plain) as [entries_ok full]. now split; [left|].
  - destruct (convert (Some Z) slice) as [entries_ok full]. split; [right|exact full].
    exists Z. now split.
Qed.

Theorem formed_signature_morphism_formation Σ Γ d es :
  definitions_ok Σ -> signature_over Σ Γ d es -> checked_signature_morphism_formation Σ d es.
Proof.
  intros checked signature. apply placed_signature_morphism_formation; [exact checked|].
  now apply (formed_signature_placement_in_any Σ Γ).
Qed.

Theorem morphism_component_type_formation Σ Γ d es σ τ h i :
  definitions_ok Σ -> signature_over Σ Γ d es ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  i < total mor_size es ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_args Γ h (skipn (sg_mor P - i) (mor_ctx P σ τ ones))) ->
  derivable Σ (j_ty Γ (mor_ty d es i σ τ h ones)).
Proof.
  intros checked signature source target inside P ones h_typed.
  pose proof (formed_signature_placement_in_any Σ Γ d es signature) as placement.
  pose proof (Forall_inv_tail (Logic.proj1 (signature_over_iff Σ Γ d es) signature)) as premises.
  pose proof (placed_signature_morphism_formation Σ d es checked placement _ _ _ placement premises source target)
    as [context _].
  rewrite morphism_prefix_suffix in h_typed by (change (i <= total mor_size es); lia).
  exact (checked_morphism_component_type Σ Γ d es σ τ h i checked placement premises
    source target inside context h_typed).
Qed.

Theorem lift_points_formation Σ Γ d es s :
  definitions_ok Σ -> signature_over Σ Γ d es -> derivable Σ (j_args Γ s (sg_ctx es)) ->
  let P := Sg d es in
  let '(σ, τ) := match d with First => (gens P, s) | Last => (s, gens P) end in
  derivable Σ (j_args Γ (gens P) (sg_ctx es)) /\
  derivable Σ (j_args Γ (lifts P s (sg_mor P)) (mor_ctx P σ τ (one_mor d es σ))).
Proof.
  intros checked signature source P. cbv zeta.
  pose proof (formed_signature_placement_in_any Σ Γ d es signature) as placement.
  destruct d; split; try exact (generated_structure_typed Σ Γ _ es signature).
  all: exact (checked_any_lift_prefix Σ Γ _ es s checked signature placement source
    (sg_mor P) (Nat.le_refl _)).
Qed.

Theorem lift_rule_formation Σ Γ d es s i A ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (lft (Sg d es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked rule premises.
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rule premises) as (_ & _ & signature & _).
  pose proof (formed_signature_placement_in_any Σ Γ d es signature) as placement.
  exact (lift_rule_from_formed_morphisms Σ Γ d es s i A ps checked
    (placed_signature_morphism_formation Σ d es checked placement) placement rule premises).
Qed.

Corollary lift_type_formation Σ Γ d es s i A :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ (lft (Sg d es) s i) A) -> derivable Σ (j_ty Γ A).
Proof.
  intros checked typed.
  apply term_derivation_iff in typed as (ps & rule & premises).
  exact (lift_rule_formation Σ Γ d es s i A ps checked rule premises).
Qed.

Theorem lift_contraction_formation Σ Γ d es s T δ :
  definitions_ok Σ -> telescope_contracts Σ Γ (eLift (Sg d es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked contract.
  assert (signature : signature_over Σ Γ d es).
  { now destruct d; apply (Logic.proj1 (lift_contraction_inputs _ _ _ _ _ _ _ contract)). }
  pose proof (formed_signature_placement_in_any Σ Γ d es signature) as placement.
  exact (lift_contraction_from_formed_morphisms Σ Γ d es s T δ checked
    (placed_signature_morphism_formation Σ d es checked placement) placement contract).
Qed.
