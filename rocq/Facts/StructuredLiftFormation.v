(* Typed lift prefixes, lift rule formation and lift contraction formation. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation AmbientOperationFormation CheckedSignaturePrefixes JudgmentPresentations
  LiftCarrierFormation LiftRenaming MorphismPrefixFormation MorphismTelescopeFormation
  Presupposition RuleWidths SubstitutionJudgment TermFormation.
Import ListNotations.

Lemma checked_any_lift_prefix Σ Γ d es s :
  definitions_ok Σ -> signature_over Σ Γ d es -> any_signature (Sg d es) ->
  derivable Σ (j_args Γ s (sg_ctx es)) ->
  let P := Sg d es in
  let '(σ, τ) := match d with First => (gens P, s) | Last => (s, gens P) end in
  forall i, i <= sg_mor P ->
  derivable Σ (j_args Γ (lifts P s i) (morphism_prefix P σ τ (one_mor d es σ) i)).
Proof.
  intros checked signature any actual P. cbv zeta.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ d es) signature) as premises.
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked any (Forall_inv_tail premises))
    as [scope display].
  assert (width_s : length s = total entry_size es) by
    (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (width_g : length (gens P) = total entry_size es) by apply LiftRenaming.gens_length.
  destruct d; cbn [P] in *.
  all: induction i as [|i IH]; intro index.
  all: try (apply arguments_empty_iff; exact (arguments_source _ _ _ _ actual)).
  all: rewrite morphism_prefix_extend, AmbientLiftFormation.lifts_next; apply arguments_ext_iff; split; [apply IH; lia|].
  all: assert (bound : i < sg_mor P) by lia.
  all: assert (width_h : length (lifts P s i) = i) by apply LiftRenaming.lifts_length.
  all: unfold numbered_morphism_type.
  all: unfold P in *. cbn [dir_of] in *.
  all: rewrite (instantiate_indexed_morphism_type_at_placement (length Γ) _ _ _ _ _ _ _ (m := AnySignature) (bz := bz)) by
    (try assumption; apply one_mor_length).
  all: eapply derive; [apply r_tm; rewrite LiftRenaming.lift_row,
    (Logic.proj2 (Nat.ltb_lt _ _) bound); reflexivity|].
  all: apply Forall_cons_iff in premises as [side data].
  all: constructor; [exact side|apply Forall_app; split; [exact data|now constructor]].
Qed.

Lemma lift_contraction_from_formed_morphisms Σ Γ d es s T δ :
  definitions_ok Σ -> checked_signature_morphism_formation Σ d es -> any_signature (Sg d es) ->
  telescope_contracts Σ Γ (eLift (Sg d es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked formed any contract.
  destruct d; pose proof (lift_contraction_inputs _ _ _ _ _ _ _ contract) as (signature & source & -> & ->).
  all: pose proof (generated_structure_typed _ _ _ _ signature) as generators.
  all: pose proof (Forall_inv_tail (Logic.proj1 (signature_over_iff _ _ _ _) signature)) as premises.
  all: split.
  all: try first [exact (Logic.proj1 (formed Γ _ _ any premises generators source))
    | exact (Logic.proj1 (formed Γ _ _ any premises source generators))].
  all: exact (checked_any_lift_prefix _ _ _ _ _ checked signature any source _ (Nat.le_refl _)).
Qed.

Lemma checked_morphism_component_type Σ Γ d es σ τ h i :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  i < total mor_size es ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_ctx (mor_ctx P σ τ ones ++ Γ)) ->
  derivable Σ (j_args Γ h (morphism_prefix P σ τ ones i)) ->
  derivable Σ (j_ty Γ (mor_ty d es i σ τ h ones)).
Proof.
  intros checked any premises source target inside P ones context h_typed.
  destruct (any_signature_entries _ any) as [bz placed].
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Σ Γ d es checked any premises) as [scope display].
  pose proof (numbered_morphism_type_formed Σ Γ P σ τ ones i context inside) as generic.
  pose proof (substitute_relative_type Σ Γ _ _ _ checked h_typed generic) as typed.
  pose proof (arguments_length _ _ _ _ h_typed) as h_width. rewrite morphism_prefix_length in h_width.
  unfold numbered_morphism_type in typed. unfold P in typed. cbn [dir_of] in typed.
  rewrite (instantiate_indexed_morphism_type_at_placement (length Γ) d es i σ τ h ones (m := AnySignature) (bz := bz))
    in typed by (try assumption; try apply one_mor_length; rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  exact typed.
Qed.

Lemma lift_rule_from_formed_morphisms Σ Γ d es s i A ps :
  definitions_ok Σ -> checked_signature_morphism_formation Σ d es -> any_signature (Sg d es) ->
  rule_tm Σ Γ (lft (Sg d es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked formed any rule data.
  destruct (lift_rule_inputs Σ Γ _ s i A ps rule data) as (inside & -> & signature & source).
  set (P := Sg d es).
  fold P in inside, signature, source |- *.
  pose proof (checked_any_lift_prefix Σ Γ d es s checked signature any source) as prefix.
  pose proof (generated_structure_typed _ _ _ _ signature) as generators.
  pose proof (Forall_inv_tail (Logic.proj1 (signature_over_iff _ _ _ _) signature)) as premises.
  unfold lift_result_type. destruct d; cbn [entries dir_of] in *.
  all: specialize (prefix i (Nat.lt_le_incl _ _ inside)).
  - exact (checked_morphism_component_type Σ Γ First es (gens P) s (lifts P s i) i checked any premises
      generators source inside (Logic.proj1 (formed Γ _ _ any premises generators source)) prefix).
  - exact (checked_morphism_component_type Σ Γ Last es s (gens P) (lifts P s i) i checked any premises
      source generators inside (Logic.proj1 (formed Γ _ _ any premises source generators)) prefix).
Qed.

Local Lemma first_head_in_any es bz e :
  entry_ok FirstOnly [] [] bz es e -> entry_ok AnySignature [] [] bz es e.
Proof.
  intro placed. inversion placed; subst; try contradiction.
  - now apply ok_carrier.
  - apply ok_proj; [discriminate|assumption].
  - apply ok_el; [discriminate|assumption].
  - apply ok_field; try assumption.
    match goal with boundaries : between FirstOnly [] [] _ _ _ _ |- _ =>
      inversion boundaries; subst; try discriminate
    end.
    apply between_any; [reflexivity|assumption| |].
    + apply cov_carrier. rewrite app_nil_r. now apply AmbientOperationFormation.carrier_is_place.
    + cbn [not_total]. now intros _.
  - apply ok_over; [discriminate|assumption|assumption].
  - eapply ok_over_value; [discriminate|eassumption|eassumption|eassumption|eassumption|eassumption|eassumption].
  - eapply ok_over_cell; [discriminate|eassumption|eassumption|eassumption|eassumption|reflexivity|eassumption|eassumption].
Qed.

Lemma first_placement_in_any es bz :
  all_entries FirstOnly [] [] bz es -> all_entries AnySignature [] [] bz es.
Proof.
  induction es as [|e es IH]; intro entries; [constructor|].
  inversion entries; subst. constructor.
  - now apply IH.
  - now apply first_head_in_any.
Qed.
