(* The checked lift rule and contraction for signatures ending in a structured row. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientLiftFormation CheckedSignaturePrefixes JudgmentPresentations
  LiftCarrierFormation LiftRenaming MorphismTelescopeFormation MorphismPrefixFormation Presupposition RuleWidths StructuredSignatureFormation
  SubstitutionJudgment TermFormation.
Import ListNotations.

Local Lemma checked_any_lift_prefix Σ Γ d es s :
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

Local Lemma structured_row_lift_any Σ Γ d es e :
  recorded_structured_row es e -> signature_over Σ Γ d (e :: es) -> any_signature (Sg d (e :: es)).
Proof.
  intros [ordinary _] signature. inversion signature as [entries placement data]; subst.
  split; [now left|].
  assert (full : Forall full_entry (e :: es)).
  {
    inversion placement; subst;
      match goal with P : placed _ _ _ _ _ |- _ => now inversion P end.
  }
  exact (Forall_inv_tail full).
Qed.

Theorem structured_row_lift_contraction_formation Σ Γ d es e s T δ :
  definitions_ok Σ -> structured_signature_entries es -> recorded_structured_row es e ->
  telescope_contracts Σ Γ (eLift (Sg d (e :: es)) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked base row contract.
  pose proof (structured_signature_morphism_formation Σ d (e :: es) checked
    (structured_signature_value es e base row)) as formed.
  destruct d; pose proof (lift_contraction_inputs _ _ _ _ _ _ _ contract) as (signature & source & -> & ->).
  all: pose proof (structured_row_lift_any _ _ _ _ _ row signature) as any.
  all: pose proof (generated_structure_typed _ _ _ _ signature) as generators.
  all: pose proof (Forall_inv_tail (Logic.proj1 (signature_over_iff _ _ _ _) signature)) as premises.
  all: split.
  all: try first [exact (Logic.proj1 (formed Γ _ _ any premises generators source))
    | exact (Logic.proj1 (formed Γ _ _ any premises source generators))].
  all: exact (checked_any_lift_prefix _ _ _ _ _ checked signature any source _ (Nat.le_refl _)).
Qed.

Local Lemma checked_morphism_component_type Σ Γ d es σ τ h i :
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

Theorem structured_row_lift_rule_formation Σ Γ d es e s i A ps :
  definitions_ok Σ -> structured_signature_entries es -> recorded_structured_row es e ->
  rule_tm Σ Γ (lft (Sg d (e :: es)) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked base row rule data.
  destruct (lift_rule_inputs Σ Γ _ s i A ps rule data) as (inside & -> & signature & source).
  set (E := e :: es). set (P := Sg d E).
  fold P E in inside, signature, source |- *.
  pose proof (structured_row_lift_any Σ Γ d es e row signature) as any.
  pose proof (structured_signature_morphism_formation Σ d (e :: es) checked
    (structured_signature_value es e base row)) as formed.
  pose proof (checked_any_lift_prefix Σ Γ d E s checked signature any source) as prefix.
  pose proof (generated_structure_typed _ _ _ _ signature) as generators.
  pose proof (Forall_inv_tail (Logic.proj1 (signature_over_iff _ _ _ _) signature)) as premises.
  unfold lift_result_type. destruct d; cbn [entries dir_of] in *.
  all: specialize (prefix i (Nat.lt_le_incl _ _ inside)).
  - exact (checked_morphism_component_type Σ Γ First E (gens P) s (lifts P s i) i checked any premises
      generators source inside (Logic.proj1 (formed Γ _ _ any premises generators source)) prefix).
  - exact (checked_morphism_component_type Σ Γ Last E s (gens P) (lifts P s i) i checked any premises
      source generators inside (Logic.proj1 (formed Γ _ _ any premises source generators)) prefix).
Qed.
