(* Formation of all lift rows for ordinary operation signatures. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AmbientSignatureFormation JudgmentPresentations
  LiftCarrierFormation LiftRenaming MorphismTelescopeFormation OrdinaryMorphismFormation
  RecordedSignatureFormation RecordedSignatureSyntax Presupposition RuleWidths SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Definition numbered_morphism_type P σ τ ones i :=
  mor_ty (dir_of P) (entries (wk_sg i P)) i (map (wk i) σ) (map (wk i) τ)
    (vs 0 i) (map (wk i) ones).

Definition morphism_prefix P σ τ ones i : list ty :=
  map (numbered_morphism_type P σ τ ones) (rev (seq 0 i)).

Lemma morphism_prefix_extend P σ τ ones i :
  morphism_prefix P σ τ ones (S i) =
  numbered_morphism_type P σ τ ones i :: morphism_prefix P σ τ ones i.
Proof.
  unfold morphism_prefix. rewrite seq_S, rev_app_distr. now cbn [rev app map Nat.add].
Qed.

Lemma morphism_prefix_length P σ τ ones i :
  length (morphism_prefix P σ τ ones i) = i.
Proof. unfold morphism_prefix. now rewrite length_map, length_rev, length_seq. Qed.

Local Lemma numbered_morphism_type_formed Σ Γ P σ τ ones i :
  derivable Σ (j_ctx (mor_ctx P σ τ ones ++ Γ)) -> i < sg_mor P ->
  derivable Σ (j_ty (morphism_prefix P σ τ ones i ++ Γ) (numbered_morphism_type P σ τ ones i)).
Proof.
  intros formed bound.
  unfold mor_ctx in formed. fold (numbered_morphism_type P σ τ ones) in formed.
  replace (sg_mor P) with (S i + (sg_mor P - S i)) in formed by lia.
  rewrite seq_app, rev_app_distr, map_app, <- app_assoc in formed.
  apply (context_suffix Σ _ _) in formed.
  change (derivable Σ (j_ctx (morphism_prefix P σ τ ones (S i) ++ Γ))) in formed.
  rewrite morphism_prefix_extend in formed. now apply TypedRenaming.context_head in formed.
Qed.

Theorem operation_morphism_component_formation Σ Γ d es σ τ h i :
  definitions_ok Σ -> operation_entries es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  i < total mor_size es ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_args Γ h (morphism_prefix P σ τ ones i)) ->
  derivable Σ (j_ty Γ (mor_ty d es i σ τ h ones)).
Proof.
  intros checked fragment formed source target bound P ones prefix.
  destruct (operation_signature_scopes Σ Γ d es checked fragment formed) as (placed & scope & display).
  pose proof (Logic.proj1 (operation_morphism_context_and_identity Σ checked es fragment) Γ d σ τ
    formed source target) as ctx.
  pose proof (numbered_morphism_type_formed Σ Γ P σ τ ones i ctx bound) as generic.
  pose proof (substitute_relative_type Σ Γ _ _ _ checked prefix generic) as instantiated.
  pose proof (arguments_length _ _ _ _ prefix) as h_width. rewrite morphism_prefix_length in h_width.
  unfold numbered_morphism_type in instantiated.
  change (dir_of P) with d in instantiated.
  unfold P in instantiated.
  rewrite (instantiate_indexed_morphism_type (length Γ) d es) in instantiated by
    (try eassumption; try apply one_mor_length; rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  exact instantiated.
Qed.

Local Lemma lifts_next P s i :
  lifts P s (S i) = lft P s i :: lifts P s i.
Proof. unfold lifts. rewrite seq_S, rev_app_distr. now cbn [rev app map Nat.add]. Qed.

Theorem operation_lift_prefix_typed Σ Γ d es s :
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ d es ->
  derivable Σ (j_args Γ s (sg_ctx es)) ->
  let P := Sg d es in
  let '(σ, τ) := match d with First => (gens P, s) | Last => (s, gens P) end in
  forall i, i <= sg_mor P ->
  derivable Σ (j_args Γ (lifts P s i) (morphism_prefix P σ τ (one_mor d es σ) i)).
Proof.
  intros checked fragment signature actual P. cbv zeta.
  pose proof (generated_structure_typed Σ Γ d es signature) as generated.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ d es) signature) as premises.
  assert (formed : derivable Σ (j_ctx (sg_ctx es ++ Γ))) by exact (Forall_inv (Forall_inv_tail premises)).
  destruct d; cbn [P] in *.
  all: induction i as [|i IH]; intro index.
  all: try (apply arguments_empty_iff; exact (arguments_source _ _ _ _ actual)).
  all: rewrite morphism_prefix_extend, lifts_next; apply arguments_ext_iff; split; [apply IH; lia|].
  all: assert (bound : i < sg_mor P) by lia.
  all: destruct (operation_signature_scopes Σ Γ (dir_of P) es checked fragment formed) as (placed & scope & display).
  all: assert (width_s : length s = total entry_size es) by
    (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  all: assert (width_g : length (gens P) = total entry_size es) by apply LiftRenaming.gens_length.
  all: assert (width_h : length (lifts P s i) = i) by apply LiftRenaming.lifts_length.
  all: unfold numbered_morphism_type.
  all: unfold P in *. cbn [dir_of] in *.
  all: rewrite (instantiate_indexed_morphism_type (length Γ)) by
    (try assumption; apply one_mor_length).
  all: eapply derive; [apply r_tm; rewrite LiftRenaming.lift_row,
    (Logic.proj2 (Nat.ltb_lt _ _) bound); reflexivity|].
  all: apply Forall_cons_iff in premises as [side data].
  all: constructor; [exact side|apply Forall_app; split; [exact data|now constructor]].
Qed.

Theorem operation_lift_rule_formation Σ Γ d es s i A ps :
  definitions_ok Σ -> operation_entries es ->
  rule_tm Σ Γ (lft (Sg d es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked fragment row premises.
  destruct (lift_rule_inputs Σ Γ _ s i A ps row premises)
    as (index & -> & signature & actual).
  pose proof (operation_lift_prefix_typed Σ Γ d es s checked fragment signature actual) as prefix.
  pose proof (generated_structure_typed Σ Γ d es signature) as generated.
  pose proof (Logic.proj1 (signature_over_iff Σ Γ d es) signature) as signature_premises.
  assert (formed : derivable Σ (j_ctx (sg_ctx es ++ Γ))) by exact (Forall_inv (Forall_inv_tail signature_premises)).
  unfold lift_result_type. destruct d; cbn [entries dir_of].
  all: eapply operation_morphism_component_formation; try eassumption.
  all: apply prefix; lia.
Qed.


Lemma lift_contraction_inputs Σ Γ d es s T δ :
  telescope_contracts Σ Γ (eLift (Sg d es) s) T δ ->
  let P := Sg d es in
  let '(σ, τ) := match d with First => (gens P, s) | Last => (s, gens P) end in
  signature_over Σ Γ d es /\ derivable Σ (j_args Γ s (sg_ctx es)) /\
  T = mor_ctx P σ τ (one_mor d es σ) /\ δ = lifts P s (sg_mor P).
Proof.
  intro contraction.
  apply telescope_contracts_iff in contraction as (K & row & -> & -> & premises).
  destruct (subst_ok Γ s (sg_ctx es)) as [ps|] eqn:computed;
    [|destruct d; cbn [contracts_to dir_of entries] in row; now rewrite computed in row].
  destruct d; cbn [contracts_to dir_of entries] in row;
    rewrite computed in row; injection row as <-.
  all: cbn [Rules.premises] in premises.
  all: apply Forall_cons_iff in premises as [side other].
  all: lazymatch type of side with
       | derivable _ (j_side (s_signature ?P)) =>
           change (Forall (derivable Σ) (sg_ok Γ P ++ ps)) in other
       end.
  all: apply Forall_app in other as [signature_premises flat].
  all: split; [apply signature_over_iff; now constructor|].
  all: split; [apply arguments_premises_iff; now exists ps|now split].
Qed.

Theorem operation_lift_contraction_formation Σ Γ d es s T δ :
  definitions_ok Σ -> operation_entries es ->
  telescope_contracts Σ Γ (eLift (Sg d es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked fragment contraction.
  destruct d; pose proof (lift_contraction_inputs _ _ _ _ _ _ _ contraction)
    as (signature & actual & -> & ->).
  all: pose proof (generated_structure_typed _ _ _ _ signature) as generated.
  all: apply signature_over_iff in signature as applied.
  all: pose proof (Forall_inv (Forall_inv_tail applied)) as display.
  all: split.
  all: try (eapply (Logic.proj1 (operation_morphism_context_and_identity Σ checked es fragment)); eassumption).
  all: exact (operation_lift_prefix_typed _ _ _ _ _ checked fragment signature actual _ (Nat.le_refl _)).
Qed.

Theorem ambient_morphism_component_formation Σ Γ d es σ τ h i :
  definitions_ok Σ -> ambient_entries es ->
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  i < total mor_size es ->
  let P := Sg d es in let ones := one_mor d es σ in
  derivable Σ (j_args Γ h (morphism_prefix P σ τ ones i)) ->
  derivable Σ (j_ty Γ (mor_ty d es i σ τ h ones)).
Proof.
  intros checked fragment.
  exact (operation_morphism_component_formation Σ Γ d es σ τ h i checked
    (ambient_entries_are_operation_entries es fragment)).
Qed.

Theorem ambient_lift_prefix_typed Σ Γ d es s :
  definitions_ok Σ -> ambient_entries es -> signature_over Σ Γ d es ->
  derivable Σ (j_args Γ s (sg_ctx es)) ->
  let P := Sg d es in
  let '(σ, τ) := match d with First => (gens P, s) | Last => (s, gens P) end in
  forall i, i <= sg_mor P ->
  derivable Σ (j_args Γ (lifts P s i) (morphism_prefix P σ τ (one_mor d es σ) i)).
Proof.
  intros checked fragment.
  exact (operation_lift_prefix_typed Σ Γ d es s checked
    (ambient_entries_are_operation_entries es fragment)).
Qed.

Theorem ambient_lift_rule_formation Σ Γ d es s i A ps :
  definitions_ok Σ -> ambient_entries es ->
  rule_tm Σ Γ (lft (Sg d es) s i) = Some (ps, A) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ A).
Proof.
  intros checked fragment.
  exact (operation_lift_rule_formation Σ Γ d es s i A ps checked
    (ambient_entries_are_operation_entries es fragment)).
Qed.

Theorem ambient_lift_contraction_formation Σ Γ d es s T δ :
  definitions_ok Σ -> ambient_entries es ->
  telescope_contracts Σ Γ (eLift (Sg d es) s) T δ ->
  derivable Σ (j_ctx (T ++ Γ)) /\ derivable Σ (j_args Γ δ T).
Proof.
  intros checked fragment.
  exact (operation_lift_contraction_formation Σ Γ d es s T δ checked
    (ambient_entries_are_operation_entries es fragment)).
Qed.
