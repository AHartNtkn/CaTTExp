(* Recorded sources of formed, baseless Last signatures. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LastCommaCovariance RecordedMotivePlacement RecordedSignatureSyntax
  SignatureProjectionTyping SourceSubstitution.
Import ListNotations.

Local Lemma typed_carrier_source_at_record Σ Γ es S r :
  Forall no_base_entry es -> from_carrier [] [] None es S ->
  recorded es S (Some r) -> derivable Σ (j_tm Γ S star) ->
  operation_source es S (Some r).
Proof.
  intros no_base source record typed.
  assert (covariant : cov es [] None S).
  { pose proof (checked_covariance_of_from_carrier_after_prefix Σ Γ [] es None S
      (Forall_nil _) no_base source) as placed.
    cbn [total app] in placed. rewrite wk_zero in placed. now apply placed. }
  now apply operation_source_from_covariance.
Qed.

Local Lemma fixed_input_at_record es S r :
  fixed es [] None S -> recorded es S (Some r) -> operation_source es S (Some r).
Proof.
  intros ambient [bound _]. apply fixed_last_over_context in ambient.
  destruct ambient as [W <-]. now apply recorded_fixed_operation_source.
Qed.

Theorem typed_last_operation_sources Σ Γ es A R :
  Forall no_base_entry es ->
  entry_ok LastOnly [] [] None es (field A R) ->
  derivable Σ (j_ctx (sg_ctx (field A R :: es) ++ Γ)) ->
  Forall2 (operation_source es) (fst (base_type A)) R.
Proof.
  intros no_base placed formed.
  inversion placed as [| | |? ? ? ? ? ? ? _ based records boundaries _| | | | | | |]; subst.
  pose proof (Forall_inv_tail (displayed_field_objects_typed Σ Γ es A R based formed))
    as objects.
  remember (fst (base_type A)) as Xs in records, boundaries, objects |- *.
  clear HeqXs.
  apply operation_sources_from_recorded; [exact records|].
  intros S r source record.
  assert (typed : derivable Σ (j_tm (sg_ctx es ++ Γ) S star)).
  { exact (Logic.proj1 (Forall_forall _ _) objects S source). }
  inversion boundaries; subst; try discriminate; rewrite ?app_nil_r in *.
  apply in_app_or in source as [left|[principal|right]].
  - eapply fixed_input_at_record; [|exact record].
    match goal with H : Forall (fixed es [] None) ?l, member : In S ?l |- _ =>
      exact (Logic.proj1 (Forall_forall (fixed es [] None) l) H S member)
    end.
  - subst S. eapply typed_carrier_source_at_record; eassumption.
  - eapply fixed_input_at_record; [|exact record].
    match goal with H : Forall (fixed es [] None) ?l, member : In S ?l |- _ =>
      exact (Logic.proj1 (Forall_forall (fixed es [] None) l) H S member)
    end.
Qed.
