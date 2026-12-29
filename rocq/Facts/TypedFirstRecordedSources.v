(* Recorded inputs of baseless First fields with carrier-based generated inputs. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FirstRelativePlaces LastCommaCovariance RecordedMotivePlacement RecordedSignatureSyntax
  SignatureProjectionTyping TypedLastRecordedSources.
Import ListNotations.

Definition supported_first_input es X : Prop :=
  match X with
  | gen P _ => over_ctx (total entry_size es) X \/ from_carrier [] [] None es X \/
      (dir_of P = First /\ relative_first_fields es (entries P))
  | _ => True
  end.

Lemma first_field_placement es bz A R :
  entry_ok FirstOnly [] [] bz es (field A R) ->
  of_maps A /\
  (exists i, snd (base_type A) = var i /\ carrier_at es i) /\
  Forall (cov es [] bz) (fst (base_type A)) /\
  Forall2 (recorded es) (fst (base_type A)) R.
Proof.
  intro placed.
  inversion placed as [| | |? ? ? ? ? ? ? _ based records boundaries _| | | | | | |]; subst.
  inversion boundaries as [|? ? ? ? ? ? i _ covariant carrier|]; subst; try discriminate.
  rewrite app_nil_r in covariant.
  split; [exact based|]. split; [|now split].
  exists i. split; [congruence|exact carrier].
Qed.

Local Lemma first_recorded_input_at_cut Σ Γ es X r :
  Forall no_base_entry es -> supported_first_input es X -> cov es [] None X ->
  recorded es X (Some r) -> derivable Σ (j_tm Γ X star) -> operation_source es X (Some r).
Proof.
  intros no_base shape covariant record typed.
  inversion covariant as [vis hid bz t ambient|vis hid bz i place|vis hid bz P i m fit bound dir placement]; subst.
  - eapply TypedLastRecordedSources.fixed_input_at_record; eassumption.
  - apply recorded_operation_source; try assumption.
    now apply variable_place_recorded_motive_covariance.
  - cbn [supported_first_input] in shape. destruct shape as [[Z <-]|[principal|[first nested]]].
    + now apply recorded_fixed_operation_source, (Logic.proj1 record).
    + exact (TypedLastRecordedSources.typed_carrier_source_at_record Σ Γ es _ r no_base principal record typed).
    + apply recorded_operation_source; try assumption.
      now apply recorded_relative_first_generator.
Qed.

Theorem typed_first_operation_sources Σ Γ es A R :
  Forall no_base_entry es -> Forall (supported_first_input es) (fst (base_type A)) ->
  entry_ok FirstOnly [] [] None es (field A R) ->
  derivable Σ (j_ctx (sg_ctx (field A R :: es) ++ Γ)) ->
  Forall2 (operation_source es) (fst (base_type A)) R.
Proof.
  intros no_base supported placed formed.
  destruct (first_field_placement _ _ _ _ placed) as (based & _ & covariant & recorded).
  pose proof (Forall_inv_tail (displayed_field_objects_typed Σ Γ es A R based formed))
    as typed.
  apply operation_sources_from_recorded; [exact recorded|].
  intros X r member record. eapply first_recorded_input_at_cut; [exact no_base| | |exact record|].
  - exact (Logic.proj1 (Forall_forall _ _) supported X member).
  - exact (Logic.proj1 (Forall_forall _ _) covariant X member).
  - exact (Logic.proj1 (Forall_forall _ _) typed X member).
Qed.
