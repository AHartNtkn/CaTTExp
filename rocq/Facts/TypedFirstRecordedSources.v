(* Recorded inputs of baseless First fields. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import RecordedMotivePlacement RecordedSignatureSyntax.
Import ListNotations.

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

Theorem first_operation_sources es A R :
  entry_ok FirstOnly [] [] None es (field A R) ->
  Forall2 (operation_source es) (fst (base_type A)) R.
Proof.
  intro placed.
  destruct (first_field_placement _ _ _ _ placed) as (_ & _ & covariant & records).
  apply operation_sources_from_recorded; [exact records|].
  intros X r member record. apply operation_source_from_covariance; [|exact record].
  exact (Logic.proj1 (Forall_forall _ _) covariant X member).
Qed.
