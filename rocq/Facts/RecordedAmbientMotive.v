(* A source independent of the signature needs no placement transport at its cut. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import RecordedMotivePlacement RecordedSignatureSyntax.
Import ListNotations.

Lemma operation_source_at_empty_record es X :
  recorded es X (Some 0) -> operation_source es X (Some 0).
Proof.
  intros [bound ambient]. rewrite Nat.sub_0_r, firstn_all in ambient.
  destruct ambient as [A <-]. now apply recorded_fixed_operation_source.
Qed.

Definition recorded_cut_preserves_el es r :=
  r = 0 \/ el_lookup_neutral (source_later es r).

Theorem operation_source_at_cut_preserving_el es X r :
  cov es [] None X -> recorded es X r ->
  (forall k, r = Some k -> recorded_cut_preserves_el es k) ->
  operation_source es X r.
Proof.
  intros covariance record cuts. destruct r as [k|].
  - destruct (cuts k eq_refl) as [-> | detached].
    + now apply operation_source_at_empty_record.
    + apply operation_source_at_el_neutral_cut; [exact covariance|exact record|].
      intros r equal. now injection equal as <-.
  - destruct record as [A <-]. apply omitted_operation_source.
Qed.

Lemma recorded_cut_preserves_el_cons es e r :
  r <= length es -> no_base_entry e ->
  recorded_cut_preserves_el es r -> recorded_cut_preserves_el (e :: es) r.
Proof.
  intros index plain [empty | detached]; [now left|right].
  unfold source_later. cbn [length].
  replace (S (length es) - r) with (S (length es - r)) by lia.
  cbn [firstn].
  change (el_lookup_neutral ([e] ++ firstn (length es - r) es)).
  apply el_lookup_neutral_append; [|exact detached].
  apply no_base_entries_detached. now repeat constructor.
Qed.
