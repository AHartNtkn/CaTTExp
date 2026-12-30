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

Definition empty_or_detached_recorded_cut es r :=
  r = 0 \/ detached_without_el (source_later es r).

Theorem operation_source_at_empty_or_detached_cut es X r :
  cov es [] None X -> recorded es X r ->
  (forall k, r = Some k -> empty_or_detached_recorded_cut es k) ->
  operation_source es X r.
Proof.
  intros covariance record cuts. destruct r as [k|].
  - destruct (cuts k eq_refl) as [-> | detached].
    + now apply operation_source_at_empty_record.
    + apply operation_source_at_detached_cut; [exact covariance|exact record|].
      intros r equal. now injection equal as <-.
  - destruct record as [A <-]. apply omitted_operation_source.
Qed.

Lemma empty_or_detached_recorded_cut_cons es e r :
  r <= length es -> no_base_entry e ->
  empty_or_detached_recorded_cut es r -> empty_or_detached_recorded_cut (e :: es) r.
Proof.
  intros index plain [empty | detached]; [now left|right].
  unfold source_later. cbn [length].
  replace (S (length es) - r) with (S (length es - r)) by lia.
  cbn [firstn]. now apply detached_without_el_cons.
Qed.
