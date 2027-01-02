(* Every absolute parallel apex is covariant at the same ambient carrier. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax LastCommaCovariance
  PlacesAmbientSyntax RelativePlacementTransport.
Import ListNotations.

Local Lemma absolute_parallel_fields g m C :
  exists later, entries (parallel_sg g m C) = later ++ [carrier] /\
    total entry_size later = 2*m /\
    Forall (fun e => match e with field _ _ => True | _ => False end) later.
Proof.
  induction m as [|k [later [shape [width fields]]]].
  - exists []. repeat constructor.
  - rewrite absolute_parallel_entries_step,shape.
    exists (field (absolute_parallel_second_ty g k C) [Some 1] ::
      field (absolute_parallel_first_ty g k C) [Some 1] :: later).
    split; [reflexivity|]. split.
    + cbn [total entry_size]. lia.
    + now repeat constructor.
Qed.

Theorem absolute_parallel_placed es g m C :
  cov es [] None C ->
  placed LastOnly es [] None (parallel_sg g m C).
Proof.
  intro covariance.
  assert (placed_entries : all_entries LastOnly es [] None (entries (parallel_sg g m C))).
  { induction m as [|k IH]; [apply more_entries; constructor; exact I|].
    rewrite absolute_parallel_entries_step.
    destruct (absolute_parallel_fields g k C) as [later [shape [width plain]]].
    rewrite shape in IH |- *.
    destruct (absolute_parallel_first_base g k C) as [first_maps first_base].
    destruct (absolute_parallel_second_base g k C) as [second_maps second_base].
    apply more_entries.
    - apply more_entries; [exact IH|].
      apply (LastCommaCovariance.field_over_last_carrier es None later _ C); try assumption.
      + rewrite first_base,total_entry_size_app,width. cbn [total entry_size].
        now replace (2*k+(1+0)) with (1+2*k) by lia.
      + apply covariance_after_prefix. exact covariance.
    - set (prefix := field (absolute_parallel_first_ty g k C) [Some 1] :: later).
      change (entry_ok LastOnly es [] None (prefix ++ [carrier])
        (field (absolute_parallel_second_ty g k C) [Some 1])).
      apply (LastCommaCovariance.field_over_last_carrier es None prefix _ C); try assumption.
      + now constructor.
      + rewrite second_base,total_entry_size_app. cbn [prefix total entry_size].
        rewrite width. now replace (1+2*k+(1+0)) with (2+2*k) by lia.
      + apply covariance_after_prefix. exact covariance. }
  apply placed_sg; [exact placed_entries| |].
  - destruct (absolute_parallel_fields g m C) as [later [-> [_ plain]]].
    apply Forall_app. split; [|repeat constructor].
    eapply Forall_impl; [|exact plain]. intros e shape. now destruct e.
  - destruct (absolute_parallel_fields g m C) as [later [-> [_ plain]]].
    now apply LastCommaCovariance.closed_plain_fields.
Qed.

Theorem absolute_parallel_covariant es g m C :
  cov es [] None C ->
  cov es [] None (absolute_parallel_apex g m C).
Proof.
  intro covariance. unfold absolute_parallel_apex.
  pose proof (absolute_parallel_placed es g m C covariance) as placed_apex.
  destruct (absolute_parallel_fields g m C) as [later [shape [width plain]]].
  apply cov_form with (m := LastOnly) (b := None); try assumption.
  - unfold sg_size. rewrite shape,total_entry_size_app. cbn [total entry_size].
    replace (total entry_size later + (1+0) - 1 - 0) with (total entry_size later) by lia.
    exact (carrier_at_prefix later []).
  - unfold sg_size. rewrite shape,total_entry_size_app. cbn [total entry_size]. lia.
  - reflexivity.
  - now left.
Qed.

Lemma absolute_cell_placed es g k C :
  cov es [] None C ->
  placed LastOnly es [] None (cell_sg g k C).
Proof.
  intro covariance.
  pose proof (absolute_parallel_placed es g (S k) C covariance) as placed.
  inversion placed as [????? all full closed].
  rewrite absolute_parallel_entries_step in all,full.
  apply placed_sg; rewrite absolute_cell_entries.
  - inversion all; assumption.
  - exact (Forall_inv_tail full).
  - destruct (absolute_parallel_fields g k C) as [later [shape [_ plain]]].
    rewrite shape.
    apply (LastCommaCovariance.closed_plain_fields
      (field (absolute_parallel_first_ty g k C) [Some 1] :: later)).
    now constructor.
Qed.

Lemma positive_cell_object_covariant es g k C :
  cov es [] None C -> cov es [] None (cell_object g (S k) C).
Proof.
  intro covariance. cbn [cell_object].
  pose proof (absolute_cell_placed es g (S k) C covariance) as placement.
  destruct (absolute_parallel_fields g (S k) C) as [later [shape [width plain]]].
  apply cov_form with (m := LastOnly) (b := None); try assumption.
  - unfold sg_size. rewrite absolute_cell_entries,shape.
    change (carrier_at ((field (absolute_parallel_first_ty g (S k) C) [Some 1] :: later) ++
      [carrier]) (total entry_size ((field (absolute_parallel_first_ty g (S k) C) [Some 1] :: later) ++
      [carrier]) - 1 - 0)).
    rewrite total_entry_size_app. cbn [total entry_size].
    replace (1 + total entry_size later + (1 + 0) - 1 - 0)
      with (S (total entry_size later)) by lia.
    exact (carrier_at_prefix (field (absolute_parallel_first_ty g (S k) C) [Some 1] :: later) []).
  - unfold sg_size. rewrite absolute_cell_entries. cbn [total entry_size]. lia.
  - reflexivity.
  - now left.
Qed.
