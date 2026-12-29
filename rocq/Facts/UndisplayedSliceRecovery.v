(* Actual selected witnesses at last entries whose projections are omitted. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import RecursiveSliceWitnesses.
From CaTTExp.Facts Require Import Presupposition SignatureProjectionTyping SliceProjectionSelection.
From CaTTExp.Facts Require Import SliceWitnesses TypedSliceConeProjection TypedSliceProjectionSources.

Local Lemma from_carrier_uses_an_entry vis hid bz es S_ :
  from_carrier vis hid bz es S_ -> exists i, carrier_at es i.
Proof. destruct 1; now exists i. Qed.

Theorem select_undisplayed_last_field source Σ Γ vis hid Z es A r q :
  let visible := es ++ vis in let Δ := sg_ctx visible ++ Γ in
  let select := select_carrier_source_projection source hid Z visible in
  definitions_ok Σ ->
  sliced hid Z vis es ->
  entry_ok LastOnly vis hid (Some Z) es (field A r) ->
  list_over hid Z visible (fst (base_type A)) q ->
  derivable Σ (j_ctx (sg_ctx (field A r :: visible) ++ Γ)) ->
  projection_test_sound source ->
  (forall U, In U (fst (base_type A)) -> carrier_source_demands source hid Z vis es U) ->
  exists p, select_list_projection select Z visible (fst (base_type A)) = Some p /\
    list_over hid Z visible (fst (base_type A)) p /\
    derivable Σ (j_tm Δ p (maps (fst (base_type A)) (core_at visible Z))).
Proof.
  intros visible Δ select checked slice placed over formed sound complete.
  destruct (last_field_slice_uses_carrier_source vis hid Z es A r q placed over)
    as (S_ & original & from & original_over & shape).
  assert (member : In S_ (fst (base_type A))).
  { destruct shape as [(one & _)|(flip & k & disk & _)].
    - rewrite one. now left.
    - rewrite disk. destruct flip; simpl; auto. }
  destruct (select_carrier_source_projection_complete source hid Z vis es S_ original from
    original_over (complete S_ member)) as (p & selected).
  assert (found : exists choice, select_list_projection select Z visible (fst (base_type A)) = Some choice).
  { destruct shape as [(one & _)|(flip & k & disk & _)].
    - exists p. now rewrite one.
    - rewrite disk. exact (select_list_projection_with_disk_complete select Z visible flip S_ k p selected). }
  destruct found as (choice & recovered).
  exists choice. split; [exact recovered|]. split.
  - eapply select_list_projection_sound; [|exact recovered].
    intros U projection accepts.
    exact (select_carrier_source_projection_sound source hid Z visible U projection sound accepts).
  - assert (maps_found : of_maps A) by now inversion placed.
    pose proof (displayed_field_objects_typed Σ Γ visible A r maps_found formed) as objects.
    destruct (from_carrier_uses_an_entry _ _ _ _ _ from) as (i & carrier).
    assert (prefix_formed : derivable Σ (j_ctx Δ)).
    { exact (context_suffix Σ [A] Δ formed). }
    eapply select_list_projection_typed.
    + exact checked.
    + intros U projection selected_U object_typed.
      eapply select_carrier_source_projection_typed; [exact object_typed| |exact selected_U].
      exact (sliced_core_typed Σ Γ hid Z vis es i checked slice carrier prefix_formed).
    + exact (sliced_core_typed Σ Γ hid Z vis es i checked slice carrier prefix_formed).
    + exact (Forall_inv_tail objects).
    + exact recovered.
Qed.

Theorem select_undisplayed_last_cone source Σ Γ vis hid Z es k F G r bs q :
  let visible := es ++ vis in let Δ := sg_ctx visible ++ Γ in
  definitions_ok Σ ->
  sliced hid Z vis es ->
  entry_ok LastOnly vis hid (Some Z) es (star_cell k F G r bs) ->
  lies_over hid Z visible (val_source F) q ->
  derivable Σ (j_ctx (sg_ctx (star_cell k F G r bs :: visible) ++ Γ)) ->
  projection_test_sound source ->
  carrier_source_demands source hid Z vis es (val_source F) ->
  exists p, select_carrier_source_projection source hid Z visible (val_source F) = Some p /\
    lies_over hid Z visible (val_source F) p /\
    derivable Σ (j_tm Δ p (maps [val_source F] (core_at visible Z))).
Proof.
  intros visible Δ checked slice placed over formed sound complete.
  assert (from : from_carrier vis hid (Some Z) es (val_source F)).
  { inversion placed; subst.
    match goal with
    | last : LastOnly = LastOnly -> from_carrier _ _ _ _ _ |- _ => exact (last eq_refl)
    end. }
  destruct (select_carrier_source_projection_complete source hid Z vis es (val_source F) q from over complete)
    as (p & selected).
  exists p. split; [exact selected|]. split.
  - exact (select_carrier_source_projection_sound _ _ _ _ _ _ sound selected).
  - pose proof (TypedSliceConeProjection.typed_last_cone_apex Σ Γ vis hid Z es k F G r bs
      checked placed formed) as apex.
    destruct (from_carrier_uses_an_entry _ _ _ _ _ from) as (i & carrier).
    apply (select_carrier_source_projection_typed source Σ Γ hid Z visible _ _ apex);
      [|exact selected].
    exact (sliced_core_typed Σ Γ hid Z vis es i checked slice carrier (term_context _ _ _ _ apex)).
Qed.
