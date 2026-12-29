(* The field comparison fixes its projection, while the cone only needs
   a witness. Last fields use the carrier-dependent input of list_over. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import DiskProjectionSubstitution PlacesAmbientCarrierWitness
  PlacesAmbientConeProjection PlacesAmbientFrame PlacesAmbientOrdinaryComma PlacesAmbientPlacement
  PlacesAmbientSlice PlacesAmbientSourceAlignment PlacesAmbientSyntax SliceProjectionSteps.

Lemma last_field_sources_from_actual_carrier f hid Z vis es A r Xs T q :
  entry_ok LastOnly vis hid (Some Z) es (field A r) -> base_type A = (Xs, T) ->
  list_over hid Z (es ++ vis) Xs q ->
  (forall S_ p, from_carrier vis hid (Some Z) es S_ -> lies_over hid Z (es ++ vis) S_ p ->
    substituted_lies_over f hid Z (es ++ vis) S_ p) ->
  substituted_list_over f hid Z (es ++ vis) Xs q.
Proof.
  intros field base sources transport.
  destruct (last_field_projection_uses_carrier_source _ _ _ _ _ _ _ _ _ field base sources)
    as (S_ & p & from & original & [(-> & ->)|(flip & k & -> & ->)]).
  - unfold substituted_list_over. cbn [sub_args map].
    exact (over_one _ _ _ _ _ (transport S_ p from original)).
  - unfold substituted_list_over. rewrite on_disk_substitution, list_proj_substitution, place_projection_core.
    exact (over_disk _ _ _ flip _ k _ (transport S_ p from original)).
Qed.

Theorem aligned_last_field_sources_from_ordinary_core_side f hid Z vis es A r Xs T q :
  slice_prefix_after f hid Z vis es ->
  entry_ok LastOnly vis hid (Some Z) es (field A r) -> base_type A = (Xs, T) ->
  list_over hid Z (es ++ vis) Xs q ->
  (forall flip g i N C n x p,
    is_carrier es i = true -> fixed (es ++ vis) hid (Some Z) N ->
    fixed_map (es ++ vis) hid (Some Z) N C n ->
    lies_over hid Z (es ++ vis) (gen (comma_ob_sg flip g N (var i) C n x) 0) p ->
    C = core_at (es ++ vis) Z -> lies_over hid Z (es ++ vis) N n ->
    substituted_lies_over f hid Z (es ++ vis) N n) ->
  substituted_list_over f hid Z (es ++ vis) Xs q.
Proof.
  intros prefix field base sources transport.
  apply (last_field_sources_from_actual_carrier f hid Z vis es A r Xs T q field base sources).
  intros S_ p origin original. remember (Some Z) as bz eqn:has_base in origin.
  destruct origin as
    [vis hid bz es i carrier
    |vis hid bz es i N C n x flip g carrier gap fixed_N fixed_C fixed_n
    |vis hid bz es i N F x M G flip record carrier same fixed_N family_N family_M]; subst bz.
  - exact (substituted_local_carrier_projection f hid Z vis es i p prefix carrier original).
  - exact (aligned_ordinary_carrier_comma_projection f hid Z vis es flip g i N C n x p prefix carrier original
      (transport flip g i N C n x p carrier fixed_N fixed_n original)).
  - exact (aligned_star_carrier_comma_projection f hid Z vis es flip i N F x M G record p prefix carrier original).
Qed.

Lemma aligned_carrier_source_has_projection f hid Z vis es S_ p :
  slice_prefix_after f hid Z vis es ->
  from_carrier vis hid (Some Z) es S_ -> lies_over hid Z (es ++ vis) S_ p ->
  from_carrier (place_visible f vis hid) (place_hidden f hid) (Some (slice_base f hid Z))
    (place_entries f vis hid es) (sub (place_entry_sub f vis hid es) S_) ->
  projection_after f hid Z (es ++ vis) S_.
Proof.
  intros prefix from original new_from. remember (Some Z) as bz eqn:has_base in from.
  destruct from as
    [vis hid bz es i carrier
    |vis hid bz es i N C n x flip g carrier gap fixed_N fixed_C fixed_n
    |vis hid bz es i N F x M G flip record carrier same fixed_N family_N family_M]; subst bz.
  - exists (sub (place_entry_sub f vis hid es) p).
    exact (substituted_local_carrier_projection f hid Z vis es i p prefix carrier original).
  - eapply ordinary_carrier_comma_projection_after; [exact prefix|exact carrier|exact original|].
    intros is_core. subst C.
    rewrite comma_gen_substitution, place_entry_sub_var, place_core_at in new_from
      by now apply is_carrier_inside.
    eapply ordinary_from_carrier_fixed_map; [|exact new_from].
    unfold place_entries. now rewrite is_carrier_substituted_entries.
  - exists (sub (place_entry_sub f vis hid es) p).
    exact (aligned_star_carrier_comma_projection f hid Z vis es flip i N F x M G record p prefix carrier original).
Qed.

Theorem aligned_fixed_field_sources_complete : aligned_fixed_field_sources_transport.
Proof.
  intros f m hid Z vis es A r Xs T q directional prefix prefix' entries entries' field field' base fixed sources.
  assert (last : m = LastOnly) by exact (fixed_slice_field_is_last _ _ _ _ _ _ _ _ _ directional field base fixed).
  subst m.
  destruct (last_field_projection_uses_carrier_source _ _ _ _ _ _ _ _ _ field base sources)
    as (S_ & p & from & projection & shape).
  set (s := place_entry_sub f vis hid es).
  assert (map_type : of_maps A) by (now inversion field).
  assert (base' : base_type (sub_ty s A) = (sub_args s Xs, sub s T)).
  { now rewrite base_type_substitution, base. }
  assert (shape' : sub_args s Xs = [sub s S_] \/
    exists flip k, sub_args s Xs = on_disk flip (sub s S_) k).
  { destruct shape as [(-> & _)|(flip & k & -> & _)]; [now left|].
    right. exists flip, k. apply on_disk_substitution. }
  change (entry_ok LastOnly (place_visible f vis hid) (place_hidden f hid) (Some (slice_base f hid Z))
    (place_entries f vis hid es) (Syntax.field (sub_ty s A) r)) in field'.
  pose proof (last_field_carrier_input _ _ _ _ _ _ _ _ _ field' base' shape') as from'.
  destruct (aligned_carrier_source_has_projection f hid Z vis es S_ p prefix' from projection from')
    as (projection' & projected).
  rewrite place_visible_app in projected.
  destruct shape' as [->|(flip & k & ->)].
  - exists projection'. now apply over_one.
  - set (scope := place_entries f vis hid es ++ place_visible f vis hid).
    exists (list_proj flip (sub s S_) k (core_at scope (slice_base f hid Z)) projection').
    exact (over_disk _ _ _ flip _ k _ projected).
Qed.

Theorem aligned_slice_ambient_from_fields :
  aligned_displayed_field_sources_transport -> aligned_equality_field_targets_transport ->
  aligned_slice_ambient_transport.
Proof.
  intros sources targets.
  exact (aligned_slice_ambient_transport_from_projections (conj sources (conj aligned_fixed_field_sources_complete targets))
    aligned_field_local_carrier_projection aligned_cone_projection_complete).
Qed.
