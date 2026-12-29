(* The projection of a carrier in a slice is its own companion field. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientCarrierProjection PlacesAmbientFamilies PlacesAmbientFrame
  PlacesAmbientSlice PlacesAmbientSyntax ProjectionSubstitution.

Local Lemma el_total_is_not_carrier es i F j :
  el_of es i = Some F -> fam_total F = var j -> is_carrier es j = false.
Proof.
  unfold el_of, locate.
  destruct (locate_ [] es i) as [(((later, e), rs), p)|] eqn:located; [|discriminate].
  pose proof (PlacesAmbientFamilies.locate_width_before _ _ _ _ _ _ _ located) as width.
  destruct (ProjectionSubstitution.locate_decomposition _ _ _ _ _ _ _ located) as [layout part].
  destruct later as [|d later]; [discriminate|].
  destruct d as [|B|v s| | | | | | | |]; try discriminate.
  - destruct later as [|d later]; [discriminate|].
    destruct d as [| |v s| | | | | | | |]; try discriminate.
    destruct e; try discriminate.
    intros [= <-] total_is_var.
    cbn [total entry_size] in width, part. unfold fib_size in width.
    change (var (7 + (i - 1 - 8)) = var j) in total_is_var.
    injection total_is_var as index.
    assert (position : j = total entry_size (rev later) + 7).
    { rewrite ProjectionSubstitution.reversed_entry_width. lia. }
    cbn [rev] in layout. rewrite <- !app_assoc in layout. cbn [app] in layout.
    rewrite <- layout, position. unfold is_carrier, locate.
    rewrite ProjectionSubstitution.locate_after_prefix; [reflexivity|change (7 < 8); lia].
  - destruct e; try discriminate.
    intros [= <-] total_is_var.
    cbn [total entry_size] in width, part. unfold fib_size in width.
    change (var (7 + (i - 8)) = var j) in total_is_var.
    injection total_is_var as index.
    assert (position : j = total entry_size (rev later) + 7).
    { rewrite ProjectionSubstitution.reversed_entry_width. lia. }
    cbn [rev] in layout. rewrite <- app_assoc in layout. cbn [app] in layout.
    rewrite <- layout, position. unfold is_carrier, locate.
    rewrite ProjectionSubstitution.locate_after_prefix; [reflexivity|change (7 < 8); lia].
Qed.

Theorem carrier_projection_is_companion hid Z vis i q :
  is_carrier vis i = true ->
  lies_over hid Z vis (var i) q ->
  exists j, and (i = S j) (q = var j).
Proof.
  intros carrier valid. remember (var i) as S_ eqn:source in valid.
  destruct valid as
    [hid Z vis
    |hid Z vis j A found declared declaration
    |hid Z vis j F q family nested
    |hid Z vis w term base
    |hid Z vis flip S k q nested
    |hid Z vis P over slice
    |hid Z vis flip g N X P n x q nested side
    |hid Z vis flip N X F x M G r q nested fixed].
  - discriminate source.
  - exists j. split; congruence.
  - exfalso. assert (total_is_var : fam_total F = var i) by congruence.
    now rewrite (el_total_is_not_carrier _ _ _ _ family total_is_var) in carrier.
  - exfalso. destruct (val_total w) as [n| | | | | | | | |]; try discriminate.
    first [change (var (total entry_size vis + n) = var i) in source
          |change (var i = var (total entry_size vis + n)) in source].
    assert (index : i = total entry_size vis + n) by congruence.
    apply is_carrier_inside in carrier. lia.
  - now destruct flip.
  - discriminate source.
  - discriminate source.
  - discriminate source.
Qed.

Theorem aligned_field_local_carrier_projection f hid Z vis es i q :
  PlacesAmbientSlice.slice_prefix_after f hid Z vis es ->
  is_carrier es i = true ->
  lies_over hid Z (es ++ vis) (var i) q ->
  lies_over (place_hidden f hid) (PlacesAmbientSlice.slice_base f hid Z)
    (place_entries f vis hid es ++ place_visible f vis hid)
    (sub (place_entry_sub f vis hid es) (var i)) (sub (place_entry_sub f vis hid es) q).
Proof.
  intros prefix carrier old_projection.
  pose proof (is_carrier_inside _ _ carrier) as inside.
  assert (all_carrier : is_carrier (es ++ vis) i = true).
  { rewrite PlacesAmbientCarrierProjection.is_carrier_app_inside by exact inside. exact carrier. }
  destruct (carrier_projection_is_companion _ _ _ _ _ all_carrier old_projection) as (j & -> & ->).
  rewrite !place_entry_sub_var by lia.
  assert (new_carrier : is_carrier (place_entries f vis hid es) (S j) = true).
  { unfold place_entries. now rewrite is_carrier_substituted_entries. }
  destruct (sliced_carrier_declaration _ _ _ _ prefix _ new_carrier) as (p & A & same & lookup & declaration).
  injection same as index. subst p.
  apply lies_carrier with (A := A); [|exact lookup|exact declaration].
  rewrite PlacesAmbientCarrierProjection.is_carrier_app_inside; [exact new_carrier|].
  now apply is_carrier_inside.
Qed.
