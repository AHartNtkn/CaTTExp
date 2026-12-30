(* A discarded El block becomes a fully ambient family. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFamilies PlacesAmbientSyntax RelativePlaceLookup RelativePlacementFrame
  RelativePlacementViews SourceSubstitution.
Import ListNotations.

Local Lemma removed_el_data before removed after i F :
  detached_prefix before -> total entry_size before <= i ->
  i < total entry_size before + total entry_size removed ->
  el_of (before ++ removed ++ after) i = Some F ->
  exists v s k, F = Fam v s (vs (total entry_size before + k) fib_size) /\
    k + fib_size <= i - total entry_size before.
Proof.
  intros detached past within found.
  set (b := total entry_size before) in *.
  replace i with (total entry_size before + (i - b)) in found by (unfold b; lia).
  rewrite el_of_at_detached_suffix in found by exact detached.
  rewrite el_of_before_suffix in found by lia.
  destruct (el_of removed (i - b)) as [K|] eqn:local; [|discriminate].
  cbn [option_map] in found. injection found as <-.
  destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ local) as (v & s & k & -> & size & _).
  rewrite RelativePlaceLookup.wk_fam_variables.
  now exists v, s, k.
Qed.

Local Lemma family_el_at_replacement before removed pad after vis' hid' bz' f i F :
  detached_prefix before -> el_lookup_neutral removed -> detached_prefix pad ->
  (forall j, f j = replacement_sub before removed pad j) ->
  vis' ++ hid' = replaced_view before removed pad after ->
  el_of (before ++ removed ++ after) i = Some F ->
  family_ok vis' hid' bz' (f i) (sub_fam f F).
Proof.
  intros safe band_safe pad_safe agree replaced found.
  assert (kept : (i < total entry_size before \/
    total entry_size before + total entry_size removed <= i) ->
    family_ok vis' hid' bz' (f i) (sub_fam f F)).
  {
    intro retained.
    destruct (replacement_preserves_el_at_retained_index before removed pad after i F
      safe band_safe pad_safe retained found) as (j & moved & family).
    rewrite agree, moved. apply family_el. rewrite replaced, family.
    f_equal. now apply RelativePlacementViews.sub_fam_agree.
  }
  destruct (Nat.lt_ge_cases i (total entry_size before)) as [local|past]; [now apply kept; left|].
  destruct (Nat.lt_ge_cases i (total entry_size before + total entry_size removed)) as [inside|older];
    [|now apply kept; right].
  destruct (removed_el_data before removed after i F safe past inside found) as (v & s & k & -> & index).
  assert (erased : forall j, total entry_size before <= j ->
    j < total entry_size before + total entry_size removed -> f j = top).
  {
    intros j first last. rewrite agree.
    replace j with (total entry_size before + (j - total entry_size before)) by lia.
    now rewrite replacement_sub_in_band by lia.
  }
  assert (top_ambient : over_ctx (total entry_size (vis' ++ hid')) top).
  { now exists top. }
  rewrite erased by assumption.
  change (family_ok vis' hid' bz' top
    (Fam v s (sub_args f (vs (total entry_size before + k) fib_size)))).
  apply family_over; [exact top_ambient| |].
  - change (Forall (over_ctx (total entry_size (vis' ++ hid')))
      (map f (seq (total entry_size before + k) fib_size))).
    apply Forall_map, Forall_forall. intros j member. apply in_seq in member.
    now rewrite erased by lia.
  - unfold sub_args, vs. now rewrite !length_map, length_seq.
Qed.

Theorem placement_replacement_family_el removed pad f vis hid bz vis' hid' bz' i F :
  el_lookup_neutral removed -> detached_prefix pad ->
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  el_of (vis ++ hid) i = Some F ->
  family_ok vis' hid' bz' (f i) (sub_fam f F).
Proof.
  intros band_safe pad_safe. destruct 1 as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - rewrite <- !app_assoc.
    apply (family_el_at_replacement before removed pad (after ++ hid));
      [exact safe|exact band_safe|exact pad_safe|exact eqf|].
    unfold replaced_view. now rewrite <- !app_assoc.
  - rewrite app_assoc.
    assert (agree : forall j, f j = replacement_sub (vis ++ before) removed pad j).
    { intro j. now rewrite replacement_sub_under. }
    apply (family_el_at_replacement (vis ++ before) removed pad after);
      [exact safe|exact band_safe|exact pad_safe|exact agree|].
    now rewrite replaced_view_under.
Qed.

Local Lemma placed_fibration_origin vis hid bz N v s G :
  family_ok vis hid bz N (Fam v s G) ->
  (exists j, N = var j /\ el_of (vis ++ hid) j = Some (Fam v s G)) \/
  (over_ctx (total entry_size (vis ++ hid)) N /\
    Forall (over_ctx (total entry_size (vis ++ hid))) G /\ length G = fib_size).
Proof.
  inversion 1; subst.
  - now right.
  - left. now eexists.
Qed.

Theorem placement_replacement_el_origin removed pad f vis hid bz vis' hid' bz' i F :
  el_lookup_neutral removed -> detached_prefix pad ->
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  el_of (vis ++ hid) i = Some F ->
  (exists j, f i = var j /\ el_of (vis' ++ hid') j = Some (sub_fam f F)) \/
  (over_ctx (total entry_size (vis' ++ hid')) (f i) /\
   over_ctx (total entry_size (vis' ++ hid')) (sub f (fam_total F)) /\
   over_ctx (total entry_size (vis' ++ hid')) (sub f (fam_map F))).
Proof.
  intros detached padding replacement original.
  pose proof (placement_replacement_family_el removed pad _ _ _ _ _ _ _ _ _
    detached padding replacement original) as image.
  pose proof (el_of_fibration_width _ _ _ original (var i)) as widths.
  destruct (value_projections_substitution f (itself (var i) F) widths) as [total_eq map_eq].
  change (fam_total (sub_fam f F) = sub f (fam_total F)) in total_eq.
  change (fam_map (sub_fam f F) = sub f (fam_map F)) in map_eq.
  rewrite <- total_eq, <- map_eq.
  destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ original) as (v & s & k & -> & _).
  change (family_ok vis' hid' bz' (f i) (Fam v s (sub_args f (vs k fib_size)))) in image.
  destruct (placed_fibration_origin _ _ _ _ _ _ _ image) as [retained | (fixed & terms & length)].
  - now left.
  - right. split; [exact fixed|]. split.
    all: cbn [fam_total fam_map]; unfold part_of;
      apply (Logic.proj1 (Forall_forall _ _) terms); apply nth_In; unfold fib_size in *; lia.
Qed.
