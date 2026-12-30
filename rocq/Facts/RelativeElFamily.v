(* An observed total preserves the actual family across a split companion. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientFamilies RelativeElAtCut RelativePlaceLookup RelativePlacementFrame RelativePlacementViews.
From CaTTExp.Facts Require Import RelativePlacementSupport.
Import ListNotations.

Local Lemma replacement_el_observed_total before removed pad after i F f :
  (forall j, f j = replacement_sub before removed pad j) ->
  detached_prefix before ->
  el_of (before ++ removed ++ after) i = Some F -> observed_term f (fam_total F) ->
  exists j, f i = var j /\
    el_of (replaced_view before removed pad after) j = Some (sub_fam f F).
Proof.
  intros agree safe found observed.
  destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ found) as (v & s & k & family & _).
  assert (total_eq : fam_total F = var (k+(fib_size-1))).
  { now rewrite family, RelativeElAtCut.el_total_of_indexed_data. }
  rewrite total_eq in observed. apply observed_var_retained in observed as [j observed].
  rewrite agree in observed.
  destruct (replacement_el_at_a_surviving_total before removed pad after i F (k+(fib_size-1))
    safe found total_eq (ex_intro _ j observed)) as (a & moved & image).
  exists a. split; [now rewrite agree|].
  rewrite image. f_equal. symmetry. now apply RelativePlacementViews.sub_fam_agree.
Qed.

Theorem placement_replacement_el_at_observed_total removed pad f vis hid bz vis' hid' bz' i F :
  placement_replacement removed pad f vis hid bz vis' hid' bz' ->
  el_of (vis ++ hid) i = Some F -> observed_term f (fam_total F) ->
  exists j, f i = var j /\ el_of (vis' ++ hid') j = Some (sub_fam f F).
Proof.
  destruct 1 as [before after hid bz f safe eqf|before after vis bz f safe eqf].
  - unfold replaced_view. rewrite <- !app_assoc.
    exact (replacement_el_observed_total before removed pad (after ++ hid) i F f eqf safe).
  - rewrite app_assoc, <- replaced_view_under.
    assert (agree : forall j, f j = replacement_sub (vis ++ before) removed pad j).
    { intro j. now rewrite replacement_sub_under. }
    exact (replacement_el_observed_total (vis ++ before) removed pad after i F f agree safe).
Qed.
