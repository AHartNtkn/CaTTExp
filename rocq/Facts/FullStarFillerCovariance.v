(* Relative placement of the filler source at the carrier's El (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import Def19FamilyBoundaryShape FullStarClassifierCovariance FullStarFillerClassifierFormation FullStarFillerPrefix
  FullStarFillers LastCommaCovariance RelativeElAtCut RelativePlacementTransport SourceSubstitution StructuredRowTargets TransportFamilyRestriction.
Import ListNotations.

Theorem full_star_filler_covariant es i v s G :
  el_of es i = Some (Fam v s G) -> length G = fib_size ->
  cov es [] None (gen (full_star_fillers v s (var i) G) 0).
Proof.
  intros lookup width.
  set (X := var i).
  set (F := Fam v s G).
  set (Q := full_star_fillers v s X G).
  set (D := full_star_filler_prefix X v s G).
  set (F' := Fam v s (map (wk 3) G)).
  pose proof (full_star_classifier_covariant es i v s G lookup width) as H_place.
  pose proof (FullStarClassifierCovariance.el_carrier_bound es i F lookup) as bound_carrier.
  assert (X_place : cov es [] None X) by (apply cov_carrier, carrier_is_place; exact bound_carrier).
  assert (prefix : all_entries LastOnly es [] None D).
  { exact (full_star_filler_prefix_relative es X v s G X_place H_place). }
  pose proof (el_of_shifted_present D es i F lookup) as shifted.
  change (el_of (D ++ es) (3+i) = Some F') in shifted.
  assert (local_family : family_ok (D ++ es) [] None (wk 3 X) F').
  { apply family_el. now rewrite app_nil_r. }
  assert (local_carrier : carrier_at D 2).
  { exact (carrier_at_prefix (firstn 2 D) []). }
  assert (local_source : cov (D ++ es) [] None (var 2)).
  { apply cov_carrier, carrier_is_place. exact (carrier_at_prefix (firstn 2 D) es). }
  assert (local_target : cov (D ++ es) [] None (wk 3 X)).
  { exact (covariance_after_prefix D es X X_place). }
  assert (local_total : cov (D ++ es) [] None (fam_total F')).
  { destruct (el_lookup_total_is_place _ _ _ shifted) as (j & -> & located). now apply cov_carrier. }
  assert (target : forall a, cov (D ++ es) [] None (val_total (pulled (var 2) a (wk 3 X) F'))).
  { intro a. change (cov (D ++ es) [] None (pull (fam_total F') (var 2) (wk 3 X) (fam_map F') a)).
    apply covariance_of_pull.
    - exact (covariance_after_prefix [carrier] _ _ local_total).
    - exact (covariance_after_prefix [canonical_first (fam_total F');carrier] _ _ local_source).
    - exact (covariance_after_prefix [canonical_second (var 2);canonical_first (fam_total F');carrier]
        _ _ local_target). }
  assert (shape : exists a b left right,
    entries Q = filler_boundary_entry v s (map (wk 3) G) (var 2) (wk 3 X) a b left right :: D).
  { unfold Q, full_star_fillers. cbv zeta. destruct v; cbv beta iota; repeat eexists; reflexivity. }
  destruct shape as (a & b & left & right & shape).
  set (e := filler_boundary_entry v s (map (wk 3) G) (var 2) (wk 3 X) a b left right) in *.
  apply cov_form with (m := LastOnly) (b := None).
  - rewrite shape. destruct v;
    exact (carrier_at_prefix (e :: firstn 2 D) []).
  - destruct v; change (0 < 5); lia.
  - destruct v; reflexivity.
  - now left.
  - apply placed_sg; rewrite shape.
    + apply more_entries; [exact prefix|].
      apply FullStarFillerClassifierFormation.filler_last_entry_relative; try assumption; try reflexivity.
      * apply no_base_lookups. unfold D, full_star_filler_prefix. repeat constructor.
      * exact (target a).
    + unfold e, D, filler_boundary_entry, full_star_filler_prefix. destruct v; repeat constructor.
    + unfold e, filler_boundary_entry. destruct v; exact I.
Qed.
