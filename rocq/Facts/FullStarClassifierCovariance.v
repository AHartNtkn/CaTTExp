(* Relative placement of the arrow classifier of a carrier with El (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import FullStarClassifierPlacement FullStarSourceRecords LastCommaCovariance
  RelativeElAtCut RelativePlaceLookup RelativePlacementTransport SourceMap StructuredRowTargets StructuredSecondTargets.
Import ListNotations.

Local Lemma el_carrier_bound es i F :
  el_of es i = Some F -> carrier_at es i.
Proof.
  unfold el_of. rewrite <- SourceMap.is_carrier_iff.
  unfold is_carrier.
  destruct (locate es i) as [[[[later e] earlier] j]|]; [|discriminate].
  change (RelativePlaceLookup.entry_el i later e = Some F -> (match e with carrier => true | _ => false end) = true).
  destruct e; try reflexivity;
    rewrite RelativePlaceLookup.noncarrier_has_no_el by discriminate; discriminate.
Qed.

Theorem full_star_classifier_covariant es i v s G :
  el_of es i = Some (Fam v s G) ->
  length G = fib_size ->
  cov es [] None (gen (full_star_arrows (var i) (Fam v s G)) 0).
Proof.
  intros lookup width.
  set (X := var i).
  set (F := Fam v s G).
  set (L := [canonical_second X;canonical_first X;carrier]).
  set (a := fun j => pulled (var 2) (var j) (wk 3 X) (wk_fam 3 F)).
  assert (X_place : cov es [] None X).
  { apply cov_carrier. exact (StructuredSecondTargets.el_lookup_carrier_is_place _ _ _ lookup). }
  pose proof (el_of_shifted_present L es i F lookup) as inner_lookup.
  assert (family : family_ok (L ++ es) [] None (wk 3 X) (wk_fam 3 F)).
  { apply family_el. now rewrite app_nil_r. }
  assert (pulled_term : forall j, star_term (L ++ es) [] None (a j)).
  { intro j. apply pulled_ok. exact family. }
  assert (pulled_total : forall j, cov (L ++ es) [] None (val_total (a j))).
  { intro j. change (cov (L ++ es) [] None
      (pull (fam_total (wk_fam 3 F)) (var 2) (wk 3 X) (fam_map (wk_fam 3 F)) (var j))).
    assert (total_place : cov (L ++ es) [] None (fam_total (wk_fam 3 F))).
    { destruct (el_lookup_total_is_place _ _ _ inner_lookup) as (k & total & located).
      change (fam_total (wk_fam 3 F) = var k) in total. rewrite total.
      now apply cov_carrier. }
    assert (inner_source : cov (L ++ es) [] None (var 2)).
    { apply cov_carrier, carrier_is_place.
      exact (carrier_at_prefix [canonical_second X;canonical_first X] es). }
    assert (inner_target : cov (L ++ es) [] None (wk 3 X)).
    { exact (covariance_after_prefix L es X X_place). }
    apply covariance_of_pull.
    - exact (covariance_after_prefix [carrier] _ _ total_place).
    - exact (covariance_after_prefix [canonical_first (fam_total (wk_fam 3 F));carrier] _ _ inner_source).
    - exact (covariance_after_prefix [canonical_second (var 2);canonical_first (fam_total (wk_fam 3 F));carrier]
        _ _ inner_target). }
  change (cov es [] None (gen (Sg Last (star_cell To (a 1) (a 0) (Some 3) [] :: L)) 0)).
  apply LastCommaCovariance.covariance_of_last_star_pair_fields; try reflexivity.
  - exact (covariance_after_prefix [carrier] es X X_place).
  - exact (covariance_after_prefix [canonical_first X;carrier] es X X_place).
  - exact (pulled_term 1).
  - exact (pulled_term 0).
  - unfold star_ends. destruct (star_sign (a 1) (a 0)); apply pulled_total.
  - exact (full_star_classifier_placed X v s G width).
Qed.

Lemma full_star_arrow_field_placed m es i v s G :
  m <> LastOnly -> closed es ->
  el_of es i = Some (Fam v s G) ->
  length G = fib_size ->
  let H := gen (full_star_arrows (var i) (Fam v s G)) in
  let A := cell To (gap_at s) (maps [H 0] (var i)) (H 1) (H 2) in
  entry_ok m [] [] None es (record es (field A [])).
Proof.
  intros mode closed_es lookup width H A.
  apply (full_star_based_field_placed m es A (H 0) i); try reflexivity.
  - exact mode.
  - exact closed_es.
  - exact (el_carrier_bound es i (Fam v s G) lookup).
  - exact (full_star_classifier_covariant es i v s G lookup width).
Qed.
