(* The filler source over the projected carrier and its original El (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import CarrierProjectionStep ConeSubstitution FullStarCoreBoundaries FullStarCoreProduct LastCommaCovariance
  RelativeElAtCut RelativePlaceLookup PlacesAmbientSyntax SourceSubstitution.
Import ListNotations.

Local Lemma full_star_core_carrier_sliced hid Z vis :
  sliced hid Z vis (full_star_core_carrier (core_at vis Z)).
Proof.
  unfold full_star_core_carrier. apply sliced_carrier; [constructor|].
  right. exists [Some 1].
  change (field (maps [var 0] (wk 1 (core_at vis Z))) [Some 1] =
    field (maps [var 0] (core_at ([carrier] ++ vis) Z)) [Some 1]).
  rewrite FullStarCoreProduct.core_at_after_prefix. reflexivity.
Qed.

Local Lemma full_star_core_arrows_shifted_projection pre hid Z vis i j v s G :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  el_of vis i = Some (Fam v s G) ->
  let H := gen (wk_sg (total entry_size pre)
    (full_star_core_arrows (core_at vis Z) (var i) (var j) (Fam v s G))) in
  lies_over hid Z (pre ++ vis) (H 0) (H 1).
Proof.
  intros position bound declaration lookup H.
  unfold H.
  rewrite full_star_core_classifier_weaken.
  rewrite <- (FullStarCoreProduct.core_at_after_prefix Z vis pre).
  set (n := total entry_size pre).
  change (wk n (var i)) with (var (n+i)).
  change (wk n (var j)) with (var (n+j)).
  change (wk_fam n (Fam v s G)) with (Fam v s (map (wk n) G)).
  apply full_star_core_arrows_lies_over.
  - lia.
  - now apply carrier_at_suffix.
  - now apply CarrierProjectionStep.carrier_declaration_after_prefix.
  - exact (el_of_shifted_present pre vis i (Fam v s G) lookup).
Qed.

Local Lemma full_star_core_filler_map_sliced hid Z vis i j v s G :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  el_of vis i = Some (Fam v s G) ->
  sliced hid Z vis (FullStarCoreBoundaries.full_star_core_filler_map (core_at vis Z) (var i) (var j) v s G).
Proof.
  intros position bound declaration lookup.
  set (C := core_at vis Z).
  set (P := full_star_core_carrier C).
  set (H := gen (full_star_core_arrows C (var i) (var j) (Fam v s G))).
  set (H' := gen (wk_sg 2 (full_star_core_arrows C (var i) (var j) (Fam v s G)))).
  assert (slice : sliced hid Z vis P) by apply full_star_core_carrier_sliced.
  assert (source : lies_over hid Z (P ++ vis) (var 1) (var 0)).
  { apply FullStarCoreProduct.source_of_sliced_carrier; [exact slice|].
    exact (carrier_at_prefix (firstn 1 P) []). }
  assert (target : lies_over hid Z (P ++ vis) (H' 0) (H' 1)).
  { exact (full_star_core_arrows_shifted_projection P hid Z vis i j v s G position bound declaration lookup). }
  change (sliced hid Z vis
    (field (eqm (var 2) (wk 1 (wk 2 C))
      (thenm (var 2) (wk 1 (H' 0)) (wk 1 (wk 2 C)) (var 0) (wk 1 (H' 1))) (var 1)) [Some 1]
     :: field (maps [var 1] (H' 0)) [Some 1] :: P)).
  assert (core_eq : wk 2 C = core_at (P ++ vis) Z) by
    (symmetry; exact (FullStarCoreProduct.core_at_after_prefix Z vis P)).
  rewrite core_eq.
  clearbody H'.
  exact (sliced_last hid Z vis P (maps [var 1] (H' 0)) [Some 1] [Some 1] [var 1]
    (H' 0) (var 0) (H' 1) (var 1) slice eq_refl (over_one _ _ _ _ _ source) target eq_refl).
Qed.

Theorem full_star_core_filler_prefix_sliced hid Z vis i j v s G :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  el_of vis i = Some (Fam v s G) ->
  sliced hid Z vis (full_star_core_filler_prefix (core_at vis Z) (var i) (var j) v s G).
Proof.
  intros position bound declaration lookup.
  set (P := FullStarCoreBoundaries.full_star_core_filler_map (core_at vis Z) (var i) (var j) v s G).
  pose proof (full_star_core_filler_map_sliced hid Z vis i j v s G position bound declaration lookup) as slice.
  fold P in slice.
  assert (source : lies_over hid Z (P ++ vis) (var 3) (var 2)).
  { apply FullStarCoreProduct.source_of_sliced_carrier; [exact slice|].
    exact (carrier_at_prefix (firstn 3 P) []). }
  destruct (CarrierProjectionStep.carrier_declaration_after_prefix Z P vis i declaration)
    as (k & T & offset & slot & declared).
  change (total entry_size P) with 4 in offset.
  assert (k_eq : k = 4+j) by lia. subst k.
  assert (target : lies_over hid Z (P ++ vis) (var (4+i)) (var (4+j))).
  { replace (4+i) with (S (4+j)) by lia. apply lies_carrier with (A := T); try assumption.
    replace (S (4+j)) with (total entry_size P+i) by (change (total entry_size P) with 4; lia).
    now apply carrier_at_suffix. }
  unfold full_star_core_filler_prefix. fold P. cbv zeta.
  replace (wk 4 (core_at vis Z)) with (core_at (P ++ vis) Z) by
    exact (FullStarCoreProduct.core_at_after_prefix Z vis P).
  change (wk 4 (var i)) with (var (4+i)).
  change (wk 4 (var j)) with (var (4+j)).
  set (H := gen (wk_sg 4 (full_star_core_arrows (core_at vis Z) (var i) (var j) (Fam v s G)))).
  set (a := thenm (var 3) (H 0) (var (4+i)) (var 1) (H 2)).
  set (b := thenm (var 3) (H 0) (var (4+i)) (var 1) (H 4)).
  clearbody H.
  apply sliced_last with (A := arrv Cocart s (var 3) (var (4+i)) a b)
    (Xs := [var 3]) (T := var (4+i)) (q := var 2) (q' := var (4+j)); try assumption; try reflexivity.
  - now apply over_one.
  - eexists _, _. reflexivity.
Qed.

Theorem full_star_core_fillers_sliced hid Z vis i j v s G :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  el_of vis i = Some (Fam v s G) ->
  sliced hid Z vis (entries (full_star_core_fillers (core_at vis Z) (var i) (var j) v s G)).
Proof.
  intros position bound declaration lookup.
  pose proof (full_star_core_filler_prefix_sliced hid Z vis i j v s G position bound declaration lookup) as slice.
  set (P := full_star_core_filler_prefix (core_at vis Z) (var i) (var j) v s G) in *.
  assert (source : lies_over hid Z (P ++ vis) (var 5) (var 4)).
  { apply FullStarCoreProduct.source_of_sliced_carrier; [exact slice|].
    exact (carrier_at_prefix (firstn 5 P) []). }
  pose proof (el_of_shifted_present P vis i (Fam v s G) lookup) as family.
  unfold full_star_core_fillers. fold P. cbv beta iota zeta.
  destruct (full_star_core_classifier_value _ _ _) as [g c].
  destruct v; apply sliced_cone with (q := var 4); try assumption;
    apply pulled_ok, family_el.
  all: rewrite (el_of_before_suffix (P ++ vis) hid (6+i))
    by (apply carrier_at_inside; now apply carrier_at_suffix).
  all: exact family.
Qed.
