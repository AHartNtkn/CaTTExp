(* The filler source over the projected carrier and its original El (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import CarrierProjectionStep ConeSubstitution FullStarCoreBoundaries FullStarCoreChosenArrowPlacement FullStarCoreProduct LastCommaCovariance
  RelativePlacementTransport
  Def19FamilyBoundaryShape RelativeElAtCut RelativePlaceLookup PlacesAmbientSyntax SourceSubstitution.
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

Local Lemma full_star_core_carrier_placed vis hid bz C :
  (forall pre, cov (pre ++ vis) hid bz (wk (total entry_size pre) C)) ->
  all_entries LastOnly vis hid bz (full_star_core_carrier C).
Proof.
  intro base. unfold full_star_core_carrier.
  apply more_entries; [repeat constructor|].
  apply (LastCommaCovariance.field_over_last_carrier vis bz [] (maps [var 0] (wk 1 C)) C);
    try solve [constructor|exact I|reflexivity].
  apply (base [carrier]).
Qed.

Local Lemma full_star_core_filler_map_placed vis hid bz C X p v s G :
  (forall pre, cov (pre ++ vis) hid bz (wk (total entry_size pre) C)) ->
  (forall pre, cov (pre ++ vis) hid bz
    (wk (total entry_size pre) (gen (full_star_core_arrows C X p (Fam v s G)) 0))) ->
  all_entries LastOnly vis hid bz (FullStarCoreBoundaries.full_star_core_filler_map C X p v s G).
Proof.
  intros base H_place.
  unfold FullStarCoreBoundaries.full_star_core_filler_map.
  change (all_entries LastOnly vis hid bz
    (full_star_core_leg C (gen (full_star_core_arrows C X p (Fam v s G)) 0)
      (gen (full_star_core_arrows C X p (Fam v s G)) 1) 0
      ([field (maps [var 0] (wk 1 C)) [Some 1]] ++ [carrier]))).
  apply FullStarCoreProduct.full_star_core_leg_placed; try assumption; try reflexivity.
  - repeat constructor.
  - now apply full_star_core_carrier_placed.
Qed.

Local Lemma full_star_core_filler_prefix_placed vis hid bz C X p v s G :
  (forall pre, cov (pre ++ vis) hid bz (wk (total entry_size pre) C)) ->
  (forall pre, cov (pre ++ vis) hid bz (wk (total entry_size pre) X)) ->
  (forall pre, cov (pre ++ vis) hid bz
    (wk (total entry_size pre) (gen (full_star_core_arrows C X p (Fam v s G)) 0))) ->
  placed LastOnly vis hid bz (Sg Last (full_star_core_filler_prefix C X p v s G)).
Proof.
  intros base carrier_target H_place.
  set (P := FullStarCoreBoundaries.full_star_core_filler_map C X p v s G).
  set (H := gen (wk_sg 4 (full_star_core_arrows C X p (Fam v s G)))).
  set (ha := thenm (var 3) (H 0) (wk 4 X) (var 1) (H 2)).
  set (hb := thenm (var 3) (H 0) (wk 4 X) (var 1) (H 4)).
  set (A := arrv Cocart s (var 3) (wk 4 X) ha hb).
  assert (map_placed : all_entries LastOnly vis hid bz P)
    by (unfold P; now apply full_star_core_filler_map_placed).
  unfold full_star_core_filler_prefix. cbv zeta. fold P H ha hb A.
  lazymatch goal with
  | |- placed _ _ _ _ (Sg Last (field ?B _ :: _)) => set (T := B)
  end.
  apply placed_sg.
  - cbn [entries]. apply more_entries.
    + apply more_entries; [exact map_placed|].
      change (entry_ok LastOnly vis hid bz (firstn 3 P ++ [carrier]) (field A [Some 1])).
      apply (LastCommaCovariance.field_over_last_carrier vis bz (firstn 3 P) A X).
      * repeat constructor.
      * exact I.
      * reflexivity.
      * apply carrier_target.
    + change (entry_ok LastOnly vis hid bz
        ((field A [Some 1] :: firstn 3 P) ++ [carrier]) (field T [Some 1])).
      apply (LastCommaCovariance.field_over_last_carrier vis bz (field A [Some 1] :: firstn 3 P) T C).
      * repeat constructor.
      * exact I.
      * unfold T. cbv zeta.
        change (([var 4],wk 1 (wk 4 C)) = ([var 4],wk 5 C)). now rewrite wk_add.
      * apply base.
  - repeat constructor.
  - apply (LastCommaCovariance.closed_plain_fields
      (field T [Some 1] :: field A [Some 1] :: firstn 3 P)).
    repeat constructor.
Qed.

Local Lemma full_star_core_fillers_relative vis hid bz C X p v s G :
  let P := full_star_core_filler_prefix C X p v s G in
  let F := Fam v s G in
  placed LastOnly vis hid bz (Sg Last P) ->
  family_ok (P ++ vis) hid bz (wk 6 X) (wk_fam 6 F) ->
  (forall leg, cov (P ++ vis) [] bz
    (val_total (pulled (var 5) leg (wk 6 X) (wk_fam 6 F)))) ->
  placed LastOnly vis hid bz (full_star_core_fillers C X p v s G).
Proof.
  intros P F previous family pull_cov.
  unfold full_star_core_fillers. fold P F. cbv zeta.
  destruct (full_star_core_classifier_value _ _ _) as [g c].
  destruct v; cbn [filler_boundary_entry].
  all: apply FullStarCoreProduct.full_star_core_cone_relative; try assumption; try reflexivity.
  all: try solve [exact (carrier_at_prefix (firstn 5 P) [])].
  all: intros _; split; [reflexivity|exists 1; reflexivity].
Qed.

Theorem full_star_core_fillers_placed vis hid Z i p v s G :
  carrier_at vis i -> el_of vis i = Some (Fam v s G) ->
  placed LastOnly vis hid (Some Z) (full_star_core_fillers (core_at vis Z) (var i) p v s G).
Proof.
  intros bound lookup. apply full_star_core_fillers_relative.
  - apply full_star_core_filler_prefix_placed.
    + apply FullStarCoreProduct.shifted_core_covariant.
    + intros pre. now apply FullStarCoreProduct.shifted_carrier_covariant.
    + intros pre.
      change (cov (pre ++ vis) hid (Some Z) (gen (wk_sg (total entry_size pre)
        (full_star_core_arrows (core_at vis Z) (var i) p (Fam v s G))) 0)).
      rewrite full_star_core_classifier_weaken, <- (FullStarCoreProduct.core_at_after_prefix Z vis pre).
      change (wk (total entry_size pre) (var i)) with (var (total entry_size pre+i)).
      apply FullStarCoreChosenArrowPlacement.full_star_core_arrows_covariant.
      * now apply carrier_at_suffix.
      * exact (el_of_shifted_present pre vis i (Fam v s G) lookup).
  - set (P := full_star_core_filler_prefix (core_at vis Z) (var i) p v s G).
    apply family_el. rewrite <- app_assoc.
    apply el_of_shifted_present.
    rewrite (el_of_before_suffix vis hid i) by exact (carrier_at_inside _ _ bound).
    exact lookup.
  - intros leg. apply FullStarCoreProduct.full_star_core_pulled_covariant; try assumption; try reflexivity.
    exact (carrier_at_prefix (firstn 5 (full_star_core_filler_prefix (core_at vis Z) (var i) p v s G)) []).
Qed.

Theorem full_star_core_fillers_standalone C X p v s G :
  length G = fib_size -> first_or_last (full_star_core_fillers C X p v s G).
Proof.
  intro width. apply ordinary_signature, full_star_core_fillers_relative.
  - apply full_star_core_filler_prefix_placed.
    + apply FullStarCoreProduct.full_star_fixed_covariant.
    + apply FullStarCoreProduct.full_star_fixed_covariant.
    + intros pre. apply covariance_after_prefix.
      apply cov_form with (b := None) (m := LastOnly) (i := 0).
      * exact (carrier_at_prefix (firstn 6 (entries (full_star_core_arrows C X p (Fam v s G)))) []).
      * change (0 < 8). lia.
      * reflexivity.
      * now left.
      * now apply FullStarCoreProduct.full_star_core_arrows_fixed_placed.
  - change (family_ok (full_star_core_filler_prefix C X p v s G ++ []) [] None
      (wk 6 X) (Fam v s (map (wk 6) G))).
    apply family_over.
    + now exists X.
    + apply Forall_map, Forall_forall. intros t _. now exists t.
    + now rewrite length_map.
  - intros leg. apply FullStarCoreProduct.full_star_core_pulled_fixed_covariant; try assumption; try reflexivity.
    exact (carrier_at_prefix (firstn 5 (full_star_core_filler_prefix C X p v s G)) []).
Qed.

Theorem full_star_core_fillers_lies_over hid Z vis i j v s G :
  i = S j -> carrier_at vis i -> CarrierProjectionStep.carrier_declaration Z vis i ->
  el_of vis i = Some (Fam v s G) ->
  let Q := full_star_core_fillers (core_at vis Z) (var i) (var j) v s G in
  lies_over hid Z vis (gen Q 0) (gen Q 1).
Proof.
  intros position bound declaration lookup Q.
  apply lies_structure.
  - unfold Q, full_star_core_fillers. destruct v; exact (full_star_core_product_over_core Z vis (var i) (var j)).
  - now apply full_star_core_fillers_placed.
  - now apply full_star_core_fillers_sliced.
Qed.

Local Strategy 1 [full_star_core_fillers full_star_core_filler_prefix].
Local Lemma full_star_core_fillers_covariant hid Z vis i p v s G :
  carrier_at vis i -> el_of vis i = Some (Fam v s G) ->
  cov vis hid (Some Z) (gen (full_star_core_fillers (core_at vis Z) (var i) p v s G) 0).
Proof.
  intros bound lookup.
  set (Q := full_star_core_fillers (core_at vis Z) (var i) p v s G).
  apply cov_form with (b := Some Z) (m := LastOnly) (i := 0).
  - assert (shape : exists K, entries Q = K :: full_star_core_filler_prefix (core_at vis Z) (var i) p v s G /\
      entry_size K = 2).
    { unfold Q, full_star_core_fillers. destruct v; eexists; split; reflexivity. }
    destruct shape as (K & layout & width).
    assert (size : sg_size Q = 8).
    { change (total entry_size (entries Q) = 8). rewrite layout.
      cbn [total]. now rewrite width. }
    rewrite layout, size.
    set (P := full_star_core_filler_prefix (core_at vis Z) (var i) p v s G).
    assert (carrier_shape : P = firstn 5 P ++ [carrier]) by reflexivity.
    rewrite carrier_shape at 1.
    change (carrier_at ((K :: firstn 5 P) ++ [carrier]) 7).
    replace 7 with (total entry_size (K :: firstn 5 P)) by (cbn [total]; now rewrite width).
    exact (carrier_at_prefix (K :: firstn 5 P) []).
  - destruct v; change (0 < 8); lia.
  - reflexivity.
  - now left.
  - now apply full_star_core_fillers_placed.
Qed.
