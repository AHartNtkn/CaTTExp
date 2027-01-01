(* Placement of d with both its Core and El comparisons (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import CarrierProjectionStep ElFamilyVariableTyping
  FullStarCoreBoundaries FullStarCoreProduct FullStarSourceRecords OrderedTensorFamilyRows RelativeElAtCut SourceMap.
Import ListNotations.

Local Lemma full_star_core_arrows_covariant vis hid Z i p v s G :
  carrier_at vis i -> el_of vis i = Some (Fam v s G) ->
  cov vis hid (Some Z) (gen (full_star_core_arrows (core_at vis Z) (var i) p (Fam v s G)) 0).
Proof.
  intros bound lookup.
  set (P := full_star_core_product (core_at vis Z) (var i) p).
  set (F := Fam v s G).
  set (H := full_star_core_arrows (core_at vis Z) (var i) p F).
  apply cov_form with (b := Some Z) (m := LastOnly) (i := 0).
  - exact (carrier_at_prefix (firstn 6 (entries H)) []).
  - change (0 < 8). lia.
  - reflexivity.
  - now left.
  - now apply full_star_core_arrows_placed.
Qed.

Theorem full_star_core_chosen_arrow_placed es hid Z i p C v s G chosen :
  all_entries FirstOnly [] hid (Some Z) es -> closed es -> sliced hid Z [] es ->
  carrier_at es i -> proj_of es i = Some (p,C) -> el_of es i = Some (Fam v s G) ->
  full_star_core_chosen_arrow es i = Some chosen ->
  all_entries FirstOnly [] hid (Some Z) chosen /\ sliced hid Z [] chosen /\ closed chosen.
Proof.
  intros before es_closed slice bound projection lookup selected.
  assert (base : p = var (i-1) /\ C = core_at es Z).
  { rewrite <- (app_nil_r es) in projection, lookup |- *.
    exact (projected_el_core_projection hid Z [] es i (Fam v s G) p C slice projection lookup bound). }
  destruct base as [-> ->].
  pose proof (Logic.proj2 (is_carrier_iff es i) bound) as located.
  pose proof (sliced_carrier_declaration hid Z [] es slice i located) as declaration.
  rewrite app_nil_r in declaration.
  destruct declaration as (j & A0 & position & slot & declares).
  replace (i-1) with j in projection, selected by lia.
  set (C := core_at es Z).
  set (X := var i).
  set (F := Fam v s G).
  set (P := full_star_core_arrows C X (var j) F).
  set (H := gen P).
  set (A := arrv Cocart s (H 0) X (H 2) (H 4)).
  set (d := record es (field A [])).
  set (o := over (full_star_core_arrow_over C X (var j) s H)).
  set (prefix := o :: d :: es).
  assert (d_place : entry_ok FirstOnly [] hid (Some Z) es d).
  { apply (full_star_based_field_placed FirstOnly es A (H 0) i); try assumption; try reflexivity.
    - discriminate.
    - now apply full_star_core_arrows_covariant. }
  assert (o_place : entry_ok FirstOnly [] hid (Some Z) (d :: es) o).
  { unfold d, o. cbn [record].
    apply ok_over; [discriminate| |apply full_star_core_arrow_over_scope].
    change (proj_of es i <> None). now rewrite projection. }
  assert (source_projection : lies_over hid Z es (H 0) (H 1)).
  { apply full_star_core_arrows_lies_over; try assumption.
    exists j,A0. now repeat split. }
  assert (target_projection : lies_over hid Z es X (var j)).
  { unfold X. rewrite position in bound |- *. apply lies_carrier with (A := A0).
    - exact bound.
    - exact slot.
    - exact declares. }
  assert (prefix_sliced : sliced hid Z [] prefix).
  { unfold prefix, o, d. cbn [record].
    apply sliced_first with (Xs := [H 0]) (i := i) (q := H 1) (q' := var j).
    - exact slice.
    - reflexivity.
    - exact bound.
    - rewrite app_nil_r. now apply over_one.
    - now rewrite app_nil_r.
    - rewrite app_nil_r. unfold full_star_core_arrow_over.
      eexists _, _. reflexivity. }
  unfold full_star_core_chosen_arrow in selected. rewrite projection, lookup in selected.
  replace (i-1) with j in selected by lia.
  change ((let '(w,c) := full_star_core_classifier_value H X F in
    Some (over_cell (wk 2 w) (wk 2 c) []
      (hd None (map (shortest prefix) (inputs (view (pT (cell_transport prefix)))))) :: prefix)) =
    Some chosen) in selected.
  destruct (full_star_core_classifier_value H X F) as [w c] eqn:value.
  cbv beta iota in selected. injection selected as <-.
  split; [|split; [now apply sliced_star|exact I]].
  apply more_entries.
  - apply more_entries; [now apply more_entries|exact o_place].
  - pose proof (el_of_shifted_present [o;d] es i F lookup) as family.
    change (el_of prefix (2+i) = Some (Fam v s (map (wk 2) G))) in family.
    assert (A_declared : fst (fst (declared prefix)) =
      cell To (gap_at s) (maps [wk 2 (H 0)] (wk 2 X)) (wk 2 (H 2)) (wk 2 (H 4))) by reflexivity.
    assert (input : exists S_, inputs (view (pT (cell_transport prefix))) = [S_]).
    { unfold cell_transport. change (declared prefix) with (wk_ty 2 A,[shortest es (H 0)],1).
      cbv zeta. unfold target_fam. change (target_of (wk_ty 2 A)) with (2+i).
      rewrite family. destruct v; eexists; reflexivity. }
    destruct input as [S_ input]. rewrite input.
    eapply ok_over_cell with (k := To) (g := gap_at s)
      (A := maps [wk 2 (H 0)] (wk 2 X)) (t := wk 2 (H 2)) (u := wk 2 (H 4))
      (v := v) (s := s) (G := map (wk 2) G).
    + discriminate.
    + change (Forall (over_ctx 2) [wk 2 w;wk 2 c]).
      constructor; [now exists w|]. constructor; [now exists c|constructor].
    + exact I.
    + exact A_declared.
    + exact family.
    + reflexivity.
    + reflexivity.
    + rewrite input. constructor; [apply shortest_records_source|constructor].
Qed.

Local Fixpoint no_bare_el (es : list entry) : Prop :=
  match es with
  | [] => True
  | e :: earlier =>
      (match e, earlier with el _ _, carrier :: _ => False | _, _ => True end) /\
      no_bare_el earlier
  end.

Local Lemma sliced_has_no_bare_el hid Z vis es :
  sliced hid Z vis es ->
  (match es with carrier :: _ => False | _ => True end) /\ no_bare_el es.
Proof.
  induction 1 as [|hid Z vis es p slice [not_carrier no_bare] p_type
    |hid Z vis es e allowed slice [not_carrier no_bare]
    |hid Z vis es A r Xs i q q' w slice [not_carrier no_bare]
    |hid Z vis es A r Xs T q slice [not_carrier no_bare]
    |hid Z vis es A r r' Xs T q q' w slice [not_carrier no_bare]
    |hid Z vis es k F G r bs q slice [not_carrier no_bare]].
  - now split.
  - destruct H as [->|[r ->]]; cbn [no_bare_el]; tauto.
  - destruct e; try contradiction; cbn [no_bare_el]; try tauto.
  - cbn [no_bare_el]. tauto.
  - cbn [no_bare_el]. tauto.
  - cbn [no_bare_el]. tauto.
  - cbn [no_bare_el]. tauto.
Qed.

Local Lemma no_bare_el_suffix later earlier :
  no_bare_el (later ++ earlier) -> no_bare_el earlier.
Proof.
  induction later as [|e later IH]; [tauto|].
  intros [_ tail]. now apply IH.
Qed.

Theorem sliced_el_projection_present hid Z es i F :
  sliced hid Z [] es -> el_of es i = Some F ->
  exists p C, proj_of es i = Some (p,C).
Proof.
  intros slice lookup.
  destruct (proj_of es i) as [[p C]|] eqn:projection; [now exists p,C|].
  destruct (OrderedTensorFamilyRows.ordinary_el_layout es i F projection lookup)
    as (later & earlier & v & s & -> & _).
  pose proof (Logic.proj2 (sliced_has_no_bare_el _ _ _ _ slice)) as no_bare.
  destruct (no_bare_el_suffix later (el v s :: carrier :: earlier) no_bare) as [contra _].
  contradiction.
Qed.
