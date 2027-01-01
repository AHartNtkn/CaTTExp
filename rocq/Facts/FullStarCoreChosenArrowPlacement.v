(* Placement of d with both its Core and El comparisons (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import CarrierProjectionStep ElFamilyVariableTyping
  FullStarCoreBoundaries FullStarCoreProduct FullStarSourceRecords OrderedTensorFamilyRows RelativeElAtCut SourceMap.
Import ListNotations.

Lemma core_and_el_cell_transport es A o F i n :
  target_of (wk_ty 2 A) = 2+i ->
  dim (view (wk_ty 2 A)) = n ->
  el_of es i = Some F ->
  let prefix := over o :: record es (field A []) :: es in
  cell_transport prefix = transport n (wk_fam 2 F) (view (wk_ty 2 A)) (var 1).
Proof.
  intros target dimension lookup prefix.
  pose proof (el_of_shifted_present [over o; record es (field A [])] es i F lookup) as shifted.
  change (el_of prefix (2+i) = Some (wk_fam 2 F)) in shifted.
  unfold cell_transport. cbn [record declared].
  change (transport (dim (view (wk_ty 2 A))) (target_fam prefix (wk_ty 2 A))
    (view (wk_ty 2 A)) (var 1) = transport n (wk_fam 2 F) (view (wk_ty 2 A)) (var 1)).
  unfold target_fam. now rewrite target, dimension, shifted.
Qed.

Lemma core_and_el_cell_placed es hid Z X F W p q A o w c k v s G :
  all_entries FirstOnly [] hid (Some Z) es -> closed es -> sliced hid Z [] es ->
  carrier_at es X ->
  proj_of es X = Some (p,core_at es Z) -> el_of es X = Some F ->
  cov es hid (Some Z) W -> lies_over hid Z es W q -> lies_over hid Z es (var X) p ->
  base_type A = ([W],var X) -> inputs (view A) = [W] ->
  of_maps A -> star_type A -> target_of A = X ->
  over_ctx 1 o -> right_base A (core_at es Z) p q o ->
  let field_entry := record es (field A []) in
  let prefix := over o :: field_entry :: es in
  (exists B l r, fst (fst (declared prefix)) = cell k (gap_at s) B l r /\
    target_of B = 2+X /\ (match k, B with Eq, maps _ _ => False | _, _ => True end)) ->
  el_of prefix (2+X) = Some (Fam v s G) ->
  (exists S_, inputs (view (pT (cell_transport prefix))) = [S_]) ->
  let annotation := over_cell (wk 2 w) (wk 2 c) []
    (hd None (map (shortest prefix) (inputs (view (pT (cell_transport prefix)))))) in
  all_entries FirstOnly [] hid (Some Z) (annotation :: prefix) /\
  sliced hid Z [] (annotation :: prefix) /\ closed (annotation :: prefix).
Proof.
  intros placed closed_es sliced_es bound projection lookup covariance source target base input maps form endpoint
    scope right field_entry prefix
    (B & l & r & declared_type & target_type & comparison) family [S_ transported] annotation.
  assert (d_place : entry_ok FirstOnly [] hid (Some Z) es field_entry).
  { apply (full_star_based_field_placed FirstOnly es A W X); try assumption; discriminate. }
  assert (o_place : entry_ok FirstOnly [] hid (Some Z) (field_entry :: es) (over o)).
  { unfold field_entry. cbn [record]. rewrite input.
    apply ok_over; [discriminate| |exact scope]. rewrite endpoint, projection. discriminate. }
  split.
  - apply more_entries; [apply more_entries; [now apply more_entries|exact o_place]|].
    unfold annotation. rewrite transported.
    eapply ok_over_cell with (k := k) (g := gap_at s) (A := B) (t := l) (u := r)
      (v := v) (s := s) (G := G).
    + discriminate.
    + change (Forall (over_ctx 2) [wk 2 w;wk 2 c]).
      constructor; [now exists w|]. constructor; [now exists c|constructor].
    + exact I.
    + exact declared_type.
    + now rewrite target_type.
    + reflexivity.
    + destruct k, B; try contradiction; reflexivity.
    + rewrite transported. constructor; [apply shortest_records_source|constructor].
  - split; [|exact I].
    apply sliced_star; [exact I|].
    unfold prefix, field_entry. cbn [record]. rewrite input.
    apply sliced_first with (Xs := [W]) (i := X) (q := q) (q' := p); try assumption.
    + rewrite app_nil_r. now apply over_one.
    + now rewrite app_nil_r.
    + now rewrite app_nil_r.
Qed.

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
  assert (source_projection : lies_over hid Z es (H 0) (H 1)).
  { apply full_star_core_arrows_lies_over; try assumption.
    exists j,A0. now repeat split. }
  assert (target_projection : lies_over hid Z es X (var j)).
  { unfold X. rewrite position in bound |- *. apply lies_carrier with (A := A0).
    - exact bound.
    - exact slot.
    - exact declares. }
  unfold full_star_core_chosen_arrow in selected. rewrite projection, lookup in selected.
  replace (i-1) with j in selected by lia.
  change ((let '(w,c) := full_star_core_classifier_value H X F in
    Some (over_cell (wk 2 w) (wk 2 c) []
      (hd None (map (shortest prefix) (inputs (view (pT (cell_transport prefix)))))) :: prefix)) =
    Some chosen) in selected.
  destruct (full_star_core_classifier_value H X F) as [w c] eqn:value.
  cbv beta iota in selected. injection selected as <-.
  pose proof (el_of_shifted_present [o;d] es i F lookup) as family.
  change (el_of prefix (2+i) = Some (Fam v s (map (wk 2) G))) in family.
  assert (input : exists S_, inputs (view (pT (cell_transport prefix))) = [S_]).
  { unfold prefix, o, d.
    rewrite (core_and_el_cell_transport es A (full_star_core_arrow_over C X (var j) s H) F i 1
      eq_refl eq_refl lookup).
    destruct v; eexists; reflexivity. }
  assert (projection' : proj_of es i = Some (var j,C)).
  { unfold C. rewrite projection. replace (i-1) with j by lia. reflexivity. }
  assert (covariance : cov es hid (Some Z) (H 0)) by now apply full_star_core_arrows_covariant.
  assert (right : right_base A C (var j) (H 1) (full_star_core_arrow_over C X (var j) s H)).
  { unfold full_star_core_arrow_over. eexists _, _. reflexivity. }
  assert (declared_type : exists B l r, fst (fst (declared prefix)) = cell To (gap_at s) B l r /\
    target_of B = 2+i /\ True).
  { exists (maps [wk 2 (H 0)] (wk 2 X)), (wk 2 (H 2)), (wk 2 (H 4)). repeat split; reflexivity. }
  exact (core_and_el_cell_placed es hid Z i F (H 0) (var j) (H 1) A
    (full_star_core_arrow_over C X (var j) s H) w c To v s (map (wk 2) G)
    before es_closed slice bound projection' lookup covariance source_projection target_projection
    eq_refl eq_refl I I eq_refl (full_star_core_arrow_over_scope C X (var j) s H)
    right declared_type family input).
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
