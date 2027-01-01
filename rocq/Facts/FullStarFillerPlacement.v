(* Relative placement of the chosen filler and its El annotation (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import FullStarChosenArrowPlacement FullStarClassifierCovariance FullStarDeclarations
  FullStarFillerComparison FullStarFillerCovariance FullStarFillers FullStarSourceRecords
  OrdinaryProjectedCarrier RelativeElAtCut RelativePlaceLookup RelativePlacementTransport.
Import ListNotations.

(* In an ordinary signature an El entry cannot follow a projection. *)
Lemma ordinary_el_has_no_projection es i F m :
  all_entries m [] [] None es -> el_of es i = Some F -> proj_of es i = None.
Proof.
  intros placed found.
  destruct (proj_of es i) as [[p B]|] eqn:projection; [|reflexivity].
  pose proof (ordinary_projected_carrier_no_el_in_entries es i p B m placed projection) as no_el.
  congruence.
Qed.

Local Lemma no_projection_after_detached_prefix prefix es i :
  detached_prefix prefix -> proj_of es i = None ->
  proj_of (prefix ++ es) (total entry_size prefix + i) = None.
Proof.
  intros detached none. unfold proj_of, locate in *.
  rewrite RelativePlaceLookup.locate_past_prefix, app_nil_r, RelativePlaceLookup.locate_accumulated.
  destruct (locate_ [] es i) as [[[[newer e] earlier] j]|]; [|reflexivity].
  destruct newer as [|h newer].
  - unfold detached_prefix in detached. cbn [app]. destruct (rev prefix) as [|h rest]; [reflexivity|].
    destruct h; try reflexivity; contradiction.
  - destruct h, e; try reflexivity; discriminate.
Qed.

Local Lemma chosen_arrow_detached_prefix es i v s G chosen :
  el_of es i = Some (Fam v s G) -> full_star_chosen_arrow es i = Some chosen ->
  exists prefix, chosen = prefix ++ es /\ total entry_size prefix = 3 /\ detached_prefix prefix.
Proof.
  intros lookup existing. unfold full_star_chosen_arrow in existing.
  rewrite lookup in existing. cbv beta iota zeta delta [family_sign] in existing.
  lazymatch type of existing with
  | context[full_star_classifier_value ?P ?X ?F] =>
      destruct (full_star_classifier_value P X F)
  end.
  cbv beta iota zeta in existing. injection existing as <-.
  lazymatch goal with
  | |- exists _, ?o :: ?d :: ?tail = _ /\ _ => exists [o;d]
  end.
  repeat split; reflexivity.
Qed.

Theorem full_star_filler_entries_placed m es i v s G chosen :
  m <> LastOnly -> all_entries m [] [] None es -> closed es ->
  el_of es i = Some (Fam v s G) -> proj_of es i = None -> length G = fib_size ->
  full_star_chosen_arrow es i = Some chosen ->
  all_entries m [] [] None (full_star_chosen_filler chosen v s (var i) G) /\
  closed (full_star_chosen_filler chosen v s (var i) G).
Proof.
  intros mode es_placed es_closed lookup no_proj width entries.
  destruct (full_star_chosen_arrow_entries_placed m es i v s G chosen mode es_placed es_closed lookup no_proj width entries)
    as [chosen_placed chosen_closed].
  destruct (chosen_arrow_detached_prefix es i v s G chosen lookup entries) as (prefix & -> & size & detached).
  set (X := var i). set (F := Fam v s G). set (Q := full_star_fillers v s X G).
  set (Q' := gen (wk_sg 3 Q)).
  set (chosen := prefix ++ es).
  set (A := full_star_filler_type v s X G 3 (var 2)).
  set (r := shortest chosen (Q' 0)).
  set (e := field A [r]).
  set (next := e :: chosen).
  pose proof (full_star_filler_covariant es i v s G lookup width) as Q_place.
  pose proof (covariance_after_prefix prefix es (gen Q 0) Q_place) as Q'_place.
  rewrite size in Q'_place.
  pose proof (carrier_at_suffix prefix es i) as suffix_carrier.
  rewrite size in suffix_carrier.
  assert (X'_bound : carrier_at chosen (3+i)).
  { apply suffix_carrier. exact (FullStarClassifierCovariance.el_carrier_bound es i F lookup). }
  assert (e_placed : entry_ok m [] [] None chosen e).
  { change e with (record chosen (field A [])).
    apply (full_star_based_field_placed m chosen A (Q' 0) (3+i)); try reflexivity.
    - exact mode.
    - exact chosen_closed.
    - exact X'_bound.
    - exact Q'_place. }
  pose proof (no_projection_after_detached_prefix prefix es i detached no_proj) as no_projection.
  rewrite size in no_projection.
  pose proof (el_of_shifted_present (e :: prefix) es i F lookup) as shifted.
  cbn [total] in shifted. rewrite size in shifted.
  change (el_of next (1+(3+i)) = Some (Fam v s (map (wk 4) G))) in shifted.
  unfold full_star_chosen_filler.
  fold X A Q Q'. change (record chosen (field A []) :: chosen) with next.
  destruct (full_star_filler_value v s G X 3 (var 2) (var 1) (var 0)) as [w c].
  cbv beta iota zeta. split; [|exact I].
  apply more_entries; [now apply more_entries|].
  assert (target_A : target_of A = 3+i) by reflexivity.
  assert (target_next : target_of (wk_ty 1 A) = 1+(3+i)) by reflexivity.
  assert (transported : cell_transport next =
    transport 2 (Fam v s (map (wk 4) G)) (view (wk_ty 1 A)) (var 0)).
  { unfold cell_transport. change (declared next) with (wk_ty 1 A,[r],0).
    cbv zeta. unfold target_fam. now rewrite target_next, shifted. }
  set (H := gen (wk_sg 3 (full_star_arrows X F))).
  set (ha := thenm (Q' 0) (H 0) (wk 3 X) (Q' 1) (H 1)).
  set (hb := thenm (Q' 0) (H 0) (wk 3 X) (Q' 1) (H 2)).
  set (B := cell To (gap_at s) (maps [Q' 0] (wk 3 X)) ha hb).
  set (d := term (pre (Q' 0) (Q' 1) (Cel (view (cell To (gap_at s)
    (maps [H 0] (wk 3 X)) (H 1) (H 2))) (var 2)))).
  eapply (full_star_comparison_annotation_placed m chosen A Eq v s (3+i) B d (Q' 2)
    (map (wk 4) G) w c [r]); try exact mode; try exact no_projection; try exact shifted;
    try exact target_A; try exact target_next; try reflexivity; try exact I.
  change (exists S_, inputs (view (pT (cell_transport next))) = [S_]).
  rewrite transported. destruct v; eexists; reflexivity.
Qed.

Theorem full_star_chosen_entries_placed m es i v s G filled :
  m <> LastOnly -> all_entries m [] [] None es -> closed es ->
  el_of es i = Some (Fam v s G) -> proj_of es i = None -> length G = fib_size ->
  full_star_chosen_entries es i = Some filled ->
  all_entries m [] [] None filled /\ closed filled.
Proof.
  intros mode prefix prefix_closed lookup no_proj width chosen.
  unfold full_star_chosen_entries in chosen. rewrite lookup in chosen.
  destruct (full_star_chosen_arrow es i) as [arrows|] eqn:arrow; [|discriminate].
  injection chosen as <-.
  exact (full_star_filler_entries_placed m es i v s G arrows mode prefix prefix_closed lookup no_proj width arrow).
Qed.
