(* Selecting a projection for a slice rule which does not display one. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import RecursiveSliceWitnesses.
From CaTTExp.Facts Require Import CarrierProjectionStep Equality PlaceDecoders Presupposition.
From CaTTExp.Facts Require Import ProductProjectionTyping SliceWitnesses SourceMap StarCommaWitnesses
  TypedSliceProjectionSources.

Local Lemma choose_projection_rule (valid : tm -> Prop) found other q :
  (forall p, found = Some p -> valid p) ->
  (forall p, other tt = Some p -> valid p) ->
  choose_projection found other = Some q -> valid q.
Proof.
  intros first later. destruct found as [p|]; cbn [choose_projection].
  - intros [= <-]. now apply first.
  - apply later.
Qed.

Local Lemma choose_projection_exists found other :
  (exists p, found = Some p) \/ (exists p, other tt = Some p) ->
  exists p, choose_projection found other = Some p.
Proof.
  intros possible. destruct found as [p|]; [exists p; reflexivity|].
  destruct possible as [(p & impossible)|known]; [discriminate|exact known].
Qed.

Lemma select_carrier_source_projection_sound source hid Z vis S_ p :
  projection_test_sound source ->
  select_carrier_source_projection source hid Z vis S_ = Some p ->
  lies_over hid Z vis S_ p.
Proof.
  intros sound. destruct S_ as [i| | | | | |P [|j]| | |]; try discriminate.
  - apply slice_carrier_projection_sound.
  - cbn [select_carrier_source_projection].
    apply choose_projection_rule.
    + intros q accepted. exact (ordinary_carrier_projection_sound source hid Z vis false P q sound accepted).
    + intros q. apply choose_projection_rule.
      * intros r accepted. exact (ordinary_carrier_projection_sound source hid Z vis true P r sound accepted).
      * intros r. apply choose_projection_rule.
        -- exact (star_carrier_projection_sound hid Z vis false P).
        -- exact (star_carrier_projection_sound hid Z vis true P).
Qed.

(* Only the leg opposite the carrier in an ordinary fibre comma needs a
   callback. The companion path and the fixed and star-comma alternatives
   have their own witnesses. *)
Definition carrier_source_demands source hid Z vis es S_ : Prop :=
  let visible := es ++ vis in
  forall flip g N i a x,
    carrier_at es i ->
    S_ = gen (comma_ob_sg flip g N (var i) (core_at visible Z) a x) 0 ->
    lies_over hid Z visible N a ->
    source hid Z visible N a = true.

Lemma select_carrier_source_projection_complete source hid Z vis es S_ q :
  let visible := es ++ vis in
  from_carrier vis hid (Some Z) es S_ ->
  lies_over hid Z visible S_ q ->
  carrier_source_demands source hid Z vis es S_ ->
  exists p, select_carrier_source_projection source hid Z visible S_ = Some p.
Proof.
  intros visible from projected demands. destruct from.
  - assert (local : carrier_at visible i) by now apply CarrierProjectionStep.carrier_at_app.
    exists q. apply (Logic.proj2 (slice_carrier_projection_iff hid Z visible i q local)).
    exact projected.
  - assert (local : carrier_at visible i) by now apply CarrierProjectionStep.carrier_at_app.
    assert (opposite_leg : P = core_at visible Z -> lies_over hid Z visible N n ->
      source hid Z visible N n = true).
    { intros base. unfold carrier_source_demands in demands.
      subst P. apply (demands flip g N i n x); [assumption|reflexivity]. }
    destruct (ordinary_carrier_projection_complete source hid Z visible flip g i N P n x q
        opposite_leg local projected) as (p & _ & accepted).
    cbn [select_carrier_source_projection]. destruct flip.
    + apply choose_projection_exists. right. apply choose_projection_exists.
      left. rewrite accepted. eexists; reflexivity.
    + apply choose_projection_exists. left. rewrite accepted. eexists; reflexivity.
  - assert (local : carrier_at visible i) by now apply CarrierProjectionStep.carrier_at_app.
    destruct (star_carrier_projection_complete hid Z visible flip N i F x M G r q local projected)
      as (p & _ & accepted).
    cbn [select_carrier_source_projection].
    do 2 (apply choose_projection_exists; right). apply choose_projection_exists.
    destruct flip; [right|left]; rewrite accepted; eexists; reflexivity.
Qed.

Local Lemma selected_ordinary_comma_typed source Σ Γ hid Z vis flip P p :
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (gen P 0) star) ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (core_at vis Z) star) ->
  ordinary_carrier_projection source hid Z vis flip P = Some p ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) p (maps [gen P 0] (core_at vis Z))).
Proof.
  intros object base. unfold ordinary_carrier_projection.
  destruct (comma_args flip P) as [[[[[[g N] X] Q] a] x]|] eqn:shape; [|discriminate].
  destruct X as [i| | | | | | | | |]; try discriminate.
  destruct (slice_carrier_projection Z vis i) as [q|] eqn:companion; [|discriminate].
  destruct (displayed_comma_sides_b source hid Z vis N Q a x q); [|discriminate].
  intros [= <-]. apply comma_args_sound in shape. subst P.
  pose proof (slice_carrier_projection_carrier _ _ _ _ companion) as carrier.
  pose proof (term_context _ _ _ _ object) as formed.
  apply thenm_typed; [exact object| |exact base| |].
  - exact (TypedSliceProjectionSources.carrier_variable_typed _ _ _ _ carrier formed).
  - exact (TypedSliceProjectionSources.ordinary_comma_carrier_leg_typed Σ (sg_ctx vis ++ Γ)
      flip g N (var i) Q a x object).
  - apply carrier_slice_projection_typed with (hid := hid); [exact carrier| |exact formed].
    now apply slice_carrier_projection_sound.
Qed.

Local Lemma selected_star_comma_typed Σ Γ hid Z vis flip P p :
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (gen P 0) star) ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (core_at vis Z) star) ->
  star_carrier_projection hid Z vis flip P = Some p ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) p (maps [gen P 0] (core_at vis Z))).
Proof.
  intros object base. unfold star_carrier_projection.
  destruct (displayed_star_comma_args flip P) as [[[direction N] X]|] eqn:shape; [|discriminate].
  destruct X as [i| | | | | | | | |]; try discriminate.
  destruct (fixed_in_b vis hid N); [|discriminate].
  destruct (slice_carrier_projection Z vis i) as [q|] eqn:companion; [|discriminate].
  intros [= <-]. apply StarCommaWitnesses.displayed_star_comma_args_sound in shape as (F & x & M & G & r & ->).
  pose proof (slice_carrier_projection_carrier _ _ _ _ companion) as carrier.
  pose proof (term_context _ _ _ _ object) as formed.
  apply thenm_typed; [exact object| |exact base| |].
  - exact (TypedSliceProjectionSources.carrier_variable_typed _ _ _ _ carrier formed).
  - exact (TypedSliceProjectionSources.star_comma_carrier_leg_typed Σ (sg_ctx vis ++ Γ)
      direction N (var i) F x M G r object).
  - apply carrier_slice_projection_typed with (hid := hid); [exact carrier| |exact formed].
    now apply slice_carrier_projection_sound.
Qed.

Theorem select_carrier_source_projection_typed source Σ Γ hid Z vis S_ p :
  derivable Σ (j_tm (sg_ctx vis ++ Γ) S_ star) ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (core_at vis Z) star) ->
  select_carrier_source_projection source hid Z vis S_ = Some p ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) p (maps [S_] (core_at vis Z))).
Proof.
  intros object base. destruct S_ as [i| | | | | |P [|j]| | |]; try discriminate.
  - intros companion. apply carrier_slice_projection_typed with (hid := hid).
    + exact (slice_carrier_projection_carrier _ _ _ _ companion).
    + now apply slice_carrier_projection_sound.
    + exact (term_context _ _ _ _ object).
  - cbn [select_carrier_source_projection].
    set (valid := fun projection => derivable Σ
      (j_tm (sg_ctx vis ++ Γ) projection (maps [gen P 0] (core_at vis Z)))).
    apply (choose_projection_rule valid).
    + intros q accepted. exact (selected_ordinary_comma_typed source Σ Γ hid Z vis false P q object base accepted).
    + intros q. apply (choose_projection_rule valid).
      * intros r accepted. exact (selected_ordinary_comma_typed source Σ Γ hid Z vis true P r object base accepted).
      * intros r. apply (choose_projection_rule valid).
        -- intros demanded accepted. exact (selected_star_comma_typed Σ Γ hid Z vis false P demanded object base accepted).
        -- intros demanded accepted. exact (selected_star_comma_typed Σ Γ hid Z vis true P demanded object base accepted).
Qed.

Local Lemma select_disk_list_projection_sound select hid Z vis flip S_ D p :
  (forall S q, select S = Some q -> lies_over hid Z vis S q) ->
  select_disk_list_projection select Z vis flip S_ D = Some p ->
  list_over hid Z vis (if flip then [D; S_] else [S_; D]) p.
Proof.
  intros sound. unfold select_disk_list_projection.
  destruct D as [| | | | | |P [|i]| | |]; try discriminate.
  set (k := (length (entries P) - 1) / 2).
  destruct (eqtm (gen P 0) (disk k)) eqn:disk_eq; [|discriminate].
  destruct (select S_) as [q|] eqn:selected; [|discriminate].
  intros [= <-]. apply eqtm_eq in disk_eq. rewrite disk_eq.
  apply over_disk. now apply sound.
Qed.

Lemma select_list_projection_sound select hid Z vis Xs p :
  (forall S q, select S = Some q -> lies_over hid Z vis S q) ->
  select_list_projection select Z vis Xs = Some p ->
  list_over hid Z vis Xs p.
Proof.
  intros sound. destruct Xs as [|a [|b [|x tail]]]; cbn [select_list_projection]; try discriminate.
  - intro selected. apply over_one. now apply sound.
  - apply choose_projection_rule; intros q selected.
    + exact (select_disk_list_projection_sound select hid Z vis false a b q sound selected).
    + exact (select_disk_list_projection_sound select hid Z vis true b a q sound selected).
Qed.

Local Lemma select_disk_list_projection_complete select Z vis flip S_ k p :
  select S_ = Some p ->
  select_disk_list_projection select Z vis flip S_ (disk k) =
    Some (list_proj flip S_ k (core_at vis Z) p).
Proof.
  intro selected. destruct (SliceWitnesses.disk_entry_count k) as (P & disk_eq & width).
  assert (dimension : (length (entries P) - 1) / 2 = k).
  { rewrite width. replace (2 * k + 2 - 1) with (1 + k * 2) by lia.
    rewrite Nat.div_add by lia. reflexivity. }
  rewrite disk_eq at 1. unfold select_disk_list_projection.
  now rewrite dimension, <- disk_eq, (Logic.proj2 (eqtm_eq _ _) eq_refl), selected.
Qed.

Lemma select_list_projection_with_disk_complete select Z vis flip S_ k p :
  select S_ = Some p ->
  exists q, select_list_projection select Z vis (on_disk flip S_ k) = Some q.
Proof.
  intro selected. destruct flip; cbn [on_disk select_list_projection];
    apply choose_projection_exists.
  - right. rewrite (select_disk_list_projection_complete _ _ _ true _ _ _ selected).
    eexists; reflexivity.
  - left. rewrite (select_disk_list_projection_complete _ _ _ false _ _ _ selected).
    eexists; reflexivity.
Qed.

Local Lemma select_disk_list_projection_typed select Σ Γ Z vis flip S_ D p :
  definitions_ok Σ ->
  (forall S q, select S = Some q ->
    derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ q (maps [S] (core_at vis Z)))) ->
  derivable Σ (j_tm Γ (core_at vis Z) star) ->
  derivable Σ (j_tm Γ S_ star) ->
  derivable Σ (j_tm Γ D star) ->
  select_disk_list_projection select Z vis flip S_ D = Some p ->
  derivable Σ (j_tm Γ p (maps (if flip then [D; S_] else [S_; D]) (core_at vis Z))).
Proof.
  intros checked typing core source disk_typed. unfold select_disk_list_projection.
  destruct D as [| | | | | |P [|i]| | |]; try discriminate.
  set (k := (length (entries P) - 1) / 2).
  destruct (eqtm (gen P 0) (disk k)) eqn:disk_eq; [|discriminate].
  destruct (select S_) as [q|] eqn:selected; [|discriminate].
  intros [= <-]. apply eqtm_eq in disk_eq. rewrite disk_eq in disk_typed |- *.
  apply TypedSliceProjectionSources.list_projection_formation; [exact checked|exact source|exact disk_typed|exact core|].
  now apply typing.
Qed.

Theorem select_list_projection_typed select Σ Γ Z vis Xs p :
  definitions_ok Σ ->
  (forall S q, select S = Some q ->
    derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ q (maps [S] (core_at vis Z)))) ->
  derivable Σ (j_tm Γ (core_at vis Z) star) ->
  Forall (fun S => derivable Σ (j_tm Γ S star)) Xs ->
  select_list_projection select Z vis Xs = Some p ->
  derivable Σ (j_tm Γ p (maps Xs (core_at vis Z))).
Proof.
  intros checked typing core inputs.
  destruct Xs as [|a [|b [|x tail]]]; cbn [select_list_projection]; try discriminate.
  - intro selected. exact (typing a p selected (Forall_inv inputs)).
  - pose proof (Forall_inv inputs) as first.
    pose proof (Forall_inv (Forall_inv_tail inputs)) as second.
    apply (choose_projection_rule (fun projection => derivable Σ
      (j_tm Γ projection (maps [a; b] (core_at vis Z))))); intros q selected.
    + exact (select_disk_list_projection_typed select Σ Γ Z vis false a b q
        checked typing core first second selected).
    + exact (select_disk_list_projection_typed select Σ Γ Z vis true b a q
        checked typing core second first selected).
Qed.
