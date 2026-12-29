(* Reflection for recovered projection candidates. *)
From Stdlib Require Import PeanoNat Lia.
From Stdlib Require Import List.
From CaTTExp.Checker Require Import SliceWitnesses.
From CaTTExp.Facts Require Import CarrierProjectionStep DisplayedSliceProjectionTyping Equality PlaceChecks PlaceDecoders
  PlacesAmbientCarrierWitness PlacesAmbientOrdinaryComma PlacesAmbientSyntax
  RuleWidths SignatureProjectionTyping SliceChecks SourceMap SourceSubstitution TypedSliceJudgments.
Import ListNotations.

Local Lemma slice_source_candidate_based A C q' q w o :
  slice_source_candidate A (based (hom_of (followed A C q')) (wk 1 w) (wk 1 q) (wk 1 o)) =
    match A with maps _ _ => Some (unwk 1
      (based (hom_of (followed A C q')) (wk 1 w) (wk 1 q) (wk 1 o))) | _ => Some q end.
Proof.
  destruct A; try reflexivity.
  all: unfold slice_source_candidate, based, gencoh; rewrite rev_app_distr;
    change (Some (unwk 1 (wk 1 q)) = Some q); now rewrite unwk_wk.
Qed.

Lemma slice_source_candidate_complete A C q' q w :
  right_base A C q' q w -> slice_source_candidate A w = Some q.
Proof.
  destruct A as [|Xs T|k g A t u]; cbn [right_base].
  - intros (witness & start & ->).
    exact (slice_source_candidate_based star C q' q witness start).
  - intros ->. cbn [slice_source_candidate]. now rewrite unwk_wk.
  - intros (witness & start & ->).
    exact (slice_source_candidate_based (cell k g A t u) C q' q witness start).
Qed.

Local Lemma based_test_complete H q w o :
  let displayed := based H (wk 1 w) (wk 1 q) (wk 1 o) in
  (match displayed with
  | coh _ _ (start :: _ :: witness :: _) =>
      over_last 1 witness && over_last 1 start &&
        eqtm displayed (based H witness (wk 1 q) start)
  | _ => false
  end) = true.
Proof.
  cbv zeta. unfold based, gencoh.
  repeat rewrite rev_app_distr. cbn [rev app].
  repeat rewrite rev_app_distr.
  apply andb_true_iff. split; [|apply eqtm_eq; reflexivity].
  apply andb_true_iff. split; apply over_last_iff; eexists; reflexivity.
Qed.

Lemma slice_right_test_iff A C q' q w :
  slice_right_test A C q' q w = true <-> right_base A C q' q w.
Proof.
  split; [apply SliceChecks.slice_right_test_sound|].
  destruct A as [|Xs T|k g A t u]; cbn [right_base slice_right_test].
  - intros (w' & o & ->). apply based_test_complete.
  - now intros ->; apply eqtm_eq.
  - intros (w' & o & ->). apply based_test_complete.
Qed.

Lemma slice_target_candidate_complete A C q' w :
  let c := followed A C q' in
  slice_target_candidate A (eqT (ty_of (hom_of c)) (term c) w) = Some q'.
Proof.
  cbv zeta. change (option_map (unwk 1)
    (nth_error (displayed_coherence_args (term (followed A C q')))
      (postcomposition_argument_index (view (wk_ty 1 A)))) = Some q').
  unfold followed. rewrite postcomposition_argument_exact. cbn [option_map]. now rewrite unwk_wk.
Qed.

Local Lemma ambient_weakened_parts hid vis t :
  over_ctx (total entry_size (vis ++ hid)) t ->
  exists u, over_ctx (total entry_size hid) u /\ wk (total entry_size vis) u = t.
Proof.
  intros [v <-].
  exists (wk (total entry_size hid) v).
  split; [now exists v|].
  now rewrite wk_add, PlacesAmbientSyntax.total_entry_size_app.
Qed.

Lemma raw_ambient_projection_sound hid Z vis S_ q :
  raw_ambient_projection_b hid Z vis S_ q = true ->
  lies_over hid Z vis S_ q.
Proof.
  unfold raw_ambient_projection_b. intros accepted.
  apply andb_true_iff in accepted as [checked projection].
  apply andb_true_iff in checked as [base source].
  apply over_last_iff in base.
  apply over_last_iff in source.
  apply over_last_iff in projection.
  destruct (ambient_weakened_parts _ _ _ source) as (A & A_over & <-).
  destruct (ambient_weakened_parts _ _ _ projection) as (p & p_over & <-).
  (* The unchecked list only witnesses the raw family-over rule. *)
  apply (lies_value hid Z vis
    (itself (core Z) (Fam Cocart After [A; A; A; A; A; A; p; A]))).
  - apply itself_ok, family_over; [now rewrite app_nil_l| |reflexivity].
    cbn [app]. repeat (constructor; [assumption|]). constructor.
  - reflexivity.
Qed.

Lemma slice_carrier_projection_iff hid Z vis i q :
  carrier_at vis i ->
  (slice_carrier_projection Z vis i = Some q <-> lies_over hid Z vis (var i) q).
Proof.
  intros carrier. apply is_carrier_iff in carrier.
  split.
  - destruct i as [|i]; [discriminate|].
    cbn [slice_carrier_projection]. rewrite carrier.
    destruct (nth_error (sg_ctx vis) i) as [A|] eqn:declaration; [|discriminate].
    destruct (eqty (wk_ty (S i) A) (maps [var (S i)] (core_at vis Z)))
      eqn:same; [|discriminate].
    intros [= <-]. apply lies_carrier with A; [now apply is_carrier_iff|exact declaration|now apply eqty_eq].
  - intro over.
    destruct (carrier_projection_lookup _ _ _ _ _ carrier over) as (j & A & -> & -> & lookup & type).
    cbn [slice_carrier_projection]. now rewrite carrier, lookup, type, (Logic.proj2 (eqty_eq _ _) eq_refl).
Qed.

Lemma slice_carrier_projection_carrier Z vis i p :
  slice_carrier_projection Z vis i = Some p -> carrier_at vis i.
Proof.
  intro accepted. apply is_carrier_iff. destruct i as [|i]; [discriminate accepted|].
  destruct (is_carrier vis (S i)) eqn:located; [reflexivity|].
  cbn [slice_carrier_projection] in accepted. now rewrite located in accepted.
Qed.

Lemma slice_carrier_projection_sound hid Z vis i p :
  slice_carrier_projection Z vis i = Some p ->
  lies_over hid Z vis (var i) p.
Proof.
  intro accepted.
  pose proof (slice_carrier_projection_carrier _ _ _ _ accepted) as carrier.
  exact (Logic.proj1 (slice_carrier_projection_iff hid Z vis i p carrier) accepted).
Qed.

Lemma demanded_projection_sound previous hid Z vis S_ q :
  signature_checks_sound previous ->
  demanded_projection previous hid Z vis S_ q = true ->
  lies_over hid Z vis S_ q.
Proof.
  intros sound. unfold demanded_projection. rewrite orb_true_iff.
  intros [ambient|known]; [now apply raw_ambient_projection_sound|].
  destruct (check_lies previous hid Z vis S_) as [p|] eqn:found; [|discriminate].
  apply eqtm_eq in known. subst p. now apply (check_lies_sound previous sound).
Qed.

Definition projection_test_sound (source : projection_test) : Prop :=
  forall hid Z vis S_ q, source hid Z vis S_ q = true -> lies_over hid Z vis S_ q.

Definition list_projection_test_sound (source : list_projection_test) : Prop :=
  forall hid Z vis Xs q, source hid Z vis Xs q = true -> list_over hid Z vis Xs q.

Local Lemma flat_map_duplicate_length {A B} (f : A -> B) xs :
  length (flat_map (fun j => [f j; f j]) xs) = 2 * length xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [flat_map app length]. rewrite IH. lia.
Qed.

Local Lemma disk_entry_count k :
  exists P, disk k = gen P 0 /\ length (entries P) = 2 * k + 2.
Proof.
  unfold disk. eexists. split; [reflexivity|].
  unfold sig, sig_with. rewrite PlacesAmbientSyntax.substitute_entries_direction,
    PlacesAmbientSyntax.substitute_entries_length.
  cbn [entries]. rewrite RuleWidths.fold_cons_length. cbn [length].
  rewrite length_app, flat_map_duplicate_length, length_seq. cbn [length]. lia.
Qed.

Local Lemma list_disk_projection_sound source hid Z vis flip S_ D q :
  projection_test_sound source ->
  list_disk_projection_b source hid Z vis flip S_ D q = true ->
  list_over hid Z vis (if flip then [D; S_] else [S_; D]) q.
Proof.
  intros sound. unfold list_disk_projection_b.
  destruct D as [| | | | | |P [|i]| | |]; try discriminate.
  intros accepted. apply andb_true_iff in accepted as [disk_eq accepted].
  destruct (hd_error (displayed_coherence_args q)) as [p|]; [|discriminate].
  apply andb_true_iff in accepted as [projection ready].
  apply eqtm_eq in disk_eq, projection.
  rewrite disk_eq, projection. apply over_disk, sound, ready.
Qed.

Local Lemma list_disk_projection_complete source hid Z vis flip S_ k p :
  source hid Z vis S_ p = true ->
  list_disk_projection_b source hid Z vis flip S_ (disk k)
    (list_proj flip S_ k (core_at vis Z) p) = true.
Proof.
  intro ready. destruct (disk_entry_count k) as (P & disk_eq & width).
  assert (dimension : (length (entries P) - 1) / 2 = k).
  { rewrite width. replace (2 * k + 2 - 1) with (1 + k * 2) by lia.
    rewrite Nat.div_add by lia. reflexivity. }
  rewrite disk_eq at 1. unfold list_disk_projection_b. rewrite dimension, <- disk_eq.
  apply andb_true_iff. split; [apply eqtm_eq; reflexivity|].
  assert (displayed : hd_error (displayed_coherence_args
    (list_proj flip S_ k (core_at vis Z) p)) = Some p).
  { unfold list_proj.
    change (nth_error (displayed_coherence_args
      (term (postc (map_cel (on_disk flip S_ k) S_
        (if flip then proj2 (disk k) S_ else proj1 S_ (disk k))) (core_at vis Z) p))) 0 = Some p).
    apply postcomposition_argument_exact. }
  rewrite displayed. apply andb_true_iff. split; [apply eqtm_eq; reflexivity|exact ready].
Qed.

Lemma displayed_list_projection_sound source :
  projection_test_sound source ->
  list_projection_test_sound (displayed_list_projection_b source).
Proof.
  intros sound hid Z vis Xs q accepted.
  destruct Xs as [|a [|b [|c tail]]]; try discriminate accepted.
  - apply over_one. exact (sound _ _ _ _ _ accepted).
  - cbn [displayed_list_projection_b] in accepted. apply orb_true_iff in accepted as [after|before].
    + exact (list_disk_projection_sound source hid Z vis false a b q sound after).
    + exact (list_disk_projection_sound source hid Z vis true b a q sound before).
Qed.

Lemma displayed_list_projection_complete source :
  (forall hid Z vis S_ q, lies_over hid Z vis S_ q -> source hid Z vis S_ q = true) ->
  forall hid Z vis Xs q, list_over hid Z vis Xs q ->
  displayed_list_projection_b source hid Z vis Xs q = true.
Proof.
  intros complete hid Z vis Xs q valid. destruct valid.
  - exact (complete _ _ _ _ _ H).
  - destruct flip; cbn [displayed_list_projection_b on_disk]; apply orb_true_iff; [right|left];
      apply list_disk_projection_complete, complete; exact H.
Qed.

Lemma first_comparison_b_sound sources hid Z vis es A w :
  list_projection_test_sound sources ->
  first_comparison_b sources hid Z vis es A w = true ->
  exists Xs i q q',
    base_type A = (Xs, var i) /\ carrier_at es i /\
    list_over hid Z (es ++ vis) Xs q /\ lies_over hid Z (es ++ vis) (var i) q' /\
    right_base A (core_at (es ++ vis) Z) q' q w.
Proof.
  intros sources_sound. unfold first_comparison_b.
  destruct (base_type A) as [Xs T] eqn:shape.
  destruct T as [i| | | | | | | | |]; try discriminate.
  cbn [fst snd].
  destruct (slice_source_candidate A w) as [q|] eqn:source; [|discriminate].
  destruct (slice_carrier_projection Z (es ++ vis) i) as [q'|] eqn:target; [|now rewrite andb_false_r].
  rewrite !andb_true_iff. intros [local [found right]].
  apply is_carrier_iff in local.
  assert (local_app : carrier_at (es ++ vis) i) by now apply CarrierProjectionStep.carrier_at_app.
  apply (Logic.proj1 (slice_carrier_projection_iff hid Z (es ++ vis) i q' local_app)) in target.
  apply slice_right_test_iff in right. exists Xs, i, q, q'.
  assert (over := sources_sound hid Z (es ++ vis) (fst (base_type A)) q).
  rewrite shape in over. exact (conj eq_refl (conj local (conj (over found) (conj target right)))).
Qed.

Lemma first_comparison_b_complete sources hid Z vis es A w Xs i q q' :
  base_type A = (Xs, var i) ->
  carrier_at es i ->
  lies_over hid Z (es ++ vis) (var i) q' ->
  right_base A (core_at (es ++ vis) Z) q' q w ->
  sources hid Z (es ++ vis) Xs q = true ->
  first_comparison_b sources hid Z vis es A w = true.
Proof.
  intros shape local target right source.
  assert (local_app : carrier_at (es ++ vis) i) by now apply CarrierProjectionStep.carrier_at_app.
  apply (Logic.proj2 (slice_carrier_projection_iff hid Z (es ++ vis) i q' local_app)) in target.
  unfold first_comparison_b. rewrite shape, (slice_source_candidate_complete _ _ _ _ _ right).
  cbn [fst snd]. apply is_carrier_iff in local. apply slice_right_test_iff in right.
  now rewrite local, target, source, right.
Qed.

Lemma last_comparison_b_sound sources target hid Z vis A comparison :
  list_projection_test_sound sources -> projection_test_sound target ->
  last_comparison_b sources target hid Z vis A comparison = true ->
  exists q q' w,
    let C := core_at vis Z in
    let c := followed A C q' in
    comparison = eqT (ty_of (hom_of c)) (term c) w /\
    list_over hid Z vis (fst (base_type A)) q /\
    lies_over hid Z vis (snd (base_type A)) q' /\
    right_base A C q' q w.
Proof.
  intros sources_sound target_sound. unfold last_comparison_b.
  destruct comparison as [| |k g B u w]; try discriminate.
  destruct k; try discriminate.
  destruct (slice_target_candidate A (cell Eq g B u w)) as [q'|] eqn:target_result; [|discriminate].
  destruct (slice_source_candidate A w) as [q|] eqn:source_result; [|discriminate].
  rewrite !andb_true_iff. intros [[[projection target_ok] displayed] right].
  apply eqty_eq in displayed. apply slice_right_test_iff in right.
  exists q, q', w. split; [exact displayed|].
  exact (conj (sources_sound _ _ _ _ _ projection) (conj (target_sound _ _ _ _ _ target_ok) right)).
Qed.

Lemma last_comparison_b_complete sources target hid Z vis A q q' w :
  let C := core_at vis Z in
  let c := followed A C q' in
  right_base A C q' q w ->
  sources hid Z vis (fst (base_type A)) q = true ->
  target hid Z vis (snd (base_type A)) q' = true ->
  last_comparison_b sources target hid Z vis A (eqT (ty_of (hom_of c)) (term c) w) = true.
Proof.
  intros C c right source target_ok.
  set (written := eqT (ty_of (hom_of c)) (term c) w).
  change ((match slice_target_candidate A written, slice_source_candidate A w with
  | Some target_projection, Some source_projection =>
      let h := followed A C target_projection in
      sources hid Z vis (fst (base_type A)) source_projection &&
      target hid Z vis (snd (base_type A)) target_projection &&
      eqty written (eqT (ty_of (hom_of h)) (term h) w) &&
      slice_right_test A C target_projection source_projection w
  | _, _ => false end) = true).
  assert (target_recovered : slice_target_candidate A written = Some q').
  { apply slice_target_candidate_complete. }
  rewrite target_recovered.
  rewrite (slice_source_candidate_complete _ _ _ _ _ right), source, target_ok.
  unfold written. rewrite (Logic.proj2 (eqty_eq _ _) eq_refl). now apply slice_right_test_iff.
Qed.

Lemma recovered_sliced_step_sound previous hid Z vis es :
  signature_checks_sound previous ->
  recovered_sliced_step previous hid Z vis es = true ->
  sliced hid Z vis es.
Proof.
  intros previous_sound. unfold recovered_sliced_step. rewrite orb_true_iff.
  intros [legacy|recovered]; [exact (sliced_step_sound previous previous_sound _ _ _ _ legacy)|].
  pose proof (demanded_projection_sound previous) as projection_sound.
  assert (source_sound : projection_test_sound (demanded_projection previous)).
  { intros hid' Z' vis' S_ q. now apply projection_sound. }
  pose proof (displayed_list_projection_sound _ source_sound) as list_sound.
  destruct es as [|entry es]; [discriminate recovered|].
  destruct es as [|preceding es].
  { now destruct entry. }
  destruct entry as [| | |comparison records|w| | | | | |]; try discriminate recovered;
    destruct preceding as [| | |A r| | | | | | |]; try discriminate recovered.
  - apply andb_true_iff in recovered as [comparison_ok tail].
    destruct (last_comparison_b_sound _ _ _ _ _ _ _ list_sound source_sound comparison_ok)
      as (q & q' & w & -> & sources & target & right).
    destruct (base_type A) as [Xs T] eqn:shape. eapply sliced_last;
      [eapply check_sliced_sound; eassumption|exact shape|exact sources|exact target|exact right].
  - apply andb_true_iff in recovered as [comparison_ok tail].
    destruct (first_comparison_b_sound _ _ _ _ _ _ _ list_sound comparison_ok)
      as (Xs & i & q & q' & shape & carrier & sources & target & right).
    eapply sliced_first;
      [eapply check_sliced_sound; eassumption|exact shape|exact carrier|exact sources|exact target|exact right].
Qed.

(* The ambient unary case does not need a projection search or fuel. *)
Theorem recover_ambient_unary_comparison previous hid Z vis es A w S_ i q q' :
  base_type A = ([S_], var i) ->
  carrier_at es i ->
  lies_over hid Z (es ++ vis) (var i) q' ->
  right_base A (core_at (es ++ vis) Z) q' q w ->
  over_ctx (total entry_size hid) (core Z) ->
  over_ctx (total entry_size ((es ++ vis) ++ hid)) S_ ->
  over_ctx (total entry_size ((es ++ vis) ++ hid)) q ->
  first_comparison_b (displayed_list_projection_b (demanded_projection previous))
    hid Z vis es A w = true.
Proof.
  intros shape carrier target right base source projection.
  apply (first_comparison_b_complete _ hid Z vis es A w [S_] i q q'); try assumption.
  cbn [displayed_list_projection_b]. unfold demanded_projection.
  apply orb_true_iff. left.
  unfold raw_ambient_projection_b.
  apply andb_true_iff. split.
  - apply andb_true_iff. split; now apply over_last_iff.
  - now apply over_last_iff.
Qed.

(* The candidates of a formed first slice are the actual typed projections
   extracted by the slice theorem, before any recursive shape check. *)
Theorem recover_formed_first_projections Σ Γ hid Z vis es A r w :
  definitions_ok Σ ->
  sliced hid Z vis (over w :: field A r :: es) ->
  all_entries FirstOnly vis hid (Some Z) (over w :: field A r :: es) ->
  derivable Σ (j_ctx (sg_ctx ((over w :: field A r :: es) ++ vis) ++ Γ)) ->
  exists Xs i q q',
    base_type A = (Xs, var i) /\
    slice_source_candidate A w = Some q /\
    slice_carrier_projection Z (es ++ vis) i = Some q' /\
    derivable Σ (j_tm (sg_ctx (es ++ vis) ++ Γ) q (maps Xs (core_at (es ++ vis) Z))) /\
    derivable Σ (j_tm (sg_ctx (es ++ vis) ++ Γ) q' (maps [var i] (core_at (es ++ vis) Z))).
Proof.
  intros checked sliced placed formed.
  pose proof (formed_slice_has_typed_projections Σ Γ hid Z vis _
    FirstOnly checked (or_introl eq_refl) sliced placed formed) as typed.
  inversion typed; subst; try contradiction.
  match goal with
  | shape : base_type A = (?Xs, var ?i),
    carrier : carrier_at es ?i,
    target : lies_over hid Z (es ++ vis) (var ?i) ?q',
    right : right_base A (core_at (es ++ vis) Z) ?q' ?q w |- _ =>
      exists Xs, i, q, q'; split; [exact shape|];
      split; [exact (slice_source_candidate_complete _ _ _ _ _ right)|];
      split; [|split; assumption];
      apply (Logic.proj2 (slice_carrier_projection_iff hid Z (es ++ vis) i q'
        (CarrierProjectionStep.carrier_at_app es vis i carrier)));
      exact target
  end.
Qed.

Theorem recover_formed_last_projections Σ Γ es A r r' Xs T C q q' w :
  let c := followed A C q' in
  let comparison := eqT (ty_of (hom_of c)) (term c) w in
  definitions_ok Σ ->
  of_maps A ->
  base_type A = (Xs, T) ->
  right_base A C q' q w ->
  derivable Σ (j_ctx (sg_ctx (field comparison r' :: field A r :: es) ++ Γ)) ->
  slice_source_candidate A w = Some q /\
  slice_target_candidate A comparison = Some q' /\
  derivable Σ (j_tm (sg_ctx es ++ Γ) q (maps Xs C)) /\
  derivable Σ (j_tm (sg_ctx es ++ Γ) q' (maps [T] C)).
Proof.
  intros c comparison checked maps base right formed.
  split; [exact (slice_source_candidate_complete _ _ _ _ _ right)|].
  split; [apply slice_target_candidate_complete|].
  exact (typed_last_displayed_projections Σ Γ es A r r' Xs T C q q' w
    checked maps base right formed).
Qed.

Local Lemma displayed_comma_sides_sound source hid Z vis N Q a x p :
  projection_test_sound source ->
  displayed_comma_sides_b source hid Z vis N Q a x p = true ->
  (fixed_in vis hid N /\ fixed_in vis hid Q /\ fixed_in vis hid a) \/
    (Q = core_at vis Z /\ x = p /\ lies_over hid Z vis N a).
Proof.
  intros sound permitted. unfold displayed_comma_sides_b in permitted.
  apply orb_true_iff in permitted as [fixed|fibre].
  - left. apply andb_true_iff in fixed as [bases a_fixed].
    apply andb_true_iff in bases as [N_fixed Q_fixed].
    repeat split; now apply fixed_in_b_sound.
  - right. apply andb_true_iff in fibre as [bases exact_a].
    apply andb_true_iff in bases as [base exact_x].
    apply eqtm_eq in base, exact_x.
    repeat split; [assumption|assumption|now apply sound].
Qed.

Lemma displayed_comma_projection_sound source :
  projection_test_sound source ->
  forall hid Z vis flip P demanded, displayed_comma_projection_b source hid Z vis flip P demanded = true ->
    lies_over hid Z vis (gen P 0) demanded.
Proof.
  intros sound hid Z vis flip P demanded.
  unfold displayed_comma_projection_b.
  destruct (comma_args flip P) as [[[[[[g N] X] Q] a] x]|] eqn:args; [|discriminate].
  destruct (displayed_coherence_args demanded) as [|p args']; [discriminate|].
  intros accepted. apply andb_true_iff in accepted as [endpoints permitted].
  apply andb_true_iff in endpoints as [displayed X_ok].
  apply eqtm_eq in displayed. apply comma_args_sound in args. subst demanded P.
  apply lies_comma; [now apply sound|].
  now apply (displayed_comma_sides_sound source hid Z vis N Q a x p sound).
Qed.

Local Lemma comma_args_complete flip g N X Q a x :
  comma_args flip (comma_ob_sg flip g N X Q a x) = Some (g, N, X, Q, a, x).
Proof.
  destruct flip.
  - change ((if eqsg (comma_ob_sg true g N X Q a x)
       (comma_ob_sg true g (unwk 2 (wk 2 N)) (unwk 1 (wk 1 X))
         (unwk 3 (wk 3 Q)) (unwk 3 (wk 3 a)) (unwk 3 (wk 3 x)))
       then Some (g, unwk 2 (wk 2 N), unwk 1 (wk 1 X), unwk 3 (wk 3 Q),
         unwk 3 (wk 3 a), unwk 3 (wk 3 x)) else None) = Some (g, N, X, Q, a, x)).
    now rewrite !unwk_wk, (Logic.proj2 (eqsg_eq _ _) eq_refl).
  - change ((if eqsg (comma_ob_sg false g N X Q a x)
       (comma_ob_sg false g (unwk 1 (wk 1 N)) (unwk 2 (wk 2 X))
         (unwk 3 (wk 3 Q)) (unwk 3 (wk 3 a)) (unwk 3 (wk 3 x)))
       then Some (g, unwk 1 (wk 1 N), unwk 2 (wk 2 X), unwk 3 (wk 3 Q),
         unwk 3 (wk 3 a), unwk 3 (wk 3 x)) else None) = Some (g, N, X, Q, a, x)).
    now rewrite !unwk_wk, (Logic.proj2 (eqsg_eq _ _) eq_refl).
Qed.

Local Lemma displayed_comma_sides_complete source hid Z vis N Q a x p :
  (fixed_in vis hid N /\ fixed_in vis hid Q /\ fixed_in vis hid a) \/
    (Q = core_at vis Z /\ x = p /\ source hid Z vis N a = true) ->
  displayed_comma_sides_b source hid Z vis N Q a x p = true.
Proof.
  intro permitted. unfold displayed_comma_sides_b.
  apply orb_true_iff. destruct permitted as [(N_fixed & Q_fixed & a_fixed)|(-> & -> & a_ok)].
  - left. apply andb_true_iff. split.
    + apply andb_true_iff. split; now apply over_last_iff.
    + now apply over_last_iff.
  - right. apply andb_true_iff. split; [|exact a_ok].
    apply andb_true_iff. split; apply eqtm_eq; reflexivity.
Qed.

Lemma displayed_comma_projection_complete source hid Z vis flip g N X Q a x p :
  let P := comma_ob_sg flip g N X Q a x in
  let C := core_at vis Z in
  source hid Z vis X p = true ->
  (fixed_in vis hid N /\ fixed_in vis hid Q /\ fixed_in vis hid a) \/
    (Q = C /\ x = p /\ source hid Z vis N a = true) ->
  displayed_comma_projection_b source hid Z vis flip P
    (thenm (gen P 0) X C (gen P (comma_leg flip)) p) = true.
Proof.
  intros P C X_ok permitted. unfold displayed_comma_projection_b.
  assert (decoded : comma_args flip P = Some (g, N, X, Q, a, x)) by apply comma_args_complete.
  rewrite decoded.
  change ((eqtm (thenm (gen P 0) X C (gen P (comma_leg flip)) p)
    (thenm (gen P 0) X C (gen P (comma_leg flip)) p) &&
    source hid Z vis X p &&
    displayed_comma_sides_b source hid Z vis N Q a x p) = true).
  rewrite (Logic.proj2 (eqtm_eq _ _) eq_refl), X_ok.
  now apply displayed_comma_sides_complete.
Qed.

Lemma ordinary_carrier_projection_sound source hid Z vis flip P demanded :
  projection_test_sound source ->
  ordinary_carrier_projection source hid Z vis flip P = Some demanded ->
  lies_over hid Z vis (gen P 0) demanded.
Proof.
  intros sound. unfold ordinary_carrier_projection.
  destruct (comma_args flip P) as [[[[[[g N] X] Q] a] x]|] eqn:shape; [|discriminate].
  destruct X as [i| | | | | | | | |]; try discriminate.
  destruct (slice_carrier_projection Z vis i) as [p|] eqn:companion; [|discriminate].
  destruct (displayed_comma_sides_b source hid Z vis N Q a x p) eqn:tested; [|discriminate].
  intros [= <-]. apply comma_args_sound in shape. subst P.
  apply lies_comma.
  - now apply slice_carrier_projection_sound.
  - now apply (displayed_comma_sides_sound source hid Z vis N Q a x p sound).
Qed.

Lemma ordinary_carrier_projection_complete source hid Z vis flip g i N Q a x q :
  let P := comma_ob_sg flip g N (var i) Q a x in
  (Q = core_at vis Z -> lies_over hid Z vis N a -> source hid Z vis N a = true) ->
  carrier_at vis i ->
  lies_over hid Z vis (gen P 0) q ->
  exists p, lies_over hid Z vis (var i) p /\
    ordinary_carrier_projection source hid Z vis flip P =
      Some (thenm (gen P 0) (var i) (core_at vis Z) (gen P (comma_leg flip)) p).
Proof.
  intros P search carrier over.
  assert (chosen : exists p, lies_over hid Z vis (var i) p /\
    ((fixed_in vis hid N /\ fixed_in vis hid Q /\ fixed_in vis hid a) \/
      (Q = core_at vis Z /\ x = p /\ lies_over hid Z vis N a))).
  { destruct (ordinary_carrier_comma_projection_origin hid Z vis flip g i N Q a x q
        (carrier_at_inside _ _ carrier) over)
      as [(p & x_projects & side & _)|(core & a_projects & x_projects & _)].
    - exists p. now split.
    - exists x. split; [exact x_projects|]. right. now repeat split. }
  destruct chosen as (p & x_projects & sides). exists p. split; [exact x_projects|].
  assert (ready : displayed_comma_sides_b source hid Z vis N Q a x p = true).
  { apply displayed_comma_sides_complete.
    destruct sides as [fixed|(same_core & same_x & a_projects)]; [now left|].
    right. repeat split; try assumption. now apply search. }
  unfold ordinary_carrier_projection.
  assert (decoded : comma_args flip P = Some (g, N, var i, Q, a, x)) by apply comma_args_complete.
  rewrite decoded, (Logic.proj2 (slice_carrier_projection_iff hid Z vis i p carrier) x_projects), ready.
  reflexivity.
Qed.
