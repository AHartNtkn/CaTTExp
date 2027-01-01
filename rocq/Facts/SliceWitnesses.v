(* Reflection for recovered projection candidates. *)
From Stdlib Require Import PeanoNat Lia.
From Stdlib Require Import List.
From CaTTExp.Checker Require Import SliceWitnesses.
From CaTTExp.Facts Require Import CarrierProjectionStep DisplayedSliceProjectionTyping Equality PlaceChecks PlaceDecoders
  PlacesAmbientCarrierWitness PlacesAmbientOrdinaryComma PlacesAmbientSyntax
  RuleWidths SignatureProjectionTyping SourceMap SourceSubstitution TypedSliceJudgments.
From CaTTExp.Facts Require Export RawProjectionChecks.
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
  split; [apply slice_right_test_sound|].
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
  unfold last_comparison_b; fold written.
  change ((match slice_source_candidate A w with
  | Some source_projection =>
      let matches target_projection :=
        let h := followed A C target_projection in
        if (if eqty written (eqT (ty_of (hom_of h)) (term h) w)
            then slice_right_test A C target_projection source_projection w else false)
        then target hid Z vis (snd (base_type A)) target_projection else false in
      if sources hid Z vis (fst (base_type A)) source_projection then
        if (match slice_target_candidate A written with
            | Some target_projection => matches target_projection
            | None => false
            end) then true
        else existsb (fun displayed => matches (unwk 1 displayed))
               (displayed_coherence_args (term c))
      else false
  | None => false
  end) = true).
  assert (target_recovered : slice_target_candidate A written = Some q').
  { apply slice_target_candidate_complete. }
  rewrite target_recovered, (slice_source_candidate_complete _ _ _ _ _ right), source.
  apply placement_if_or_true. left.
  change ((if (if eqty written written then slice_right_test A C q' q w else false)
           then target hid Z vis (snd (base_type A)) q' else false) = true).
  rewrite (Logic.proj2 (eqty_eq _ _) eq_refl).
  apply slice_right_test_iff in right. now rewrite right, target_ok.
Qed.

Theorem recover_raw_ambient_unary_comparison previous hid Z vis es A w S_ i q q' :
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
  apply placement_if_or_true. left.
  apply raw_ambient_projection_iff. now repeat split.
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
  apply placement_if_or_true. destruct permitted as [(N_fixed & Q_fixed & a_fixed)|(-> & -> & a_ok)].
  - left. apply placement_if_and_true. split.
    + apply placement_if_and_true. split; now apply over_last_iff.
    + now apply over_last_iff.
  - right. apply placement_if_and_true. split; [|exact a_ok].
    apply placement_if_and_true. split; apply eqtm_eq; reflexivity.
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

Lemma ordinary_carrier_projection_eventual (sources : nat -> projection_test) hid Z vis flip g i N Q a x q :
  let P := comma_ob_sg flip g N (var i) Q a x in
  (Q = core_at vis Z -> lies_over hid Z vis N a ->
    exists bound, forall fuel, bound <= fuel -> sources fuel hid Z vis N a = true) ->
  carrier_at vis i ->
  lies_over hid Z vis (gen P 0) q ->
  exists p bound, lies_over hid Z vis (var i) p /\
    forall fuel, bound <= fuel ->
    ordinary_carrier_projection (sources fuel) hid Z vis flip P =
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
  destruct chosen as (p & x_projects & sides).
  assert (cutoff : exists bound, forall fuel, bound <= fuel ->
    displayed_comma_sides_b (sources fuel) hid Z vis N Q a x p = true).
  { destruct sides as [fixed|(same_core & same_x & a_projects)].
    - exists 0. intros fuel _. now apply displayed_comma_sides_complete; left.
    - destruct (search same_core a_projects) as (bound & eventually).
      exists bound. intros fuel enough. apply displayed_comma_sides_complete.
      right. repeat split; try assumption. now apply eventually. }
  destruct cutoff as (bound & ready).
  exists p, bound. split; [exact x_projects|]. intros fuel enough.
  unfold ordinary_carrier_projection.
  assert (decoded : comma_args flip P = Some (g, N, var i, Q, a, x)) by apply comma_args_complete.
  rewrite decoded, (Logic.proj2 (slice_carrier_projection_iff hid Z vis i p carrier) x_projects), (ready fuel enough).
  reflexivity.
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
  assert (eventually : Q = core_at vis Z -> lies_over hid Z vis N a ->
    exists bound, forall fuel : nat, bound <= fuel -> source hid Z vis N a = true).
  { intros base projected. exists 0. intros fuel _. now apply search. }
  destruct (ordinary_carrier_projection_eventual (fun _ => source) hid Z vis flip g i N Q a x q
    eventually carrier over) as (p & bound & projected & selected).
  exists p. split; [exact projected|now apply (selected bound)].
Qed.
