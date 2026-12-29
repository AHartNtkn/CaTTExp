(* Soundness of exact projection demands and projection selection. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import RecursiveSliceWitnesses.
From CaTTExp.Facts Require Import CarrierProjectionStep Equality PlaceChecks PlaceDecoders
  PlacesAmbientCarrierWitness PlacesAmbientSyntax PullbackWitnesses SourceMap SourceSubstitution.

Local Lemma based_test_sound H q w :
  (match w with
  | coh _ _ (o :: _ :: w' :: _) => over_last 1 w' && over_last 1 o && eqtm w (based H w' q o)
  | _ => false end) = true ->
  exists w' o, w = based H (wk 1 w') q (wk 1 o).
Proof.
  destruct w as [|D B [|o [|t [|w' ws]]]| | | | | | | |]; try discriminate.
  rewrite !andb_true_iff. intros [[earlier_cell earlier_start] same]. apply eqtm_eq in same.
  apply over_last_sound in earlier_cell as [cell <-]. apply over_last_sound in earlier_start as [start <-].
  now exists cell, start.
Qed.

Lemma slice_right_test_sound A C q' q w :
  slice_right_test A C q' q w = true -> right_base A C q' q w.
Proof.
  destruct A.
  - exact (based_test_sound (hom_of (followed star C q')) (wk 1 q) w).
  - apply eqtm_eq.
  - exact (based_test_sound (hom_of (followed (cell k g A t u) C q')) (wk 1 q) w).
Qed.

(* The declarative relation still permits this ambient leaf. This test
   records the missing evidence in the raw relation and is used only in proofs. *)
Definition raw_ambient_projection_b hid Z vis S_ q : bool :=
  let width := total entry_size (vis ++ hid) in
  over_last (total entry_size hid) (core Z) &&
  over_last width S_ && over_last width q.

Definition raw_demanded_projection previous : projection_test :=
  fun hid Z vis S_ q =>
    raw_ambient_projection_b hid Z vis S_ q ||
    demanded_projection previous hid Z vis S_ q.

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
  intros sound. unfold demanded_projection. intro known.
  destruct (check_lies previous hid Z vis S_) as [p|] eqn:found; [|discriminate].
  apply eqtm_eq in known. subst p. now apply (check_lies_sound previous sound).
Qed.

Definition projection_test_sound (source : projection_test) : Prop :=
  forall hid Z vis S_ q, source hid Z vis S_ q = true -> lies_over hid Z vis S_ q.

Definition list_projection_test_sound (source : list_projection_test) : Prop :=
  forall hid Z vis Xs q, source hid Z vis Xs q = true -> list_over hid Z vis Xs q.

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
  apply slice_right_test_sound in right. exists Xs, i, q, q'.
  assert (over := sources_sound hid Z (es ++ vis) (fst (base_type A)) q).
  rewrite shape in over. exact (conj eq_refl (conj local (conj (over found) (conj target right)))).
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
  destruct (slice_source_candidate A w) as [q|] eqn:source_result; [|discriminate].
  rewrite andb_true_iff, orb_true_iff. intros [projection choice].
  assert (exists q',
    let c := followed A (core_at vis Z) q' in
    eqty (cell Eq g B u w) (eqT (ty_of (hom_of c)) (term c) w) &&
    slice_right_test A (core_at vis Z) q' q w &&
    target hid Z vis (snd (base_type A)) q' = true) as (q' & matched).
  {
    destruct choice as [canonical|displayed].
    - destruct (slice_target_candidate A (cell Eq g B u w)) as [q'|] eqn:target_result;
        [now exists q'|discriminate].
    - apply existsb_exists in displayed as (p & _ & matched).
      now exists (unwk 1 p).
  }
  apply andb_true_iff in matched as [comparison_ok target_ok].
  apply andb_true_iff in comparison_ok as [displayed right].
  apply eqty_eq in displayed. apply slice_right_test_sound in right.
  exists q, q', w. split; [exact displayed|].
  exact (conj (sources_sound _ _ _ _ _ projection) (conj (target_sound _ _ _ _ _ target_ok) right)).
Qed.

Lemma displayed_comma_sides_sound source hid Z vis N Q a x p :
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

Lemma displayed_star_comma_args_sound flip P direction N X :
  displayed_star_comma_args flip P = Some (direction, N, X) ->
  exists F x M G r, P = star_comma_sg direction N X F x M G r.
Proof.
  unfold displayed_star_comma_args.
  destruct (entries P) as [|e1 es]; [discriminate|].
  destruct e1 as [| | | | | | |k F G r bs| | |]; try discriminate.
  destruct k; try discriminate.
  destruct bs; try discriminate.
  destruct es as [|e2 es]; [discriminate|].
  destruct e2 as [| | |A s| | | | | | |]; try discriminate.
  destruct A as [|Ys second|]; try discriminate.
  destruct es as [|e3 es]; [discriminate|].
  destruct e3 as [| | |B t| | | | | | |]; try discriminate.
  destruct B as [|Xs first|]; try discriminate.
  destruct es as [|e4 es]; [discriminate|].
  destruct e4; try discriminate.
  destruct es; try discriminate.
  destruct flip; cbn [option_map];
    match goal with
    | |- context [star_comma_at ?P ?Y ?r ?flip ?U ?V] =>
        destruct (star_comma_at P Y r flip U V)
          as [[[[[[direction' N'] F'] x] M] G']|] eqn:decoded; [|discriminate]
    end;
    intros [= <- <- <-]; exists F', x, M, G', r;
    exact (PlaceDecoders.star_comma_at_sound _ _ _ _ _ _ _ decoded).
Qed.

Lemma displayed_star_comma_projection_sound source hid Z vis flip P demanded :
  projection_test_sound source ->
  displayed_star_comma_projection_b source hid Z vis flip P demanded = true ->
  lies_over hid Z vis (gen P 0) demanded.
Proof.
  intros sound. unfold displayed_star_comma_projection_b.
  destruct (displayed_star_comma_args flip P) as [[[direction N] X]|] eqn:decoded; [|discriminate].
  destruct (hd_error (displayed_coherence_args demanded)) as [p|]; [|discriminate].
  rewrite !andb_true_iff. intros [[exact_demand source_ok] fixed].
  apply eqtm_eq in exact_demand. subst demanded.
  apply displayed_star_comma_args_sound in decoded as (F & x & M & G & r & ->).
  apply lies_star_comma; [now apply sound|now apply fixed_in_b_sound].
Qed.

Lemma star_carrier_projection_sound hid Z vis flip P demanded :
  star_carrier_projection hid Z vis flip P = Some demanded ->
  lies_over hid Z vis (gen P 0) demanded.
Proof.
  unfold star_carrier_projection.
  destruct (displayed_star_comma_args flip P) as [[[direction N] X]|] eqn:decoded; [|discriminate].
  destruct X as [i| | | | | | | | |]; try discriminate.
  destruct (fixed_in_b vis hid N) eqn:fixed; [|discriminate].
  destruct (slice_carrier_projection Z vis i) as [p|] eqn:source; [|discriminate].
  intros [= <-]. apply displayed_star_comma_args_sound in decoded as (F & x & M & G & r & ->).
  apply lies_star_comma; [exact (slice_carrier_projection_sound hid Z vis i p source)|now apply fixed_in_b_sound].
Qed.

Lemma displayed_el_projection_sound source hid Z vis S_ p :
  projection_test_sound source ->
  displayed_el_projection_b source hid Z vis S_ p = true ->
  lies_over hid Z vis S_ p.
Proof.
  intros sound. unfold displayed_el_projection_b.
  destruct (hd_error (displayed_coherence_args p)) as [q|]; [|discriminate].
  rewrite existsb_exists. intros [[i F] [family checked]].
  apply els_sound in family. cbn beta iota in checked.
  apply andb_true_iff in checked as [outer recursive].
  apply andb_true_iff in outer as [total demanded].
  apply eqtm_eq in total, demanded. subst p S_.
  apply lies_el; [exact family|now apply sound].
Qed.

Local Lemma demanded_alternatives_sound left right :
  projection_test_sound left -> projection_test_sound right ->
  projection_test_sound (fun hid Z vis S_ p =>
    left hid Z vis S_ p || right hid Z vis S_ p).
Proof.
  intros left_ok right_ok hid Z vis S_ p tested.
  apply orb_true_iff in tested as [tested|tested].
  - now apply left_ok.
  - now apply right_ok.
Qed.

Local Lemma demanded_identity_sound :
  projection_test_sound (fun hid Z vis S_ p =>
    eqtm S_ (core_at vis Z) && eqtm p (id_ob (core_at vis Z))).
Proof.
  intros hid Z vis S_ p tested. apply andb_true_iff in tested as [at_core exact_map].
  apply eqtm_eq in at_core, exact_map. subst S_ p. apply lies_core.
Qed.

Local Lemma demanded_carrier_or_structure_sound previous :
  signature_checks_sound previous ->
  projection_test_sound (fun hid Z vis S_ p =>
    match S_ with
    | var i =>
        match slice_carrier_projection Z vis i with
        | Some q => eqtm p q
        | None => false
        end
    | gen P 0 => eqtm p (gen P 1) && structure_projection_b previous hid Z vis P
    | _ => false
    end).
Proof.
  intros sound hid Z vis S_ p tested.
  destruct S_ as [i| | | | | |P [|j]| | |]; try discriminate.
  - destruct (slice_carrier_projection Z vis i) as [q|] eqn:declared; [|discriminate].
    apply eqtm_eq in tested. subst p. now apply slice_carrier_projection_sound.
  - apply andb_true_iff in tested as [map structure].
    apply eqtm_eq in map. subst p. now apply (structure_projection_b_sound previous hid Z vis P sound).
Qed.

Lemma direct_demanded_projection_sound previous :
  signature_checks_sound previous -> projection_test_sound (direct_demanded_projection previous).
Proof.
  intro sound. unfold direct_demanded_projection.
  apply demanded_alternatives_sound.
  - intros hid Z vis S_ p tested. exact (demanded_projection_sound previous hid Z vis S_ p sound tested).
  - apply demanded_alternatives_sound; [apply demanded_identity_sound|now apply demanded_carrier_or_structure_sound].
Qed.

Lemma displayed_comma_projection_either_sound source hid Z vis P p :
  projection_test_sound source ->
  displayed_comma_projection_either_b source hid Z vis P p = true ->
  lies_over hid Z vis (gen P 0) p.
Proof.
  intros sound. unfold displayed_comma_projection_either_b.
  rewrite existsb_exists. intros (flip & _ & tested).
  apply orb_true_iff in tested as [ordinary|star].
  - now apply (displayed_comma_projection_sound source sound hid Z vis flip).
  - now apply (displayed_star_comma_projection_sound source hid Z vis flip).
Qed.

Local Lemma displayed_disk_projection_at_sound source hid Z vis flip P S_ D demanded :
  projection_test_sound source ->
  displayed_disk_projection_at_b source hid Z vis flip P S_ D demanded = true ->
  lies_over hid Z vis (gen P 0) demanded.
Proof.
  intros sound. unfold displayed_disk_projection_at_b.
  destruct D as [| | | | | |Q [|i]| | |]; try discriminate.
  destruct (disk_lift_source_candidate demanded) as [p|]; [|discriminate].
  rewrite !andb_true_iff. intros [[tensor_eq projected] checked].
  apply eqtm_eq in tensor_eq, projected. rewrite tensor_eq, projected.
  apply lies_disk. now apply sound.
Qed.

Lemma displayed_disk_projection_sound source hid Z vis P demanded :
  projection_test_sound source ->
  displayed_disk_projection_b source hid Z vis P demanded = true ->
  lies_over hid Z vis (gen P 0) demanded.
Proof.
  intros sound. unfold displayed_disk_projection_b.
  destruct (entries P) as [|e es]; [discriminate|].
  destruct e as [| | |[|Xs T|] records| | | | | | |]; try discriminate.
  destruct Xs as [|left [|right [|x rest]]]; try discriminate.
  destruct es as [|e es]; [discriminate|].
  destruct e, es; try discriminate.
  rewrite orb_true_iff. intros [normal|flipped].
  - exact (displayed_disk_projection_at_sound _ _ _ _ _ _ _ _ _ sound normal).
  - exact (displayed_disk_projection_at_sound _ _ _ _ _ _ _ _ _ sound flipped).
Qed.

Local Lemma displayed_projection_step_sound source :
  projection_test_sound source -> projection_test_sound (displayed_projection_step source).
Proof.
  intros sound hid Z vis S_ p tested. unfold displayed_projection_step in tested.
  apply orb_true_iff in tested as [el|comma].
  - now apply (displayed_el_projection_sound _ _ _ _ _ _ sound).
  - destruct S_ as [| | | | | |P [|i]| | |]; try discriminate comma.
    apply orb_true_iff in comma as [comma|disk].
    + now apply (displayed_comma_projection_either_sound _ _ _ _ _ _ sound).
    + now apply (displayed_disk_projection_sound _ _ _ _ _ _ sound).
Qed.

Theorem recursive_demanded_projection_sound previous fuel :
  signature_checks_sound previous ->
  projection_test_sound (recursive_demanded_projection fuel previous).
Proof.
  intros sound. induction fuel as [|fuel IH].
  - change (projection_test_sound (fun hid Z vis S_ p =>
      direct_demanded_projection previous hid Z vis S_ p ||
        (demanded_value_projection_b 0 previous hid Z vis S_ p || false))).
    apply demanded_alternatives_sound; [now apply direct_demanded_projection_sound|].
    apply demanded_alternatives_sound.
    + intros hid Z vis S_ p checked. now apply (demanded_value_projection_sound previous 0).
    + intros hid Z vis S_ p. discriminate.
  - change (projection_test_sound (fun hid Z vis S_ p =>
      direct_demanded_projection previous hid Z vis S_ p ||
        (demanded_value_projection_b (S fuel) previous hid Z vis S_ p ||
         displayed_projection_step (recursive_demanded_projection fuel previous) hid Z vis S_ p))).
    apply demanded_alternatives_sound; [now apply direct_demanded_projection_sound|].
    apply demanded_alternatives_sound.
    + intros hid Z vis S_ p checked. now apply (demanded_value_projection_sound previous (S fuel)).
    + now apply displayed_projection_step_sound.
Qed.

Lemma choose_projection_rule (valid : tm -> Prop) found other q :
  (forall p, found = Some p -> valid p) ->
  (forall p, other tt = Some p -> valid p) ->
  choose_projection found other = Some q -> valid q.
Proof.
  intros first later. destruct found as [p|]; cbn [choose_projection].
  - intros [= <-]. now apply first.
  - apply later.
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
