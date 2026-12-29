(* Soundness and sufficient fuel for displayed recursive projections. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import RecursiveSliceWitnesses.
From CaTTExp.Facts Require Import Equality PlaceChecks PlaceDecoders PlacesAmbientSyntax.
From CaTTExp.Facts Require Import SignatureScope SliceWitnesses SourceSubstitution StarCommaWitnesses.

Local Lemma els_complete vis i F : el_of vis i = Some F -> In (i, F) (els vis).
Proof.
  intro family. unfold els. apply in_flat_map. exists i. split.
  - apply in_seq. split; [lia|].
    destruct (i <? total entry_size vis) eqn:bound; [now apply Nat.ltb_lt|].
    apply Nat.ltb_ge in bound. rewrite (el_of_outside vis i bound) in family. discriminate.
  - rewrite family. now left.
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

Lemma displayed_el_projection_complete source hid Z vis i F p :
  el_of vis i = Some F ->
  source hid Z vis (var i) p = true ->
  displayed_el_projection_b source hid Z vis (fam_total F)
    (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) p) = true.
Proof.
  intros family projected. unfold displayed_el_projection_b.
  change (existsb (fun '(j, G) => eqtm (fam_total F) (fam_total G) &&
    eqtm (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) p)
      (thenm (fam_total F) (var j) (core_at vis Z) (fam_map G) p) &&
    source hid Z vis (var j) p) (els vis) = true).
  apply existsb_exists. exists (i, F). split; [now apply els_complete|].
  cbn beta iota. repeat rewrite (Logic.proj2 (eqtm_eq _ _) eq_refl).
  exact projected.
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

Local Lemma demanded_carrier_sound :
  projection_test_sound (fun hid Z vis S_ p =>
    match S_ with
    | var i =>
        match slice_carrier_projection Z vis i with
        | Some q => eqtm p q
        | None => false
        end
    | _ => false
    end).
Proof.
  intros hid Z vis S_ p tested. destruct S_ as [i| | | | | | | | |]; try discriminate.
  destruct (slice_carrier_projection Z vis i) as [q|] eqn:declared; [|discriminate].
  apply eqtm_eq in tested. subst p. now apply slice_carrier_projection_sound.
Qed.

Lemma direct_demanded_projection_sound previous :
  signature_checks_sound previous -> projection_test_sound (direct_demanded_projection previous).
Proof.
  intro sound. unfold direct_demanded_projection.
  apply demanded_alternatives_sound.
  - intros hid Z vis S_ p tested. exact (demanded_projection_sound previous hid Z vis S_ p sound tested).
  - apply demanded_alternatives_sound; [apply demanded_identity_sound|apply demanded_carrier_sound].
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

Lemma displayed_comma_projection_either_complete source hid Z vis P p flip :
  displayed_comma_projection_b source hid Z vis flip P p = true \/
  displayed_star_comma_projection_b source hid Z vis flip P p = true ->
  displayed_comma_projection_either_b source hid Z vis P p = true.
Proof.
  intro chosen. unfold displayed_comma_projection_either_b.
  apply existsb_exists. exists flip. split; [destruct flip; cbn; auto|now apply orb_true_iff].
Qed.

Local Lemma displayed_projection_step_sound source :
  projection_test_sound source -> projection_test_sound (displayed_projection_step source).
Proof.
  intros sound hid Z vis S_ p tested. unfold displayed_projection_step in tested.
  apply orb_true_iff in tested as [el|comma].
  - now apply (displayed_el_projection_sound _ _ _ _ _ _ sound).
  - destruct S_ as [| | | | | |P [|i]| | |]; try discriminate comma.
    now apply (displayed_comma_projection_either_sound _ _ _ _ _ _ sound).
Qed.

Theorem recursive_demanded_projection_sound previous fuel :
  signature_checks_sound previous ->
  projection_test_sound (recursive_demanded_projection fuel previous).
Proof.
  intros sound. induction fuel as [|fuel IH].
  - change (projection_test_sound (fun hid Z vis S_ p =>
      direct_demanded_projection previous hid Z vis S_ p || false)).
    apply demanded_alternatives_sound; [now apply direct_demanded_projection_sound|].
    intros hid Z vis S_ p. discriminate.
  - change (projection_test_sound (fun hid Z vis S_ p =>
      direct_demanded_projection previous hid Z vis S_ p ||
      displayed_projection_step (recursive_demanded_projection fuel previous) hid Z vis S_ p)).
    apply demanded_alternatives_sound; [now apply direct_demanded_projection_sound|].
    now apply displayed_projection_step_sound.
Qed.

(* This captures the raw provenance whose projection is displayed at each
   recursive step. In particular it excludes nested structure placement
   and the pulled or structure cases of lies_value. *)
Inductive displayed_projection_origin hid Z vis : tm -> tm -> Prop :=
| origin_ambient S_ p :
    over_ctx (total entry_size hid) (core Z) ->
    over_ctx (total entry_size (vis ++ hid)) S_ ->
    over_ctx (total entry_size (vis ++ hid)) p ->
    displayed_projection_origin hid Z vis S_ p
| origin_core :
    displayed_projection_origin hid Z vis (core_at vis Z) (id_ob (core_at vis Z))
| origin_carrier i p :
    carrier_at vis i -> lies_over hid Z vis (var i) p ->
    displayed_projection_origin hid Z vis (var i) p
| origin_el i F p :
    el_of vis i = Some F -> displayed_projection_origin hid Z vis (var i) p ->
    displayed_projection_origin hid Z vis (fam_total F)
      (thenm (fam_total F) (var i) (core_at vis Z) (fam_map F) p)
| origin_fixed_comma flip g N X Q a x p :
    fixed_in vis hid N -> fixed_in vis hid Q -> fixed_in vis hid a ->
    displayed_projection_origin hid Z vis X p ->
    let P := comma_ob_sg flip g N X Q a x in
    displayed_projection_origin hid Z vis (gen P 0)
      (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) p)
| origin_fibre_comma flip g N X a p :
    displayed_projection_origin hid Z vis X p ->
    displayed_projection_origin hid Z vis N a ->
    let C := core_at vis Z in let P := comma_ob_sg flip g N X C a p in
    displayed_projection_origin hid Z vis (gen P 0)
      (thenm (gen P 0) X C (gen P (comma_leg flip)) p)
| origin_star_comma flip N X F x M G r p :
    fixed_in vis hid N -> displayed_projection_origin hid Z vis X p ->
    let P := star_comma_sg flip N X F x M G r in
    displayed_projection_origin hid Z vis (gen P 0)
      (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) p).

Local Lemma recursive_demanded_projection_direct previous fuel hid Z vis S_ p :
  direct_demanded_projection previous hid Z vis S_ p = true ->
  recursive_demanded_projection fuel previous hid Z vis S_ p = true.
Proof. destruct fuel; cbn [recursive_demanded_projection]; now intros ->. Qed.

Theorem recursive_demanded_projection_complete previous hid Z vis S_ p :
  displayed_projection_origin hid Z vis S_ p ->
  exists bound, forall fuel, bound <= fuel ->
    recursive_demanded_projection fuel previous hid Z vis S_ p = true.
Proof.
  intros origin. induction origin as
    [S_ p base ambient projected| |i p carrier raw|i F p family source [bound source_ok]
    |flip g N X Q a x p N_fixed Q_fixed a_fixed source [bound source_ok]
    |flip g N X a p source [source_bound source_ok] leg [leg_bound leg_ok]
    |flip N X F x M G r p fixed source [bound source_ok]].
  - exists 0. intros fuel _.
    apply recursive_demanded_projection_direct.
    unfold direct_demanded_projection, demanded_projection.
    do 2 (apply orb_true_iff; left).
    apply andb_true_iff. split.
    + apply andb_true_iff. split; now apply over_last_iff.
    + now apply over_last_iff.
  - exists 0. intros fuel _.
    apply recursive_demanded_projection_direct.
    unfold direct_demanded_projection. apply orb_true_iff. right.
    apply orb_true_iff. left. apply andb_true_iff. split; apply eqtm_eq; reflexivity.
  - exists 0. intros fuel _.
    apply recursive_demanded_projection_direct.
    unfold direct_demanded_projection. apply orb_true_iff. right.
    apply orb_true_iff. right.
    rewrite (Logic.proj2 (slice_carrier_projection_iff hid Z vis i p carrier) raw).
    now apply eqtm_eq.
  - exists (S bound). intros [|fuel] enough; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply orb_true_iff. right.
    apply orb_true_iff. left. apply displayed_el_projection_complete; [exact family|].
    apply source_ok. lia.
  - exists (S bound). intros [|fuel] enough; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply orb_true_iff. right.
    apply orb_true_iff. right. apply displayed_comma_projection_either_complete with (flip := flip).
    left. apply displayed_comma_projection_complete.
    + apply source_ok. lia.
    + left. now repeat split.
  - exists (S (Nat.max source_bound leg_bound)). intros [|fuel] enough; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply orb_true_iff. right.
    apply orb_true_iff. right. apply displayed_comma_projection_either_complete with (flip := flip).
    left. apply displayed_comma_projection_complete.
    + apply source_ok. lia.
    + right. repeat split. apply leg_ok. lia.
  - exists (S bound). intros [|fuel] enough; [lia|].
    cbn [recursive_demanded_projection displayed_projection_step]. apply orb_true_iff. right.
    apply orb_true_iff. right. apply displayed_comma_projection_either_complete with (flip := flip).
    right. apply displayed_star_comma_projection_complete; [|exact fixed].
    apply source_ok. lia.
Qed.

(* An ordinary family over the core with all its parts over the ambient
   context uses precisely the ambient leaf of the recursive search. *)
Lemma ambient_itself_projection_origin hid Z vis v side G :
  star_term [] hid (Some Z) (itself (core Z) (Fam v side G)) ->
  displayed_projection_origin hid Z vis
    (wk (total entry_size vis) (part_of G 0))
    (wk (total entry_size vis) (part_of G 1)).
Proof.
  intro placed.
  assert (family : family_ok [] hid (Some Z) (core Z) (Fam v side G))
    by now inversion placed.
  inversion family; subst; try discriminate.
  assert (width : length G = fib_size) by assumption.
  assert (parts : Forall (over_ctx (total entry_size hid)) G) by assumption.
  assert (weaken : forall t, over_ctx (total entry_size hid) t ->
    over_ctx (total entry_size (vis ++ hid)) (wk (total entry_size vis) t)).
  { intros t [u <-]. exists u.
    now rewrite wk_add, PlacesAmbientSyntax.total_entry_size_app. }
  assert (component : forall j, j <= 1 -> over_ctx (total entry_size hid) (part_of G j)).
  { intros j small. unfold part_of. apply Forall_forall with (x := nth (7 - j) G (var 0)) in parts;
      [exact parts|].
    apply nth_In. unfold fib_size in width. lia. }
  apply origin_ambient; [assumption|apply weaken, component; lia|apply weaken, component; lia].
Qed.

(* A direct Val wrapper has no effect on the displayed total and map.
   At an empty visible prefix it also preserves placement over the core. *)
Lemma itself_val_over_core_iff hid Z w :
  star_term [] hid (Some Z) (itself (core Z) (Val w)) <->
  star_term [] hid (Some Z) w /\ val_source w = core Z.
Proof.
  split.
  - intro placed.
    assert (family : family_ok [] hid (Some Z) (core Z) (Val w))
      by now inversion placed.
    inversion family; subst; try discriminate.
    unfold k. cbn [total].
    rewrite SignatureScope.wk_value_zero, wk_zero.
    split; [assumption|reflexivity].
  - intros [placed source].
    apply itself_ok.
    pose proof (family_value [] hid (Some Z) w ltac:(discriminate) placed) as family.
    cbn [total] in family. rewrite wk_zero, SignatureScope.wk_value_zero, source in family.
    exact family.
Qed.
