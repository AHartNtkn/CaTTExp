(* Soundness of value recovery and of displayed slice projections. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import PullbackWitnesses.
From CaTTExp.Facts Require Import Equality PlaceChecks SignatureScope SourceSubstitution.

Definition value_origin hid Z N E p w : Prop :=
  star_term [] hid (Some Z) w /\ val_source w = N /\ val_total w = E /\ val_map w = p.

Local Lemma exact_value_origin_sound N E p w w' :
  exact_value_origin N E p w = Some w' ->
  w' = w /\ val_source w = N /\ val_total w = E /\ val_map w = p.
Proof.
  unfold exact_value_origin.
  destruct (eqtm N (val_source w) && eqtm E (val_total w) && eqtm p (val_map w))
    eqn:tested; [|discriminate].
  intros [= <-]. apply andb_true_iff in tested as [source_total map].
  apply andb_true_iff in source_total as [source total_eq].
  apply eqtm_eq in source, total_eq, map. now subst N E p.
Qed.

Local Lemma exact_value_origin_complete N E p w :
  val_source w = N -> val_total w = E -> val_map w = p ->
  exact_value_origin N E p w = Some w.
Proof.
  intros <- <- <-. unfold exact_value_origin.
  now rewrite !(Logic.proj2 (eqtm_eq _ _) eq_refl).
Qed.

Lemma displayed_family_origin_sound hid Z N E p F :
  displayed_family_origin hid N E p = Some F ->
  family_ok [] hid (Some Z) N F /\ fam_total F = E /\ fam_map F = p.
Proof.
  unfold displayed_family_origin.
  destruct N as [i| | | | | | | | |]; try discriminate.
  destruct (el_of hid i) as [actual|] eqn:family; [|discriminate].
  destruct (eqtm E (fam_total actual) && eqtm p (fam_map actual))
      eqn:matches; [|discriminate].
  intros [= <-]. apply andb_true_iff in matches as [total_eq map].
  apply eqtm_eq in total_eq, map. subst E p.
  split; [now apply family_el|now split].
Qed.

Lemma recover_recorded_family_origin_sound recover hid Z N E p F :
  (forall N' E' p' w, recover hid Z N' E' p' = Some w -> value_origin hid Z N' E' p' w) ->
  recover_recorded_family_origin recover hid Z N E p = Some F ->
  family_ok [] hid (Some Z) N F /\ fam_total F = E /\ fam_map F = p.
Proof.
  intros sound. unfold recover_recorded_family_origin.
  destruct (displayed_family_origin hid N E p) as [family|] eqn:direct.
  - intros [= <-]. exact (displayed_family_origin_sound hid Z N E p family direct).
  - destruct (recover hid Z N E p) as [w|] eqn:inner; [|discriminate].
    intros [= <-]. destruct (sound _ _ _ _ inner) as (placed & source & total_eq & map).
    split; [|now split].
    pose proof (family_value [] hid (Some Z) w ltac:(discriminate) placed) as candidate.
    cbn [total] in candidate.
    now rewrite wk_zero, SignatureScope.wk_value_zero, source in candidate.
Qed.

Local Lemma displayed_structure_origin_sound previous hid Z N E p w :
  signature_checks_sound previous ->
  displayed_structure_origin previous hid Z N E p = Some w ->
  value_origin hid Z N E p w.
Proof.
  intros sound. unfold displayed_structure_origin.
  destruct E as [| | | | | |P [|i]| | |]; try discriminate.
  destruct (core_arg N) as [Y|]; [|discriminate].
  destruct (exact_value_origin N (gen P 0) p (structure Y P)) as [found|] eqn:exact_match;
    [|discriminate].
  destruct (check_term previous [] hid (Some Z) found) eqn:checked; [|discriminate].
  intros [= <-].
  destruct (exact_value_origin_sound _ _ _ _ _ exact_match) as (-> & source & total_eq & map).
  split; [eapply check_term_sound; eassumption|now repeat split].
Qed.

Theorem recover_value_origin_sound previous fuel :
  signature_checks_sound previous ->
  forall hid Z N E p w, recover_value_origin fuel previous hid Z N E p = Some w ->
  value_origin hid Z N E p w.
Proof.
  intros sound. induction fuel as [|fuel IH]; intros hid Z N E p w; cbn [recover_value_origin].
  all: destruct (displayed_family_origin hid N E p) as [F|] eqn:direct.
  1,3: intro found; destruct (exact_value_origin_sound _ _ _ _ _ found)
    as (-> & source & total_eq & map); split; [|now repeat split];
    apply itself_ok; exact (Logic.proj1 (displayed_family_origin_sound hid Z N E p F direct)).
  all: destruct (displayed_structure_origin previous hid Z N E p) as [value|] eqn:structure_found.
  1,3: intros [= <-]; eapply displayed_structure_origin_sound; eassumption.
  - discriminate.
  - destruct E as [| | | | | |P [|i]| | |]; try discriminate.
    destruct (displayed_pullback_args P) as [[[[[T X] Y] map] arrow]|]; [|discriminate].
    destruct (eqtm N X && eqtm p (gen P 2)); [|discriminate].
    destruct (recover_recorded_family_origin (recover_value_origin fuel previous) hid Z Y T map)
      as [F|] eqn:family_found; [|discriminate].
    intro found. destruct (exact_value_origin_sound _ _ _ _ _ found) as (-> & source & total_eq & map_eq).
    split; [|now repeat split].
    apply pulled_ok. exact (Logic.proj1 (recover_recorded_family_origin_sound _ _ _ _ _ _ _
      (IH hid Z) family_found)).
Qed.

Local Lemma displayed_pullback_args_sound P E X N p t :
  displayed_pullback_args P = Some (E, X, N, p, t) ->
  P = pull_sg E X N p t.
Proof.
  unfold displayed_pullback_args.
  destruct (entries P) as [|e1 es]; [discriminate|].
  destruct e1 as [| | |A r| | | | | | |]; try discriminate.
  destruct A as [| |k g A left_cell right_cell]; try discriminate.
  destruct k; try discriminate.
  destruct A as [|Xs base|]; try discriminate.
  destruct es as [|e2 es]; [discriminate|].
  destruct e2 as [| | |B r'| | | | | | |]; try discriminate.
  destruct B as [|Ys source|]; try discriminate.
  destruct es as [|e3 es]; [discriminate|].
  destruct e3 as [| | |D r''| | | | | | |]; try discriminate.
  destruct D as [|Ws total_object|]; try discriminate.
  destruct es as [|e4 es]; [discriminate|].
  destruct e4; try discriminate.
  destruct es; try discriminate.
  destruct (hd_error (displayed_coherence_args left_cell)) as [map|]; try discriminate.
  destruct (hd_error (displayed_coherence_args right_cell)) as [arrow|]; try discriminate.
  match goal with
  | |- (if ?test then _ else _) = _ -> _ =>
      destruct test eqn:shape; [|discriminate]
  end.
  intro matched. injection matched as <- <- <- <- <-. now apply eqsg_eq.
Qed.

Local Lemma displayed_el_slice_origin hid Z N E p F :
  displayed_family_origin hid N E p = Some F ->
  slice_value_origin hid Z N E p.
Proof.
  unfold displayed_family_origin.
  destruct N as [i| | | | | | | | |]; try discriminate.
  destruct (el_of hid i) as [family|] eqn:found; [|discriminate].
  destruct (eqtm E (fam_total family) && eqtm p (fam_map family)) eqn:matched;
    [|discriminate].
  apply andb_true_iff in matched as [total map].
  apply eqtm_eq in total, map. subst E p.
  intros _. now apply slice_origin_el.
Qed.

Local Lemma displayed_structure_slice_origin previous hid Z N E p w :
  signature_checks_sound previous ->
  displayed_structure_origin previous hid Z N E p = Some w ->
  slice_value_origin hid Z N E p.
Proof.
  intros sound. unfold displayed_structure_origin.
  destruct E as [| | | | | |P [|i]| | |]; try discriminate.
  destruct (core_arg N) as [Y|]; [|discriminate].
  destruct (exact_value_origin N (gen P 0) p (structure Y P)) as [found|] eqn:matched;
    [|discriminate].
  destruct (check_term previous [] hid (Some Z) found) eqn:checked; [|discriminate].
  intros _. destruct (exact_value_origin_sound _ _ _ _ _ matched)
    as (-> & <- & _ & <-).
  apply slice_origin_structure. eapply check_term_sound; eassumption.
Qed.

Local Lemma recover_family_origin_sound recover hid Z N E p :
  (recover hid Z N E p = true -> slice_value_origin hid Z N E p) ->
  recover_family_origin recover hid Z N E p = true ->
  slice_value_origin hid Z N E p \/
  (over_ctx (total entry_size hid) N /\
   over_ctx (total entry_size hid) E /\ over_ctx (total entry_size hid) p).
Proof.
  intros sound. unfold recover_family_origin.
  rewrite orb_true_iff, !andb_true_iff, !over_last_iff.
  intros [[[base object] map]|recorded].
  - right. now repeat split.
  - left. now apply sound.
Qed.

Lemma recover_slice_value_origin_sound previous fuel :
  signature_checks_sound previous ->
  forall hid Z N E p, recover_slice_value_origin fuel previous hid Z N E p = true ->
  slice_value_origin hid Z N E p.
Proof.
  intros sound. induction fuel as [|fuel IH]; intros hid Z N E p;
    cbn [recover_slice_value_origin]; rewrite !orb_true_iff;
    intros [[el|structure]|pullback].
  all: try solve [
    destruct (displayed_family_origin hid N E p) eqn:found;
      [eapply displayed_el_slice_origin; exact found|discriminate el]
  ].
  all: try solve [
    destruct (displayed_structure_origin previous hid Z N E p) eqn:found;
      [eapply displayed_structure_slice_origin; eassumption|discriminate structure]
  ].
  - discriminate pullback.
  - destruct E as [| | | | | |P [|i]| | |]; try discriminate pullback.
    destruct (displayed_pullback_args P) as [[[[[T X] Y] map] arrow]|] eqn:displayed;
      [|discriminate pullback].
    apply andb_true_iff in pullback as [matches origin].
    apply andb_true_iff in matches as [source projection].
    apply eqtm_eq in source, projection.
    apply displayed_pullback_args_sound in displayed. subst N p P.
    apply slice_origin_pull.
    eapply recover_family_origin_sound; [apply IH|exact origin].
Qed.

Lemma demanded_value_projection_sound previous fuel hid Z vis S_ p :
  signature_checks_sound previous ->
  demanded_value_projection_b fuel previous hid Z vis S_ p = true ->
  lies_over hid Z vis S_ p.
Proof.
  intros sound. unfold demanded_value_projection_b.
  rewrite !andb_true_iff. intros [[source projection] origin].
  apply eqtm_eq in source, projection. rewrite <- source, <- projection.
  apply lies_value. now apply (recover_slice_value_origin_sound previous fuel sound).
Qed.

Local Lemma checked_total_candidate_sound previous hid Z E candidate :
  signature_checks_sound previous ->
  checked_total_candidate_b previous hid Z E candidate = true ->
  exists w, star_term [] hid (Some Z) w /\ E = val_total w.
Proof.
  intros sound. destruct candidate as [w|]; [|discriminate].
  cbn [checked_total_candidate_b]. rewrite andb_true_iff. intros [total checked].
  exists w. split; [now apply (check_term_sound previous sound)|now apply eqtm_eq].
Qed.

Lemma checked_value_total_sound previous fuel hid Z E :
  signature_checks_sound previous ->
  checked_value_total_b fuel previous hid Z E = true ->
  exists w, star_term [] hid (Some Z) w /\ E = val_total w.
Proof.
  intros sound. unfold checked_value_total_b. rewrite orb_true_iff.
  intros [known|displayed].
  - now apply (checked_total_candidate_sound previous hid Z E (value_of_total hid E) sound).
  - destruct E as [| | | | | |P [|i]| | |]; try discriminate.
    apply orb_true_iff in displayed as [structure_checked|displayed].
    + now apply (checked_total_candidate_sound previous hid Z (gen P 0) (value_of_structure P) sound).
    + destruct (displayed_pullback_args P) as [[[[[T X] N] p] f]|]; [|discriminate].
      destruct (recover_value_origin fuel previous hid Z X (gen P 0) (gen P 2))
        as [w|] eqn:found; [|discriminate].
      destruct (recover_value_origin_sound previous fuel sound _ _ _ _ _ _ found)
        as (placed & _ & total & _).
      now exists w.
Qed.

Lemma displayed_fixed_value_map_sound previous fuel hid Z vis E N p :
  signature_checks_sound previous ->
  displayed_fixed_value_map_b fuel previous hid Z vis E N p = true ->
  fixed_map vis hid (Some Z) E N p.
Proof.
  intros sound. unfold displayed_fixed_value_map_b.
  set (width := total entry_size vis).
  destruct (recover_value_origin fuel previous hid Z (unwk width N) (unwk width E) (unwk width p))
    as [w|] eqn:found; [|discriminate].
  rewrite !andb_true_iff. intros [[total source] map].
  apply eqtm_eq in total, source, map. subst E N p.
  apply fixed_map_total; [discriminate|].
  exact (Logic.proj1 (recover_value_origin_sound previous fuel sound _ _ _ _ _ _ found)).
Qed.

Lemma fixed_step_sound previous fuel :
  signature_checks_sound previous ->
  forall vis hid bz t, fixed_step previous fuel vis hid bz t = true -> fixed vis hid bz t.
Proof.
  intros sound vis hid bz t. unfold fixed_step. rewrite orb_true_iff.
  intros [over|relative].
  - apply fixed_over. now apply over_last_sound.
  - destruct bz as [Z|]; [|discriminate].
    apply andb_true_iff in relative as [weakening relative].
    set (width := total entry_size vis) in *.
    apply eqtm_eq in weakening.
    apply orb_true_iff in relative as [core_Z|total].
    + apply eqtm_eq in core_Z. rewrite <- weakening, core_Z. apply fixed_core.
    + destruct (checked_value_total_sound previous fuel hid Z (unwk width t) sound total)
        as (w & placed & same).
      rewrite <- weakening, same. apply fixed_total; [discriminate|exact placed].
Qed.
