(* Soundness of value recovery and of displayed slice projections. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Checker Require Import PullbackWitnesses.
From CaTTExp.Facts Require Import FreeVariableTestsCorrect.
From CaTTExp.Facts Require Import Equality PlaceChecks PlaceDecoders SignatureScope SourceSubstitution.

Local Lemma exact_value_origin_sound N E p w w' :
  exact_value_origin N E p w = Some w' ->
  w' = w /\ val_source w = N /\ val_total w = E /\ val_map w = p.
Proof.
  unfold exact_value_origin. placement_booleans.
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
  intros <- <- <-. unfold exact_value_origin. placement_booleans.
  now rewrite !(Logic.proj2 (eqtm_eq _ _) eq_refl).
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

Lemma displayed_family_origin_lookup hid N E p F :
  displayed_family_origin hid N E p = Some F ->
  exists i, N = var i /\ el_of hid i = Some F /\ E = fam_total F /\ p = fam_map F.
Proof.
  unfold displayed_family_origin. placement_booleans.
  destruct N as [i| | | | | | | | |]; try discriminate.
  destruct (el_of hid i) as [family|] eqn:found; [|discriminate].
  placement_booleans.
  destruct (eqtm E (fam_total family) && eqtm p (fam_map family)) eqn:matched;
    [|discriminate].
  apply andb_true_iff in matched as [total map].
  apply eqtm_eq in total, map.
  intros [= <-]. now exists i.
Qed.

Local Lemma displayed_el_slice_origin hid Z N E p F :
  displayed_family_origin hid N E p = Some F ->
  slice_value_origin hid Z N E p.
Proof.
  intros found. apply displayed_family_origin_lookup in found as (i & -> & declared & -> & ->).
  now apply slice_origin_el.
Qed.

Lemma displayed_structure_origin_data previous hid Z N E p w :
  displayed_structure_origin previous hid Z N E p = Some w ->
  exists Y P, w = structure Y P /\ N = val_source w /\
    E = gen P 0 /\ p = gen P 1 /\ check_term previous [] hid (Some Z) w = true.
Proof.
  unfold displayed_structure_origin.
  destruct E as [| | | | | |P [|i]| | |]; try discriminate.
  destruct (core_arg N) as [Y|]; [|discriminate].
  destruct (exact_value_origin N (gen P 0) p (structure Y P)) as [found|] eqn:matched;
    [|discriminate].
  destruct (check_term previous [] hid (Some Z) found) eqn:checked; [|discriminate].
  intros [= <-]. destruct (exact_value_origin_sound _ _ _ _ _ matched) as (-> & <- & _ & <-).
  now exists Y, P.
Qed.

Local Lemma displayed_structure_slice_origin previous hid Z N E p w :
  signature_checks_sound previous ->
  displayed_structure_origin previous hid Z N E p = Some w ->
  slice_value_origin hid Z N E p.
Proof.
  intros sound result.
  apply displayed_structure_origin_data in result as (Y & P & -> & -> & -> & -> & checked).
  apply slice_origin_structure. eapply check_term_sound; eassumption.
Qed.

Local Lemma recover_family_origin_sound recover hid Z N E p :
  (recover hid Z N E p = true -> slice_value_origin hid Z N E p) ->
  recover_family_origin recover hid Z N E p = true ->
  slice_value_origin hid Z N E p \/
  (over_ctx (total entry_size hid) N /\
   over_ctx (total entry_size hid) E /\ over_ctx (total entry_size hid) p).
Proof.
  intros sound. unfold recover_family_origin. placement_booleans.
  placement_booleans; rewrite orb_true_iff, !andb_true_iff, !over_last_iff.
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
    cbn [recover_slice_value_origin]; placement_booleans; rewrite !orb_true_iff;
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
  placement_booleans; rewrite !andb_true_iff. intros [[source projection] origin].
  apply eqtm_eq in source, projection. rewrite <- source, <- projection.
  apply lies_value. now apply (recover_slice_value_origin_sound previous fuel sound).
Qed.

Local Lemma decoded_structure_total P w :
  value_of_structure P = Some w -> exists Y, w = structure Y P.
Proof.
  unfold value_of_structure, structure_from_reversed_entries.
  intro decoded. destruct (rev (entries P)) as [|e [|f rest]]; [discriminate decoded| |].
  - destruct e; discriminate decoded.
  - destruct f as [|B| |A r| | | | | | |]; destruct e; try discriminate decoded.
    all: try (destruct A as [|inputs B|]; try discriminate decoded).
    all: unfold structure_over in decoded;
      destruct (core_arg (unwk 1 B)) as [Y|]; [|discriminate decoded];
      now injection decoded as <-; exists Y.
Qed.

Local Lemma checked_total_structure_sound previous hid Z P :
  signature_checks_sound previous ->
  checked_total_candidate_b previous hid Z (gen P 0) (value_of_structure P) = true ->
  exists N p, slice_value_origin hid Z N (gen P 0) p.
Proof.
  intros sound.
  destruct (value_of_structure P) as [w|] eqn:decoded; [|discriminate].
  apply decoded_structure_total in decoded as (Y & ->).
  cbn [checked_total_candidate_b]. placement_booleans; rewrite andb_true_iff. intros [_ checked].
  exists (val_source (structure Y P)), (gen P 1).
  apply slice_origin_structure. eapply check_term_sound; eassumption.
Qed.

Lemma checked_value_total_sound previous fuel hid Z E :
  signature_checks_sound previous ->
  checked_value_total_b fuel previous hid Z E = true ->
  exists N p, slice_value_origin hid Z N E p.
Proof.
  intros sound. unfold checked_value_total_b.
  destruct E as [i| | | | | |P [|j]| | |]; try discriminate.
  - rewrite existsb_exists. intros [[j F] [declared matches]].
    apply els_sound in declared. apply eqtm_eq in matches. rewrite matches.
    exists (var j), (fam_map F). now apply slice_origin_el.
  - placement_booleans; rewrite orb_true_iff. intros [structure|pullback].
    + exact (checked_total_structure_sound previous hid Z P sound structure).
    + destruct (displayed_pullback_args P) as [[[[[T X] N] p] f]|]; [|discriminate].
      exists X, (gen P 2).
      exact (recover_slice_value_origin_sound previous fuel sound hid Z X (gen P 0) (gen P 2) pullback).
Qed.

Lemma displayed_fixed_value_map_sound previous fuel hid Z vis E N p :
  signature_checks_sound previous ->
  displayed_fixed_value_map_b fuel previous hid Z vis E N p = true ->
  fixed_map vis hid (Some Z) E N p.
Proof.
  intros sound. unfold displayed_fixed_value_map_b.
  set (width := total entry_size vis).
  placement_booleans; rewrite !andb_true_iff. intros [[[total source] map] origin].
  apply eqtm_eq in total, source, map.
  apply recover_slice_value_origin_sound in origin; [|exact sound].
  rewrite <- total, <- source, <- map.
  now apply fixed_map_total.
Qed.

Lemma fixed_step_sound previous fuel :
  signature_checks_sound previous ->
  forall vis hid bz t, fixed_step previous fuel vis hid bz t = true -> fixed vis hid bz t.
Proof.
  intros sound vis hid bz t. rewrite fixed_step_eq. placement_booleans; rewrite orb_true_iff.
  intros [over|relative].
  - apply fixed_over. now apply over_last_sound.
  - destruct bz as [Z|]; [|discriminate].
    apply andb_true_iff in relative as [weakening relative].
    set (width := total entry_size vis) in *.
    apply eqtm_eq in weakening.
    apply orb_true_iff in relative as [core_Z|total].
    + apply eqtm_eq in core_Z. rewrite <- weakening, core_Z. apply fixed_core.
    + destruct (checked_value_total_sound previous fuel hid Z (unwk width t) sound total)
        as (N & p & origin).
      rewrite <- weakening.
      exact (fixed_total vis hid Z N (unwk width t) p origin).
Qed.
