(* Exact recovery of the raw value and its family placement. *)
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
  destruct (over_last (total entry_size hid) N && over_last (total entry_size hid) E &&
    over_last (total entry_size hid) p) eqn:ambient.
  - intros [= <-]. split; [|now split].
    apply andb_true_iff in ambient as [source_total map].
    apply andb_true_iff in source_total as [source total_eq].
    apply over_last_iff in source, total_eq, map.
    apply family_over; [exact source| |reflexivity].
    repeat (first [apply Forall_cons; [assumption|] | apply Forall_nil]).
  - destruct N as [i| | | | | | | | |]; try discriminate.
    destruct (el_of hid i) as [actual|] eqn:family; [|discriminate].
    destruct (eqtm E (fam_total actual) && eqtm p (fam_map actual))
      eqn:matches; [|discriminate].
    intros [= <-]. apply andb_true_iff in matches as [total_eq map].
    apply eqtm_eq in total_eq, map. subst E p.
    split; [now apply family_el|now split].
Qed.

Lemma recover_family_origin_sound recover hid Z N E p F :
  (forall N' E' p' w, recover hid Z N' E' p' = Some w -> value_origin hid Z N' E' p' w) ->
  recover_family_origin recover hid Z N E p = Some F ->
  family_ok [] hid (Some Z) N F /\ fam_total F = E /\ fam_map F = p.
Proof.
  intros sound. unfold recover_family_origin.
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
    destruct (recover_family_origin (recover_value_origin fuel previous) hid Z Y T map)
      as [F|] eqn:family_found; [|discriminate].
    intro found. destruct (exact_value_origin_sound _ _ _ _ _ found) as (-> & source & total_eq & map_eq).
    split; [|now repeat split].
    apply pulled_ok. exact (Logic.proj1 (recover_family_origin_sound _ _ _ _ _ _ _
      (IH hid Z) family_found)).
Qed.

Lemma demanded_value_projection_sound previous fuel hid Z vis S_ p :
  signature_checks_sound previous ->
  demanded_value_projection_b fuel previous hid Z vis S_ p = true ->
  lies_over hid Z vis S_ p.
Proof.
  intros sound. unfold demanded_value_projection_b.
  destruct (recover_value_origin fuel previous hid Z (core Z)
    (unwk (total entry_size vis) S_) (unwk (total entry_size vis) p)) as [w|] eqn:found;
    [|discriminate].
  rewrite andb_true_iff. intros [total_eq map].
  apply eqtm_eq in total_eq, map. rewrite total_eq, map.
  destruct (recover_value_origin_sound previous fuel sound _ _ _ _ _ _ found) as (placed & source & _).
  exact (lies_value hid Z vis w placed source).
Qed.
