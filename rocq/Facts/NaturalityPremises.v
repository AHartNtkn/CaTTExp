From CaTTExp.Facts Require Import Equality PlaceChecks PlacesSound.
Import ListNotations.

Local Lemma equality_test_sound A : only_eq_b A = true -> only_eq A.
Proof. induction A as [|Xs Z|k g A IH t u]; cbn; try discriminate; auto. destruct k; cbn; auto; discriminate. Qed.

Local Lemma witness_at_sound fuel P W w S variance fs :
  witness_at fuel (dummies (sg_mor P) ++ entries P) W w = Some (S, variance, fs) ->
  value_at P S W variance fs.
Proof.
  set (vis := dummies (sg_mor P) ++ entries P).
  set (k := total entry_size vis).
  destruct w as [w | w S' f]; cbn [witness_at]; fold k.
  - destruct (eqtm W (val_total w) && over_last k (val_source w) && term_b fuel vis [] None w) eqn:valid;
      intro H; inversion H; subst; clear H.
    apply andb_true_iff in valid as [valid term].
    apply andb_true_iff in valid as [same fixed].
    apply eqtm_eq in same. subst W.
    apply value_itself; [now apply (term_places_sound fuel)|now apply over_last_sound].
  - destruct (eqtm W (pull (val_total w) S' (val_source w) (val_map w) f) && over_last k S'
      && term_b fuel vis [] None w) eqn:valid;
      intro H; inversion H; subst; clear H.
    apply andb_true_iff in valid as [valid term].
    apply andb_true_iff in valid as [same fixed].
    apply eqtm_eq in same. subst W.
    apply value_after; [now apply (term_places_sound fuel)|now apply over_last_sound].
Qed.

Theorem natural_premises_from_sound fuel Σ Γ P A choose ps :
  In ps (natural_premises_from fuel Γ P A choose) -> rule Σ (j_natural Γ P A) ps.
Proof.
  set (vis := dummies (sg_mor P) ++ entries P).
  set (witnesses := fun W => flat_map (fun w => match witness_at fuel vis W w with
    | Some data => [data] | None => [] end) (choose vis W)).
  assert (witnesses_sound : forall W S g fs,
    In (S, g, fs) (witnesses W) -> value_at P S W g fs).
  { intros W S g fs. unfold witnesses. intro H. apply in_flat_map in H as (w & _ & H).
    destruct (witness_at fuel vis W w) as [p|] eqn:valid; [|contradiction].
    cbn in H. destruct H as [H|[]]. subst p. eapply witness_at_sound; eassumption. }
  set (both := fun l r => flat_map (fun '(S_, g, fs) =>
    flat_map (fun '(T, h, gs) => if eqtm S_ T && same_sign_b g h
      then [families_ok Γ (fs ++ gs)] else []) r) l).
  assert (both_sound : forall W W',
    In ps (both (witnesses W) (witnesses W')) ->
    exists S g g' fs fs', value_at P S W g fs /\ value_at P S W' g' fs' /\
      same_sign g g' /\ ps = families_ok Γ (fs ++ fs')).
  { intros W W'. unfold both. intro H. apply in_flat_map in H as ([[S g] fs] & left & H).
    apply in_flat_map in H as ([[T h] gs] & right & H).
    destruct (eqtm S T && same_sign_b g h) eqn:good; [|contradiction].
    apply andb_true_iff in good as [same sign].
    apply eqtm_eq in same. subst T.
    cbn in H. destruct H as [<-|[]].
    exists S, g, h, fs, gs. repeat split; eauto using witnesses_sound, same_sign_b_sound. }
  unfold natural_premises_from. fold vis witnesses both.
  destruct (base_type A) as [Xs Z] eqn:base.
  destruct (of_maps_b A && forallb (over_last (total entry_size vis)) Xs && cov_b fuel vis [] None Z) eqn:maps.
  - cbn. intros [<-|[]]. apply (r_natural Σ Γ P A []).
    apply andb_true_iff in maps as [maps target].
    apply andb_true_iff in maps as [maps sources].
    apply natural_maps.
    + now apply of_maps_b_sound.
    + rewrite base. eapply forallb_sound; [apply over_last_sound|exact sources].
    + rewrite base. now apply (covariant_places_sound fuel).
  - destruct (equality_of A) as [[W W']|] eqn:ends.
    + intro H. apply both_sound in H as (S & g & g' & fs & fs' & w & w' & sign & ->).
      apply r_natural. eapply natural_values; eassumption.
    + destruct (only_eq_b A) eqn:eqs; [|contradiction].
      destruct Xs as [|W [|W' Ws]]; try contradiction.
      intro H. apply in_app_or in H as [H|H].
      * apply in_flat_map in H as ([[S g] fs] & w & H).
        destruct (eqtm S Z) eqn:same; [|contradiction].
        apply eqtm_eq in same. subst S.
        cbn in H. destruct H as [<-|[]].
        apply r_natural. eapply natural_over; eauto using equality_test_sound.
      * apply both_sound in H as (S & g & g' & fs & fs' & w & w' & sign & ->).
        apply r_natural. eapply natural_cells; eauto using equality_test_sound.
Qed.
