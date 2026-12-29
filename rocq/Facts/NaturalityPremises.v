From CaTTExp.Facts Require Import Equality PlaceChecks PlacesSound.
Import ListNotations.

Local Lemma only_eq_b_sound A : only_eq_b A = true -> only_eq A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn; try discriminate; auto.
  destruct k; cbn; auto; discriminate.
Qed.

Local Lemma motive_value_b_sound n vis S_ F :
  motive_value_b n vis S_ F = true -> motive_value_ok vis S_ F.
Proof.
  unfold motive_value_b, motive_value_ok.
  rewrite andb_true_iff. intros [placed source].
  split; [now apply (term_places_sound n)|].
  destruct F; [now apply eqtm_eq|exact I].
Qed.

Local Lemma family_motive_type_b_sound S_ W W' C :
  family_motive_type_b S_ W W' C = true -> family_motive_type S_ W W' C.
Proof.
  unfold family_motive_type_b, family_motive_type.
  rewrite orb_true_iff. intros [total | over].
  - left. destruct (equality_of C) as [[U U']|]; try discriminate.
    apply andb_true_iff in total as [left right].
    apply eqtm_eq in left, right. now subst U U'.
  - right. apply andb_true_iff in over as [eqs base].
    split; [now apply only_eq_b_sound|].
    destruct (base_type C) as [[|U [|V Xs]] T]; try discriminate.
    apply andb_true_iff in base as [source domain].
    apply eqtm_eq in source. subst T.
    apply orb_true_iff in domain as [left | right].
    + apply eqtm_eq in left. now subst U; left.
    + apply eqtm_eq in right. now subst U; right.
Qed.

Theorem natural_b_sound n P C D : natural_b n P C D = true -> displayed_natural P C D.
Proof.
  destruct D as [|sources d F G].
  - set (vis := dummies (sg_mor P) ++ entries P).
    unfold natural_b. fold vis.
    destruct (base_type C) as [Xs Z] eqn:base.
    repeat rewrite andb_true_iff.
    intros [[maps src] tgt].
    apply displayed_maps.
    + now apply of_maps_b_sound.
    + rewrite base. eapply forallb_sound; [apply over_last_sound|exact src].
    + rewrite base. now apply (covariant_places_sound n).
  - unfold natural_b. repeat rewrite andb_true_iff.
    intros [[[[[[source first] second] same] first_sign] second_sign] boundary].
    apply displayed_values.
    + eapply forallb_sound; [apply over_last_sound|exact source].
    + now apply (motive_value_b_sound n).
    + now apply (motive_value_b_sound n).
    + now apply same_sign_b_sound.
    + now apply same_sign_b_sound.
    + now apply same_sign_b_sound.
    + now apply family_motive_type_b_sound.
Qed.

Theorem natural_premises_sound Σ Γ P C D ps :
  natural_premises Γ P C D = Some ps -> rule Σ (j_natural Γ P C D) ps.
Proof.
  unfold natural_premises.
  destruct (natural_b depth P C D) eqn:checked; try discriminate.
  intros same. injection same as <-.
  apply r_natural. now apply (natural_b_sound depth).
Qed.
