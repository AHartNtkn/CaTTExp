(* Separate the fuel-dependent placement checks from the other premises of
   displayed naturality. *)
From Stdlib Require Import Lia.
From CaTTExp.Facts Require Import Equality NaturalityPremises PlaceChecks
  PlacementCheckComplete.
Import ListNotations.

Definition natural_placement_b n P C D :=
  let vis := dummies (sg_mor P) ++ entries P in
  match D with
  | no_families => cov_b n vis [] None (snd (base_type C))
  | displayed_families _ _ F G =>
      term_b n vis [] None (motive_value_term F) &&
      term_b n vis [] None (motive_value_term G)
  end.

Local Lemma only_eq_b_complete A : only_eq A -> only_eq_b A = true.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [only_eq only_eq_b]; auto.
  now destruct k.
Qed.

Local Lemma same_sign_b_complete a b : same_sign a b -> same_sign_b a b = true.
Proof.
  destruct a as [[v s]|], b as [[v' s']|]; try reflexivity.
  cbn [same_sign]. intros [= <- <-]. now destruct v, s.
Qed.

Local Lemma family_motive_type_b_complete S_ W W' C :
  family_motive_type S_ W W' C -> family_motive_type_b S_ W W' C = true.
Proof.
  unfold family_motive_type, family_motive_type_b. rewrite orb_true_iff.
  intros [ends|[equalities base]].
  - left. rewrite ends. now rewrite (Logic.proj2 (eqtm_eq _ _) eq_refl),
      (Logic.proj2 (eqtm_eq W' W') eq_refl).
  - right. rewrite (only_eq_b_complete _ equalities).
    destruct base as [->| ->]; rewrite (Logic.proj2 (eqtm_eq S_ S_) eq_refl).
    + rewrite (Logic.proj2 (eqtm_eq W W) eq_refl). reflexivity.
    + rewrite (Logic.proj2 (eqtm_eq W' W') eq_refl). now rewrite orb_true_r.
Qed.

Local Lemma motive_value_b_on_source n vis S_ F :
  motive_value_ok vis S_ F ->
  motive_value_b n vis S_ F = term_b n vis [] None (motive_value_term F).
Proof.
  intros [_ source]. unfold motive_value_b. destruct F as [w|w f].
  - change (val_source w = S_) in source.
    rewrite source, (Logic.proj2 (eqtm_eq _ _) eq_refl). apply andb_true_r.
  - apply andb_true_r.
Qed.

Lemma natural_b_on_display n P C D :
  displayed_natural P C D -> natural_b n P C D = natural_placement_b n P C D.
Proof.
  destruct 1 as [vis maps sources target|
    sources d F G vis g h S_ fixed left right signs sign_left sign_right ends].
  - unfold natural_b, natural_placement_b. fold vis.
    destruct (base_type C) as [Xs Z]; cbn [fst snd] in *.
    rewrite (PlacementCheckComplete.of_maps_b_complete C maps).
    assert (checked : forallb (over_last (total entry_size vis)) Xs = true).
    { eapply PlacementCheckComplete.forallb_complete; [|exact sources].
      intros t. apply over_last_iff. }
    now rewrite checked.
  - unfold natural_b, natural_placement_b. fold vis g h S_.
    assert (checked : forallb (over_last (total entry_size vis)) sources = true).
    { eapply PlacementCheckComplete.forallb_complete; [|exact fixed].
      intros t. apply over_last_iff. }
    rewrite checked, (motive_value_b_on_source _ _ _ _ left),
      (motive_value_b_on_source _ _ _ _ right),
      (same_sign_b_complete _ _ signs), (same_sign_b_complete _ _ sign_left),
      (same_sign_b_complete _ _ sign_right), (family_motive_type_b_complete _ _ _ _ ends).
    now rewrite andb_true_l, !andb_true_r.
Qed.

Theorem natural_b_placement_iff n P C D :
  natural_b n P C D = true <->
  displayed_natural P C D /\ natural_placement_b n P C D = true.
Proof.
  split.
  - intro accepted. pose proof (natural_b_sound _ _ _ _ accepted) as valid.
    split; [exact valid|now rewrite <- natural_b_on_display].
  - intros [valid accepted]. now rewrite natural_b_on_display.
Qed.

Theorem natural_premises_at_placement_iff n Γ P C D ps :
  natural_premises_at n Γ P C D = Some ps <->
  (displayed_natural P C D /\ natural_placement_b n P C D = true) /\
    ps = natural_data_ok Γ D.
Proof.
  unfold natural_premises_at. rewrite <- natural_b_placement_iff.
  destruct (natural_b n P C D); cbn; intuition congruence.
Qed.

(* Bounds are computed on the visible frame and the actual target or values. *)
Definition natural_placement_fuel
  (cov_fuel : list entry -> tm -> nat) (term_fuel : list entry -> value -> nat) P C D :=
  let vis := dummies (sg_mor P) ++ entries P in
  match D with
  | no_families => cov_fuel vis (snd (base_type C))
  | displayed_families _ _ F G =>
      Nat.max (term_fuel vis (motive_value_term F)) (term_fuel vis (motive_value_term G))
  end.

Theorem natural_b_spec_at_placement_fuel cov_fuel term_fuel :
  (forall vis t n, cov vis [] None t -> cov_fuel vis t <= n -> cov_b n vis [] None t = true) ->
  (forall vis w n, star_term vis [] None w ->
    term_fuel vis w <= n -> term_b n vis [] None w = true) ->
  forall P C D n, natural_placement_fuel cov_fuel term_fuel P C D <= n ->
    natural_b n P C D = true <-> displayed_natural P C D.
Proof.
  intros covariance values P C D n enough. split; [apply natural_b_sound|].
  intro valid. apply natural_b_placement_iff. split; [exact valid|].
  destruct valid as [vis maps sources target|
    sources d F G vis g h S_ fixed left right signs sign_left sign_right ends].
  - exact (covariance vis _ n target enough).
  - change (Nat.max (term_fuel vis (motive_value_term F)) (term_fuel vis (motive_value_term G)) <= n) in enough.
    change (term_b n vis [] None (motive_value_term F) &&
      term_b n vis [] None (motive_value_term G) = true).
    apply andb_true_iff. split.
    + apply values; [exact (Logic.proj1 left)|lia].
    + apply values; [exact (Logic.proj1 right)|lia].
Qed.

Section PlacementCutoffs.
Context
  (origin_check : forall hid Z N E p, slice_value_origin hid Z N E p ->
    placement_cutoff (fun n => recover_slice_value_origin n (checks_at n) hid Z N E p))
  (slice_check : forall hid Z P,
    placed (mode_of P) [] hid (Some Z) P -> over_core Z (entries P) ->
    sliced hid Z [] (entries P) ->
    placement_cutoff (fun n => sliced_b n hid Z [] (entries P))).

Theorem displayed_natural_eventually P C D :
  displayed_natural P C D <-> placement_cutoff (fun n => natural_b n P C D).
Proof.
  split.
  2: { intros (bound & accepted). apply (natural_b_sound bound). now apply accepted. }
  destruct (placement_checks_eventually origin_check slice_check)
    as (covariance & _ & _ & _ & _ & values & _).
  intro valid. enough (placement_cutoff (fun n => natural_placement_b n P C D)) as (bound & accepted).
  { exists bound. intros n enough_fuel. rewrite natural_b_on_display by exact valid. now apply accepted. }
  destruct valid as [vis maps sources target|
    sources d F G vis g h S_ fixed left right signs sign_left sign_right ends].
  - exact (covariance vis [] None _ target None (or_introl eq_refl) (fun _ => eq_refl)).
  - destruct left as [left _]. destruct right as [right _].
    apply PlacementCheckComplete.cutoff_and.
    + exact (values vis [] None _ left None (or_introl eq_refl) (fun _ => eq_refl)).
    + exact (values vis [] None _ right None (or_introl eq_refl) (fun _ => eq_refl)).
Qed.
End PlacementCutoffs.
