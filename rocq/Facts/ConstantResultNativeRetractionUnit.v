(* A typed comparison from native posting to the path action gives the same retraction unit. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ConstantResultCongruenceComposition
  ConstantResultPathChange ConstantResultRetractionPaths ConstantResultRetractionUnit EqualityActionComputation EqualityCongruenceTyping EqualityDifferenceReadback EqualityNormalizationNaturality EqualityPathTransport
  EqualityPointElimination EqualityTargetTransportLaws Presupposition ResultTypeFormation SquareResultCongruence SourceSubstitution SubstitutionJudgment TermFormation.
Import ListNotations.

Section NativeUnit.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x y p native cap : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition ix := F[! [x]].
Local Definition iy := F[! [y]].
Local Definition gx := G[! [ix]].
Local Definition gy := G[! [iy]].
Local Definition ux := eta[! [x]].
Local Definition uy := eta[! [y]].
Local Definition T := cell Eq g A x y.
Local Definition U := cell Eq g B ix iy.
Local Definition q := square_result_congruence g A B F x y p.
Local Definition observe := square_result_congruence g B A G ix iy.
Local Definition lift := retract_comparison_lift g A0 B0 a a' b b' F G eta x y.
Local Definition change_observe := constant_result_path_change g B A ix iy G native q cap.
Local Definition change_lift :=
  normalize_observation_comparison g A gx gy x y ux uy (observe native) (observe q) change_observe.
Definition retract_comparison_native_unit :=
  equality_path_rebase true g T (lift native) (lift q) p change_lift
    (retract_comparison_lift_unit g A0 B0 a a' b b' F G eta x y p).

Theorem retract_comparison_native_unit_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) G (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 A) (compose_open_terms G F) (var 0))) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p T) ->
  derivable Sigma (j_tm Gamma native U) ->
  derivable Sigma (j_tm Gamma cap (eqT U native q)) ->
  derivable Sigma (j_tm Gamma retract_comparison_native_unit (eqT T (lift native) p)).
Proof.
  intros checked At Bt Ft Gt eta_t xt yt pt nt cap_t.
  assert (gap_A : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_B : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (A_shape : forall t u, eqT A t u = cell Eq g A t u)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At)).
  assert (B_shape : forall t u, eqT B t u = cell Eq g B t u)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Bt)).
  pose proof (constant_body_instance Sigma Gamma A B F x checked Ft xt) as ixt.
  pose proof (constant_body_instance Sigma Gamma A B F y checked Ft yt) as iyt.
  pose proof (constant_body_instance Sigma Gamma B A G ix checked Gt ixt) as gxt.
  pose proof (constant_body_instance Sigma Gamma B A G iy checked Gt iyt) as gyt.
  assert (unit_t : forall t, derivable Sigma (j_tm Gamma t A) ->
    derivable Sigma (j_tm Gamma (eta[! [t]]) (cell Eq g A (G[! [F[! [t]]]]) t))).
  { intros t tt. assert (args : derivable Sigma (j_args Gamma [t] [A])).
    { apply arguments_ext_iff. split.
      - apply arguments_empty_iff. exact (term_context _ _ _ _ tt).
      - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
    pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [t] eta _
      checked args eta_t) as applied.
    rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening, compose_open_terms_instance, A_shape in applied.
    exact applied. }
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F x y p checked At Bt gap_A
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Bt) Ft xt yt pt) as qt.
  rewrite B_shape in qt.
  assert (observe_t : forall t, derivable Sigma (j_tm Gamma t U) ->
    derivable Sigma (j_tm Gamma (observe t) (cell Eq g A gx gy))).
  { intros t tt. pose proof (constant_result_congruence_typed Sigma Gamma g B A G ix iy t
      checked Bt At gap_B (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z At)
      Gt ixt iyt tt) as result.
    now rewrite A_shape in result. }
  pose proof (constant_result_path_change_typed g B A ix iy G Sigma Gamma native q cap checked Bt At gap_B
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t At)
    ltac:(intros t tt; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t
      (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) tt))
    ltac:(intros t tt; unfold ConstantResultPathChange.R in tt |- *; rewrite A_shape in tt |- *; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t
      (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) tt))
    Gt ixt iyt nt qt cap_t) as changed.
  change (derivable Sigma (j_tm Gamma change_observe (eqT (eqT A gx gy) (observe native) (observe q)))) in changed.
  rewrite A_shape in changed.
  pose proof (normalize_observation_comparison_typed g A gx gy x y ux uy (observe native) (observe q)
    change_observe Sigma Gamma checked At gap_A gxt gyt xt yt (unit_t x xt) (unit_t y yt)
    (observe_t native nt) (observe_t q qt) changed) as lifts.
  change (derivable Sigma (j_tm Gamma change_lift (eqT T (lift native) (lift q)))) in lifts.
  pose proof (retract_comparison_lift_unit_typed g A0 B0 a a' b b' F G eta x y p Sigma Gamma
    checked At Bt Ft Gt eta_t xt yt pt) as unit_path.
  change (derivable Sigma (j_tm Gamma (retract_comparison_lift_unit g A0 B0 a a' b b' F G eta x y p)
    (eqT T (lift q) p))) in unit_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pt)) as Tt.
  assert (T_gap : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall u v, eqT T u v = cell Eq g T u v)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Tt)).
  rewrite shape in lifts,unit_path |- *.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked lifts)))
    as [native_lift_t ap_lift_t].
  exact (equality_path_rebase_typed Sigma Gamma true g T (lift native) (lift q) p
    _ _ checked Tt T_gap native_lift_t ap_lift_t pt lifts unit_path).
Qed.
End NativeUnit.
