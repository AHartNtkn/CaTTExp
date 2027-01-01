(* The dependent cube action on a change of diagonal squares. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityPathTransport EqualityPointElimination
  EqualityTelescopeFormation PasteSubstitution Presupposition PostCubeChange PostUnaryEqComparison
  PullbackFormation RelativeOneObservationAction RelativeOneObservationCongruence RelativeOneObservationReadback
  RelativeZeroBaseComparison RelativeZeroNormalizedBaseCube RelativeZeroProjectionBeta RelativeZeroTransportNormalization
  RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution SubstitutionContractions TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg.

Section Cube.
Context (W X B p a b z0 z lambda : tm).
Local Definition T :=
  let D := pull X X B p p in let d := diagonal X B p in
  eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition A := eqT T z0 z.
Local Definition leg := normalized_leg_change W X B p a b z0.
Local Definition cube := normalized_base_cube W X B p a b z0 z.
Local Definition cube_type l r := relative_one_observation_cube_type W X B p a b z0 z l r.
Local Definition transport := relative_one_observation_transport W X B p a b z0 z.
Local Definition action which := relative_one_leg_action W X B p a b z0 z which lambda.
Local Definition derivation mu delta :=
  transport (leg true z lambda) (leg true z mu) (leg false z lambda) (leg false z mu)
    (action true mu delta) (action false mu delta) (cube mu).
Definition relative_one_observation_cube_change_type mu delta :=
  eqT (cube_type (leg true z lambda) (leg false z lambda)) (derivation mu delta) (cube lambda).
Local Definition id := reflT A lambda.

Section Typed.
Context (Sigma : list opaque) (Gamma : list ty).
Hypothesis checked : definitions_ok Sigma.
Hypothesis Wt : derivable Sigma (j_tm Gamma W star).
Hypothesis Xt : derivable Sigma (j_tm Gamma X star).
Hypothesis Bt : derivable Sigma (j_tm Gamma B star).
Hypothesis pt : derivable Sigma (j_tm Gamma p (mapT X B)).
Hypothesis at' : derivable Sigma (j_tm Gamma a (mapT W X)).
Hypothesis bt : derivable Sigma (j_tm Gamma b (mapT W X)).
Hypothesis z0t : derivable Sigma (j_tm Gamma z0 T).
Hypothesis zt : derivable Sigma (j_tm Gamma z T).
Hypothesis lt : derivable Sigma (j_tm Gamma lambda A).

Local Lemma leg_typed which mu :
  derivable Sigma (j_tm Gamma mu A) ->
  derivable Sigma (j_tm Gamma (leg which z mu) (eqq W X a b
    (normalized_projection which W X B p a b z) (normalized_projection which W X B p a b z0))).
Proof.
  intros mt. exact (Logic.proj1 (normalized_leg_change_with_beta W X B p a b z0
    Sigma Gamma which z mu checked Wt Xt Bt pt at' bt z0t zt mt)).
Qed.

Local Lemma projection_typed which u :
  derivable Sigma (j_tm Gamma u T) ->
  derivable Sigma (j_tm Gamma (normalized_projection which W X B p a b u) (eqm W X a b)).
Proof.
  intro ut. destruct (relative_zero_base_comparison_typed W X B p a b u Sigma Gamma
    checked Wt Xt Bt pt at' bt ut) as [left [right _]].
  destruct which; assumption.
Qed.

Theorem relative_one_observation_cube_change_center :
  exists beta, derivable Sigma (j_tm Gamma beta (relative_one_observation_cube_change_type lambda id)).
Proof.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as A_type.
  assert (id_type : derivable Sigma (j_tm Gamma id (eqT A lambda lambda))).
  { unfold id. exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A_type lt). }
  destruct (relative_one_leg_action_typed W X B p a b z0 z Sigma Gamma true lambda lambda id
    checked Wt Xt Bt pt at' bt z0t zt lt lt id_type) as [left_action left_beta].
  destruct (relative_one_leg_action_typed W X B p a b z0 z Sigma Gamma false lambda lambda id
    checked Wt Xt Bt pt at' bt z0t zt lt lt id_type) as [right_action right_beta].
  pose proof (post_cube_change_to_identity_typed W X B p a b
    (normalized_projection true W X B p a b z) (normalized_projection true W X B p a b z0)
    (leg true z lambda) (action true lambda id) _ Sigma Gamma
    checked Wt Xt Bt pt at' bt (projection_typed true z zt) (projection_typed true z0 z0t)
    (leg_typed true lambda lt) left_beta) as posted_left_beta.
  pose proof (post_cube_change_to_identity_typed W X B p a b
    (normalized_projection false W X B p a b z) (normalized_projection false W X B p a b z0)
    (leg false z lambda) (action false lambda id) _ Sigma Gamma
    checked Wt Xt Bt pt at' bt (projection_typed false z zt) (projection_typed false z0 z0t)
    (leg_typed false lambda lt) right_beta) as posted_right_beta.
  unfold PostCubeChange.D', PostCubeChange.A', PostCubeChange.e', PostCubeChange.posted in
    posted_left_beta, posted_right_beta.
  rewrite post_unary_eq_comparison_type in posted_left_beta, posted_right_beta.
  destruct (relative_one_observation_action_identity_inhabited W X B p a b z0 z Sigma Gamma
    checked Wt Xt Bt pt at' bt z0t zt (leg true z lambda) (leg false z lambda)
    (action true lambda id) (action false lambda id) _ _
    (leg_typed true lambda lt) (leg_typed false lambda lt) left_action right_action
    posted_left_beta posted_right_beta) as [beta beta_type].
  pose proof (normalized_base_cube_typed W X B p a b z0 Sigma Gamma z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt) as cube_seed.
  exact (relative_one_observation_transport_identity_inhabited W X B p a b z0 z Sigma Gamma
    checked Wt Xt Bt pt at' bt z0t zt (leg true z lambda) (leg false z lambda)
    (action true lambda id) (action false lambda id) (cube lambda) beta
    (leg_typed true lambda lt) (leg_typed false lambda lt) cube_seed beta_type).
Qed.
End Typed.
End Cube.

Lemma relative_one_observation_cube_change_type_substitution rho W X B p a b z0 z lambda mu delta :
  sub_ty rho (relative_one_observation_cube_change_type W X B p a b z0 z lambda mu delta) =
  relative_one_observation_cube_change_type (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z0) (sub rho z) (sub rho lambda) (sub rho mu) (sub rho delta).
Proof.
  unfold relative_one_observation_cube_change_type, cube_type, derivation, leg, cube, action, transport.
  now rewrite subst_eqT, relative_one_observation_cube_type_substitution,
    relative_one_observation_transport_substitution, !relative_one_leg_action_substitution,
    !normalized_leg_change_substitution, !normalized_base_cube_substitution.
Qed.

Section Apply.
Context (W X B p a b z0 z lambda : tm).
Local Definition T0 := T W X B p a b.
Local Definition A0 := A W X B p a b z0 z.
Local Definition source := relative_one_observation_cube_change_type W X B p a b z0 z lambda.
Local Definition E := [eq_point_type true 1 A0 lambda;A0].
Local Definition motive :=
  relative_one_observation_cube_change_type
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z)
    (wk 2 lambda) (var 1) (var 0).

Definition relative_one_observation_cube_change center mu delta :=
  con (ordinary_motive (ePt true 1 A0 lambda)) motive center [delta;mu].

Local Lemma motive_at mu delta : motive[^ [delta;mu]] = source mu delta.
Proof.
  unfold motive, source.
  rewrite relative_one_observation_cube_change_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [delta;mu]).
Qed.

Local Lemma T0_shift :
  wk_ty 2 T0 = T (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b).
Proof.
  unfold T0,T,wk_ty. cbv zeta.
  now rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution,
    <- !wk_as_sub.
Qed.

Local Lemma A0_shift :
  wk_ty 2 A0 = A (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z).
Proof.
  unfold A0, A, wk_ty.
  rewrite ren_ty_as_sub, subst_eqT, <- !wk_as_sub, <- T0_shift.
  unfold wk_ty, T0. now rewrite ren_ty_as_sub.
Qed.

Theorem relative_one_observation_cube_change_with_center_typed Sigma Gamma mu delta center :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T0) ->
  derivable Sigma (j_tm Gamma z T0) ->
  derivable Sigma (j_tm Gamma lambda A0) ->
  derivable Sigma (j_tm Gamma mu A0) ->
  derivable Sigma (j_tm Gamma delta (eqT A0 lambda mu)) ->
  derivable Sigma (j_tm Gamma center (source lambda (reflT A0 lambda))) ->
  derivable Sigma (j_tm Gamma (relative_one_observation_cube_change center mu delta) (source mu delta)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt mt dt center_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A0)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (equality_point_argument_action Sigma Gamma true 1 A0 lambda mu delta
    checked A_type lt gap mt dt) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (fun t D typed => weaken_typed_term_aligned Sigma Gamma E t D checked frame typed) as shifted.
  pose proof (shifted _ _ pt) as p'.
  pose proof (shifted _ _ at') as a'.
  pose proof (shifted _ _ bt) as b'.
  pose proof (shifted _ _ z0t) as z0'.
  pose proof (shifted _ _ zt) as z'.
  pose proof (shifted _ _ lt) as lambda'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A0 frame eq_refl) as mu'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 A0 lambda)
    frame eq_refl) as delta'.
  cbn [E length] in p', a', b', z0', z', lambda'.
  assert (map_shift : forall u v, wk_ty 2 (mapT u v) = mapT (wk 2 u) (wk 2 v)).
  { intros u v. unfold wk_ty. rewrite ren_ty_as_sub.
    change (mapT (sub (fun i => var (2+i)) u) (sub (fun i => var (2+i)) v) =
      mapT (wk 2 u) (wk 2 v)). now rewrite <- !wk_as_sub. }
  rewrite map_shift in p', a', b'. rewrite T0_shift in z0', z'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 A0))) in mu'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A0)) (wk 1 (wk 1 lambda)) (var 1)))) in delta'.
  rewrite wk_ty_plus, wk_add in delta'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 A0) (wk 2 lambda) (var 1)))) in delta'.
  rewrite A0_shift in lambda', mu', delta'.
  pose proof (fun which =>
    Logic.proj1 (relative_one_leg_action_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
      (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) Sigma (E ++ Gamma) which (wk 2 lambda) (var 1) (var 0)
      checked (shifted _ _ Wt) (shifted _ _ Xt) (shifted _ _ Bt) p' a' b' z0' z' lambda' mu' delta')) as legs'.
  pose proof (fun t typed =>
    normalized_base_cube_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0)
      Sigma (E ++ Gamma) (wk 2 z) t checked (shifted _ _ Wt) (shifted _ _ Xt) (shifted _ _ Bt)
      p' a' b' z0' z' typed) as cube'.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked (legs' true)))) as [left_lambda left_mu].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked (legs' false)))) as [right_lambda right_mu].
  pose proof (relative_one_observation_transport_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) Sigma (E ++ Gamma)
    checked (shifted _ _ Wt) (shifted _ _ Xt) (shifted _ _ Bt) p' a' b' z0' z' _ _ _ _ _ _ _
    left_lambda left_mu right_lambda right_mu (legs' true) (legs' false) (cube' (var 1) mu')) as moved.
  assert (motive_type : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive, relative_one_observation_cube_change_type.
    apply equality_type_formation_at_last_gap.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked moved)).
    - exact moved.
    - exact (cube' (wk 2 lambda) lambda'). }
  assert (seed : derivable Sigma (j_tm Gamma center (motive[^ eq_point_data 1 A0 lambda]))).
  { unfold eq_point_data. rewrite motive_at. exact center_type. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  unfold relative_one_observation_cube_change.
  rewrite <- motive_at.
  exact (equality_point_elimination_typed Sigma Gamma true 1 A0 lambda mu delta motive center
    A_type lt gap motive_type guard seed mt dt).
Qed.
Theorem relative_one_observation_cube_change_typed Sigma Gamma mu delta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T0) ->
  derivable Sigma (j_tm Gamma z T0) ->
  derivable Sigma (j_tm Gamma lambda A0) ->
  derivable Sigma (j_tm Gamma mu A0) ->
  derivable Sigma (j_tm Gamma delta (eqT A0 lambda mu)) ->
  exists center,
    derivable Sigma (j_tm Gamma center (source lambda (reflT A0 lambda))) /\
    derivable Sigma (j_tm Gamma (relative_one_observation_cube_change center mu delta) (source mu delta)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt mt dt.
  destruct (relative_one_observation_cube_change_center W X B p a b z0 z lambda Sigma Gamma
    checked Wt Xt Bt pt at' bt z0t zt lt) as [center center_type].
  exists center. split; [exact center_type|].
  exact (relative_one_observation_cube_change_with_center_typed Sigma Gamma mu delta center
    checked Wt Xt Bt pt at' bt z0t zt lt mt dt center_type).
Qed.
End Apply.

Lemma relative_one_observation_cube_change_substitution rho W X B p a b z0 z lambda center mu delta :
  sub rho (relative_one_observation_cube_change W X B p a b z0 z lambda center mu delta) =
  relative_one_observation_cube_change (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z0) (sub rho z) (sub rho lambda)
    (sub rho center) (sub rho mu) (sub rho delta).
Proof.
  unfold relative_one_observation_cube_change.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel tr_motive tr_tel].
  unfold A0, A, T, motive. cbv zeta.
  rewrite subst_eqT, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution,
    relative_one_observation_cube_change_type_substitution.
  now rewrite !sub_wk_ambient.
Qed.
