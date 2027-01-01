(* Recenter the readback of the next observation telescope.  The same
   cube center is used in the ambient and open equality contexts. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityPathTransport EqualityPointElimination
  EqualityReadbackAdjust EqualityTelescopeFormation PasteSubstitution Presupposition PullbackFormation
  RelativeOneObservationCongruence RelativeOneObservationCubeCongruence RelativeTwoReadbackFrame
  RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg.

Section Readback.
Context (W X B p a b z0 z lambda center G : tm).
Local Definition T := RelativeTwoReadbackFrame.T W X B p a b.
Local Definition A := RelativeTwoReadbackFrame.A W X B p a b z0 z.
Local Definition F := relative_two_readback_frame W X B p a b z0 z lambda.
Local Definition C := relative_two_readback_type W X B p a b z0 z lambda.
Local Definition E := [eq_point_type true 1 A lambda;A].
Local Definition center_type := relative_one_observation_cube_change_type W X B p a b z0 z lambda
  lambda (reflT A lambda).
Local Definition left := relative_one_leg_action W X B p a b z0 z true lambda.
Local Definition right := relative_one_leg_action W X B p a b z0 z false lambda.
Local Definition cube := relative_one_observation_cube_change W X B p a b z0 z lambda center.
Definition relative_two_observed_readback mu delta :=
  G[! [cube mu delta;right mu delta;left mu delta;mu]].
Local Definition id := refl (inverse_hom 1 A) lambda.
Local Definition base := relative_two_observed_readback lambda id.
Definition relative_two_observed_readback_adjusted mu delta :=
  equality_path_rebase false 1 A lambda lambda mu base (relative_two_observed_readback mu delta).
Local Definition G2 := sub (up_sub 4 (fun i => var (2+i))) G.
Local Definition body :=
  let left2 := relative_one_leg_action (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) true (wk 2 lambda) (var 1) (var 0) in
  let right2 := relative_one_leg_action (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) false (wk 2 lambda) (var 1) (var 0) in
  let cube2 := relative_one_observation_cube_change (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) (wk 2 lambda) (wk 2 center) (var 1) (var 0) in
  G2[! [cube2;right2;left2;var 1]].

Local Lemma body_at mu delta : body[! [delta;mu]] = relative_two_observed_readback mu delta.
Proof.
  unfold body, G2, relative_two_observed_readback.
  cbv zeta. rewrite subst_instantiated_source.
  assert (drop : sub (up_sub 4 (at_ [delta;mu])) (sub (up_sub 4 (fun i => var (2+i))) G) = G).
  { transitivity (sub (up_sub 4 var) G).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [delta;mu] (var i)).
    - apply sub_tm_identity, up_sub_identity. intros i; reflexivity. }
  cbn [length sub_args map]. rewrite drop.
  rewrite !relative_one_leg_action_substitution, relative_one_observation_cube_change_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [delta;mu]).
Qed.

Theorem relative_two_observed_readback_typed Sigma Gamma mu delta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda A) ->
  derivable Sigma (j_tm Gamma center center_type) ->
  derivable Sigma (j_tm Gamma mu A) ->
  derivable Sigma (j_tm Gamma delta (eqT A lambda mu)) ->
  derivable Sigma (j_tm (F ++ Gamma) G C) ->
  derivable Sigma (j_tm Gamma (relative_two_observed_readback mu delta) (cell Eq 1 A mu lambda)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt ct mt dt Gt.
  pose proof (fun which => Logic.proj1 (relative_one_leg_action_typed W X B p a b z0 z
    Sigma Gamma which lambda mu delta checked Wt Xt Bt pt at' bt z0t zt lt mt dt)) as leg_type.
  pose proof (relative_one_observation_cube_change_with_center_typed W X B p a b z0 z lambda
    Sigma Gamma mu delta center checked Wt Xt Bt pt at' bt z0t zt lt mt dt ct) as cube_type.
  exact (relative_two_readback_instance_typed W X B p a b z0 z lambda
    Sigma Gamma G mu _ _ _ checked Gt mt (leg_type true) (leg_type false) cube_type).
Qed.

Theorem relative_two_observed_readback_agrees_typed Sigma Gamma mu delta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda A) ->
  derivable Sigma (j_tm Gamma center center_type) ->
  derivable Sigma (j_tm Gamma mu A) ->
  derivable Sigma (j_tm Gamma delta (eqT A lambda mu)) ->
  derivable Sigma (j_tm (F ++ Gamma) G C) ->
  exists eta, derivable Sigma (j_tm Gamma eta
    (eqT (cell Eq 1 A lambda mu) (relative_two_observed_readback_adjusted mu delta) delta)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt ct mt dt Gt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as At.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (idt : derivable Sigma (j_tm Gamma id (eqT A lambda lambda))).
  { exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ At lt). }
  pose proof (relative_two_observed_readback_typed Sigma Gamma lambda id
    checked Wt Xt Bt pt at' bt z0t zt lt ct lt idt Gt) as base_t.
  destruct (equality_point_argument_action Sigma Gamma true 1 A lambda mu delta
    checked At lt gap mt dt) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (relative_two_readback_frame_weaken W X B p a b z0 z lambda Sigma Gamma E G checked frame Gt) as G'.
  pose proof (fun t D typed => weaken_typed_term_aligned Sigma Gamma E t D checked frame typed) as shift_typed.
  pose proof (shift_typed _ _ pt) as p'.
  pose proof (shift_typed _ _ at') as a'.
  pose proof (shift_typed _ _ bt) as b'.
  pose proof (shift_typed _ _ z0t) as z0'.
  pose proof (shift_typed _ _ zt) as z'.
  pose proof (shift_typed _ _ lt) as lambda'.
  pose proof (shift_typed _ _ ct) as center'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A frame eq_refl) as mu'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 A lambda) frame eq_refl) as delta'.
  cbn [E length] in p', a', b', z0', z', lambda', center', G'.
  rewrite RelativeTwoReadbackFrame.map_shift in p', a', b'.
  unfold T in z0', z'. rewrite RelativeTwoReadbackFrame.T_shift in z0', z'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 A))) in mu'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 lambda)) (var 1)))) in delta'.
  rewrite wk_ty_plus, wk_add in delta'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 A) (wk 2 lambda) (var 1)))) in delta'.
  unfold A in mu', lambda', delta'.
  rewrite RelativeTwoReadbackFrame.A_shift, RelativeTwoReadbackFrame.T_shift in mu', lambda', delta'.
  unfold wk_ty, center_type in center'.
  rewrite ren_ty_as_sub, relative_one_observation_cube_change_type_substitution, subst_reflT in center'.
  unfold A, RelativeTwoReadbackFrame.A, RelativeTwoReadbackFrame.T in center'. cbv zeta in center'.
  rewrite subst_eqT, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution, <- !wk_as_sub in center'.
  pose proof (fun which =>
    Logic.proj1 (relative_one_leg_action_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
      (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) Sigma (E ++ Gamma) which (wk 2 lambda) (var 1) (var 0)
      checked (shift_typed _ _ Wt) (shift_typed _ _ Xt) (shift_typed _ _ Bt)
      p' a' b' z0' z' lambda' mu' delta')) as legs'.
  pose proof (relative_one_observation_cube_change_with_center_typed
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) (wk 2 lambda)
    Sigma (E ++ Gamma) (var 1) (var 0) (wk 2 center)
    checked (shift_typed _ _ Wt) (shift_typed _ _ Xt) (shift_typed _ _ Bt)
    p' a' b' z0' z' lambda' mu' delta' center') as cube'.
  pose proof (relative_two_readback_instance_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 z0) (wk 2 z) (wk 2 lambda)
    Sigma (E ++ Gamma) G2 (var 1) _ _ _ checked G' mu' (legs' true) (legs' false) cube') as read'.
  unfold RelativeTwoReadbackFrame.A, RelativeTwoReadbackFrame.T in read'. cbv zeta in read'.
  rewrite <- RelativeTwoReadbackFrame.T_shift, <- RelativeTwoReadbackFrame.A_shift in read'.
  change (derivable Sigma (j_tm (E ++ Gamma) body (cell Eq 1 (wk_ty 2 A) (var 1) (wk 2 lambda)))) in read'.
  assert (base_compute : body[! eq_point_data 1 A lambda] = base).
  { unfold eq_point_data. apply body_at. }
  assert (base_at : derivable Sigma (j_tm Gamma (body[! eq_point_data 1 A lambda]) (cell Eq 1 A lambda lambda))).
  { now rewrite base_compute. }
  pose proof (adjusted_readback_agreement_typed 1 A lambda body Sigma Gamma mu delta
    checked At lt gap mt dt base_at read') as eta.
  unfold adjusted_readback, EqualityReadbackAdjust.base, EqualityReadbackAdjust.readback in eta.
  rewrite base_compute, body_at in eta.
  eexists. exact eta.
Qed.
End Readback.
