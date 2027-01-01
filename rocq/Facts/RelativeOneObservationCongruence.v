(* Congruence of the two observed legs at fixed endpoints of a diagonal
   square. Keep the open leg body to compute both its action and its beta. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping
  EqualityActionComputation EqualityPathTransport PasteSubstitution Presupposition PullbackFormation
  RelativeZeroProjectionBeta RelativeZeroTransportNormalization RenamingSound RenamingSyntax
  ResultTypeFormation SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.
Local Opaque thenm postc pull_sg glue.

Section Legs.
Context (W X B p a b z0 z : tm).
Local Definition carrier W X B p a b :=
  let D := pull X X B p p in let d := diagonal X B p in
  eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition T := carrier W X B p a b.
Local Definition square W X B p a b z0 z :=
  let D := pull X X B p p in let d := diagonal X B p in
  eqq W D (thenm W X D a d) (thenm W X D b d) z0 z.
Local Definition A := square W X B p a b z0 z.
Local Definition leg which := normalized_leg_change W X B p a b z0 which z.
Local Definition leg_type which := eqq W X a b
  (normalized_projection which W X B p a b z)
  (normalized_projection which W X B p a b z0).
Local Definition open_leg which := normalized_leg_change
  (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 z0) which (wk 1 z) (var 0).

Definition relative_one_leg_action which lambda mu change_lambda :=
  square_result_congruence 1 A (leg_type which) (open_leg which) lambda mu change_lambda.

Local Lemma leg_at which lambda :
  (open_leg which)[! [lambda]] = leg which lambda.
Proof.
  unfold open_leg, leg. rewrite normalized_leg_change_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [lambda]).
Qed.

Local Lemma carrier_substitution rho :
  sub_ty rho T = carrier (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b).
Proof.
  unfold T, carrier. cbv zeta.
  now rewrite subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
Qed.

Theorem relative_one_leg_action_typed Sigma Gamma which lambda mu change_lambda :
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
  derivable Sigma (j_tm Gamma mu A) ->
  derivable Sigma (j_tm Gamma change_lambda (eqT A lambda mu)) ->
  derivable Sigma (j_tm Gamma (relative_one_leg_action which lambda mu change_lambda)
    (eqT (leg_type which) (leg which lambda) (leg which mu))) /\
  derivable Sigma (j_tm Gamma (constant_result_congruence_beta 1 A (leg_type which) (open_leg which) lambda)
    (eqT (eqT (leg_type which) (leg which lambda) (leg which lambda))
      (relative_one_leg_action which lambda lambda (reflT A lambda)) (reflT (leg_type which) (leg which lambda)))).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lambda_type mu_type change_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lambda_type)) as A_type.
  pose proof (reflexivity_context_extend _ _ _ A_type) as frame.
  pose proof (fun t D typed => weaken_typed_term_aligned Sigma Gamma [A] t D checked frame typed) as wk_arg.
  pose proof (wk_arg _ _ pt) as p'.
  pose proof (wk_arg _ _ at') as a'.
  pose proof (wk_arg _ _ bt) as b'.
  pose proof (wk_arg _ _ z0t) as z0'.
  pose proof (wk_arg _ _ zt) as z'.
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A frame eq_refl) as lambda'.
  cbn [length] in p', a', b', z0', z'.
  unfold wk_ty in p', a', b', z0', z', lambda'.
  rewrite !ren_ty_as_sub in p', a', b', z0', z', lambda'.
  rewrite carrier_substitution, <- !wk_as_sub in z0', z'.
  assert (map_shift : forall u v,
    sub_ty (fun i => var (1+i)) (mapT u v) = mapT (wk 1 u) (wk 1 v)).
  { intros u v. change (mapT (sub (fun i => var (1+i)) u) (sub (fun i => var (1+i)) v) =
      mapT (wk 1 u) (wk 1 v)). now rewrite <- !wk_as_sub. }
  rewrite map_shift in p', a', b'.
  unfold A, square in lambda'. cbv zeta in lambda'.
  rewrite subst_eqq, !subst_thenm, !pull_substitution, !diagonal_substitution, <- !wk_as_sub in lambda'.
  destruct (normalized_leg_change_with_beta (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 z0) Sigma (A :: Gamma) which (wk 1 z) (var 0)
    checked (wk_arg _ _ Wt) (wk_arg _ _ Xt) (wk_arg _ _ Bt) p' a' b' z0' z' lambda')
    as [open_type _].
  assert (open_typed : derivable Sigma (j_tm (A :: Gamma) (open_leg which) (wk_ty 1 (leg_type which)))).
  { unfold leg_type, wk_ty. rewrite ren_ty_as_sub, subst_eqq, !normalized_projection_substitution.
    now rewrite <- !wk_as_sub. }
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma which z lambda
    checked Wt Xt Bt pt at' bt z0t zt lambda_type) as [leg_typed _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked leg_typed)) as leg_formed.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (constant_result_congruence_typed Sigma Gamma 1 A (leg_type which)
    (open_leg which) lambda mu change_lambda checked A_type leg_formed gap
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t leg_formed)
    open_typed lambda_type mu_type change_type) as action.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ action) as beta.
  fold (relative_one_leg_action which lambda mu change_lambda) in action.
  fold (relative_one_leg_action which lambda lambda (reflT A lambda)) in beta.
  rewrite (leg_at which lambda), (leg_at which mu) in action.
  rewrite (leg_at which lambda) in beta. split; [exact action|exact beta].
Qed.
End Legs.

Lemma relative_one_leg_action_substitution rho W X B p a b z0 z which lambda mu change_lambda :
  sub rho (relative_one_leg_action W X B p a b z0 z which lambda mu change_lambda) =
  relative_one_leg_action (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) (sub rho z) which (sub rho lambda) (sub rho mu) (sub rho change_lambda).
Proof.
  unfold relative_one_leg_action.
  rewrite constant_result_congruence_substitution.
  unfold A, square, leg_type, open_leg. cbv zeta.
  rewrite !subst_eqq, !subst_thenm, !pull_substitution, !diagonal_substitution,
    !normalized_projection_substitution, normalized_leg_change_substitution.
  now rewrite !sub_wk_ambient.
Qed.
