(* The normalized observations reflect the equality between two diagonal paths. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityDifferenceReadback EqualityPathTransport EqualityRebasePathCongruence
  Presupposition PullbackFormation RelativeOneObservationAction RelativeOneObservationReadback
  RelativeOneObservedPathEta RelativeOneReadbackComparison RelativeOneReadbackFrame RelativeZeroNormalizedBaseCube
  RelativeZeroProjectionBeta RelativeZeroTransportNormalization ResultTypeFormation.
Import ListNotations.
Local Opaque glue postc pull_sg thenm.

Section Reflect.
Context (W X B p a b z0 z lambda mu lc rc : tm).
Local Definition T :=
  let D := pull X X B p p in let d := diagonal X B p in
  eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition L := eqq W X a b (normalized_projection true W X B p a b z) (normalized_projection true W X B p a b z0).
Local Definition R := eqq W X a b (normalized_projection false W X B p a b z) (normalized_projection false W X B p a b z0).
Local Definition left := normalized_leg_change W X B p a b z0 true z.
Local Definition right := normalized_leg_change W X B p a b z0 false z.
Local Definition cube := normalized_base_cube W X B p a b z0 z.
Local Definition cube_type := relative_one_observation_cube_type W X B p a b z0 z (left lambda) (right lambda).
Local Definition transport :=
  relative_one_observation_transport W X B p a b z0 z (left lambda) (left mu) (right lambda) (right mu) lc rc (cube mu).
Local Definition back_type := eqT T z z0.
Local Definition out_type := eqT T z0 z.
Definition relative_one_observation_displacement_type := eqT cube_type transport (cube lambda).

Theorem relative_one_observation_reflects Sigma Gamma agreement :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda out_type) ->
  derivable Sigma (j_tm Gamma mu out_type) ->
  derivable Sigma (j_tm Gamma lc (eqT L (left lambda) (left mu))) ->
  derivable Sigma (j_tm Gamma rc (eqT R (right lambda) (right mu))) ->
  derivable Sigma (j_tm Gamma agreement relative_one_observation_displacement_type) ->
  exists comparison, derivable Sigma (j_tm Gamma comparison (eqT out_type lambda mu)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt mt lct rct agreement_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0t)) as Tt.
  assert (Tgap : derivable Sigma (j_side (s_gap Eq 1 T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (relative_one_readback_frame_inhabited W X B p a b z0 Sigma Gamma checked Wt Xt Bt pt at' bt z0t) as [G Gt].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma true z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt) as [l_lambda _].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma true z mu
    checked Wt Xt Bt pt at' bt z0t zt mt) as [l_mu _].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma false z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt) as [r_lambda _].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma false z mu
    checked Wt Xt Bt pt at' bt z0t zt mt) as [r_mu _].
  pose proof (normalized_base_cube_typed W X B p a b z0 Sigma Gamma z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt) as c_lambda.
  pose proof (normalized_base_cube_typed W X B p a b z0 Sigma Gamma z mu
    checked Wt Xt Bt pt at' bt z0t zt mt) as c_mu.
  pose proof (relative_one_observation_transport_typed W X B p a b z0 z Sigma Gamma checked Wt Xt Bt pt at' bt z0t zt
    (left lambda) (left mu) (right lambda) (right mu) lc rc (cube mu)
    l_lambda l_mu r_lambda r_mu lct rct c_mu) as trans_type.
  destruct (relative_one_readback_transport_change_inhabited W X B p a b z0 z G (left mu) (right mu) (cube mu)
    Sigma Gamma (left lambda) (right lambda) lc rc checked Wt Xt Bt pt at' bt z0t zt
    l_lambda l_mu r_lambda r_mu lct rct c_mu Gt) as [pair pair_type].
  destruct (relative_one_readback_cube_change_inhabited W X B p a b z0 G z (left lambda) (right lambda)
    Sigma Gamma transport (cube lambda) agreement checked Gt zt l_lambda r_lambda trans_type c_lambda agreement_type)
    as [fiber fiber_type].
  set (read := relative_one_observed_readback W X B p a b z0 G z).
  set (adjusted := relative_one_observed_readback_adjusted W X B p a b z0 G z).
  set (read_trans := G[! [transport;right lambda;left lambda;z]]).
  change (derivable Sigma (j_tm Gamma pair (eqT back_type read_trans (read mu)))) in pair_type.
  change (derivable Sigma (j_tm Gamma fiber (eqT back_type read_trans (read lambda)))) in fiber_type.
  pose proof (relative_one_observed_readback_typed W X B p a b z0 Sigma Gamma G z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt Gt) as read_l.
  pose proof (relative_one_observed_readback_typed W X B p a b z0 Sigma Gamma G z mu
    checked Wt Xt Bt pt at' bt z0t zt mt Gt) as read_m.
  pose proof (relative_one_readback_instance_typed W X B p a b z0 Sigma Gamma G z (left lambda) (right lambda) transport
    checked Gt zt l_lambda r_lambda trans_type) as read_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked read_l)) as back_formed.
  assert (B_gap : derivable Sigma (j_side (s_gap Eq 1 back_type)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  change (derivable Sigma (j_tm Gamma (read lambda) back_type)) in read_l.
  change (derivable Sigma (j_tm Gamma (read mu) back_type)) in read_m.
  change (derivable Sigma (j_tm Gamma read_trans back_type)) in read_t.
  assert (back_shape : forall x y, eqT back_type x y = cell Eq 1 back_type x y).
  { intros x y. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ back_formed). }
  rewrite !back_shape in pair_type,fiber_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ back_formed read_l) as id_l.
  change (derivable Sigma (j_tm Gamma (reflT back_type (read lambda)) (eqT back_type (read lambda) (read lambda)))) in id_l.
  rewrite back_shape in id_l.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 back_type (read lambda) (read lambda) read_trans
    (reflT back_type (read lambda)) fiber checked back_formed B_gap read_l read_l read_t id_l fiber_type) as inverse_fiber.
  pose proof (target_transport_typed Sigma Gamma 1 back_type (read lambda) read_trans (read mu) _ _
    checked back_formed B_gap read_l read_t read_m inverse_fiber pair_type) as read_eq.
  rewrite <- back_shape in read_eq.
  set (seed := relative_one_observed_readback_base W X B p a b z0 G).
  pose proof (relative_one_observed_readback_base_typed W X B p a b z0 Sigma Gamma G checked Wt Xt Bt pt at' bt z0t Gt) as seed_type.
  pose proof (equality_path_rebase_path_change_typed 1 T z0 z0 z seed Sigma Gamma (read lambda) (read mu) _
    checked Tt Tgap z0t z0t zt seed_type read_l read_m read_eq) as adjust_eq.
  destruct (relative_one_observed_readback_agrees_typed W X B p a b z0 Sigma Gamma G z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt Gt) as [eta_l eta_l_type].
  destruct (relative_one_observed_readback_agrees_typed W X B p a b z0 Sigma Gamma G z mu
    checked Wt Xt Bt pt at' bt z0t zt mt Gt) as [eta_m eta_m_type].
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 T z0 z0 z seed (read lambda)
    checked Tt Tgap z0t z0t zt seed_type read_l) as adj_l.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 T z0 z0 z seed (read mu)
    checked Tt Tgap z0t z0t zt seed_type read_m) as adj_m.
  change (derivable Sigma (j_tm Gamma (adjusted lambda) out_type)) in adj_l.
  change (derivable Sigma (j_tm Gamma (adjusted mu) out_type)) in adj_m.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as out_formed.
  assert (out_gap : derivable Sigma (j_side (s_gap Eq 1 out_type)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (out_shape : forall x y, eqT out_type x y = cell Eq 1 out_type x y).
  { intros x y. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ out_formed). }
  let step := lazymatch type of adjust_eq with derivable _ (j_tm _ ?step _) => step end in
  change (derivable Sigma (j_tm Gamma step (eqT out_type (adjusted lambda) (adjusted mu)))) in adjust_eq.
  change (derivable Sigma (j_tm Gamma eta_l (eqT out_type (adjusted lambda) lambda))) in eta_l_type.
  change (derivable Sigma (j_tm Gamma eta_m (eqT out_type (adjusted mu) mu))) in eta_m_type.
  rewrite !out_shape in adjust_eq,eta_l_type,eta_m_type |- *.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 out_type (adjusted lambda) (adjusted mu) mu _ eta_m
    checked out_formed out_gap adj_l adj_m mt adjust_eq eta_m_type) as chain.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ out_formed lt) as id_lambda.
  change (derivable Sigma (j_tm Gamma (reflT out_type lambda) (eqT out_type lambda lambda))) in id_lambda.
  rewrite out_shape in id_lambda.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 out_type lambda lambda (adjusted lambda)
    (reflT out_type lambda) eta_l checked out_formed out_gap lt lt adj_l id_lambda eta_l_type) as inverse_eta.
  eexists. exact (equality_path_rebase_typed Sigma Gamma true 1 out_type lambda (adjusted lambda) mu _ _
    checked out_formed out_gap lt adj_l mt inverse_eta chain).
Qed.
End Reflect.
