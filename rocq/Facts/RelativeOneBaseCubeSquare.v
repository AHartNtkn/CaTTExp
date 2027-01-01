(* Express a normalized base cube as the square consumed by diagonal readback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DiagonalRetractionPasting EqualityDifferenceReadback
  EqualityPathTransport Presupposition ProductProjectionTyping PullbackConeComparison RelativeZeroBaseComparison
  EqualityEndpointTransport RelativeZeroProjectionBeta RelativeZeroTransportNormalization ResultTypeFormation SphereBridgeTyping SquareChainTransport.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Convert.
Context (W X B p a b z0 z left right cube : tm).
Local Definition T := RelativeZeroTransportNormalization.T W X B p a b.
Local Definition K := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition first q := normalized_projection true W X B p a b q.
Local Definition second q := normalized_projection false W X B p a b q.
Local Definition X0 := P (first z0).
Local Definition X1 := P (first z).
Local Definition Y0 := P (second z0).
Local Definition Y1 := P (second z).
Local Definition base := relative_zero_base_comparison W X B p a b.
Local Definition moved := equality_endpoint_transport 1 K X0 Y0 X1 Y1 (base z0) left right.
Local Definition T0 := eqq W B (thenm W X B a p) (thenm W X B b p) X1 Y1.
Local Definition U := eqq W B (thenm W X B a p) (thenm W X B b p) X1 Y0.
Local Definition reverse_cube :=
  equality_path_rebase false 1 T0 (base z) (base z) moved (reflT T0 (base z)) cube.
Local Definition moved_left := target_transport 1 K X1 X0 Y0 left (base z0).
Local Definition along_right := target_transport 1 K X1 Y1 Y0 (base z) right.
Local Definition core :=
  transport_from_difference 1 K X1 Y1 Y0 moved_left right (base z) reverse_cube.
Local Definition chain := PullbackConeComparison.square_chain W B (thenm W X B a p) (thenm W X B b p).
Local Definition left_square := chain X1 Y1 Y0 (base z) right.
Local Definition right_square := chain X1 X0 Y0 left (base z0).
Local Definition compare_path := square_chain_transport W B (thenm W X B a p) (thenm W X B b p).
Local Definition first_step := equality_path_rebase false 1 U left_square left_square along_right
  (reflT U left_square) (compare_path Y1 Y0 right X1 (base z)).
Local Definition second_step := equality_path_rebase true 1 U left_square along_right moved_left first_step core.
Definition relative_one_base_cube_square :=
  equality_path_rebase true 1 U left_square moved_left right_square second_step
    (compare_path X0 Y0 (base z0) X1 left).

Theorem relative_one_base_cube_square_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma left (eqT K X1 X0)) ->
  derivable Sigma (j_tm Gamma right (eqT K Y1 Y0)) ->
  derivable Sigma (j_tm Gamma cube (eqT T0 moved (base z))) ->
  derivable Sigma (j_tm Gamma relative_one_base_cube_square (eqT U left_square right_square)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt l_type r_type cube_type.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma checked Wt Xt Bt pt at' bt z0t)
    as [l0 [r0 b0]].
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma checked Wt Xt Bt pt at' bt zt)
    as [l1 [r1 bz]].
  assert (post_typed : forall t, derivable Sigma (j_tm Gamma t (eqm W X a b)) -> derivable Sigma (j_tm Gamma (P t) K)).
  { intros t Tt. exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Bt at' bt Tt pt). }
  pose proof (post_typed _ l0) as x0t.
  pose proof (post_typed _ l1) as x1t.
  pose proof (post_typed _ r0) as y0t.
  pose proof (post_typed _ r1) as y1t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x0t)) as K_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_endpoint_transport_typed Sigma Gamma 1 K X0 Y0 X1 Y1
    (base z0) left right checked K_type gap x0t y0t x1t y1t b0 l_type r_type) as moved_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked bz)) as T0_type.
  assert (T0_gap : derivable Sigma (j_side (s_gap Eq 1 T0)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ T0_type bz) as base_id.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 T0 _ _ _ _ _
    checked T0_type T0_gap bz bz moved_type base_id cube_type) as reversed.
  pose proof (target_transport_typed Sigma Gamma 1 K _ _ _ _ _
    checked K_type gap x1t x0t y0t l_type b0) as moved_left_type.
  pose proof (transport_from_difference_typed 1 K X1 Y1 Y0 moved_left right Sigma Gamma (base z) reverse_cube
    checked K_type gap x1t y1t y0t moved_left_type r_type bz reversed) as core_type.
  pose proof (target_transport_typed Sigma Gamma 1 K _ _ _ _ _
    checked K_type gap x1t y1t y0t bz r_type) as along_right_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Bt at' pt) as A'.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Bt bt pt) as B'.
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W B (thenm W X B a p) (thenm W X B b p)
    X1 Y1 Y0 (base z) right Wt Bt A' B' x1t y1t y0t bz r_type) as left_square_type.
  pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W B (thenm W X B a p) (thenm W X B b p)
    X1 X0 Y0 left (base z0) Wt Bt A' B' x1t x0t y0t l_type b0) as right_square_type.
  pose proof (square_chain_transport_typed W B (thenm W X B a p) (thenm W X B b p) Y1 Y0 right Sigma Gamma X1 (base z)
    checked Wt Bt A' B' x1t y1t y0t bz r_type) as left_agreement.
  pose proof (square_chain_transport_typed W B (thenm W X B a p) (thenm W X B b p) X0 Y0 (base z0) Sigma Gamma X1 left
    checked Wt Bt A' B' x1t x0t y0t l_type b0) as right_agreement.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left_square_type)) as U_type.
  assert (U_gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type left_square_type) as id_left.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 U _ _ _ _ _
    checked U_type U_gap left_square_type left_square_type along_right_type id_left left_agreement) as step1.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 U _ _ _ _ _
    checked U_type U_gap left_square_type along_right_type moved_left_type step1 core_type) as step2.
  exact (equality_path_rebase_typed Sigma Gamma true 1 U _ _ _ _ _
    checked U_type U_gap left_square_type moved_left_type right_square_type step2 right_agreement).
Qed.
End Convert.
