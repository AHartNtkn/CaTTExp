(* Compare cone readbacks after compatible changes of the projection paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalRawSquareTransport DiagonalReadbackConeMacro
  DiagonalReadbackLegCongruence DiagonalReadbackSquareCongruence DiagonalPathComparison
  Presupposition PullbackFormation PullbackConeComparison ResultTypeFormation.
Module M := DiagonalReadbackConeMacro.
Local Definition readback := diagonal_readback_cone.
Local Definition type := DiagonalReadbackLegCongruence.readback_type.
Local Definition leg := DiagonalReadbackLegCongruence.leg_type.
Local Ltac endpoints checked h lhs rhs :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h))) as [lhs rhs].
Theorem diagonal_readback_coherent_change Sigma Gamma W X B p b f l r l' r' h h' e d q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W (M.D X B p))) ->
  derivable Sigma (j_tm Gamma l (leg true W X B p b f)) ->
  derivable Sigma (j_tm Gamma r (leg false W X B p b f)) ->
  derivable Sigma (j_tm Gamma l' (leg true W X B p b f)) ->
  derivable Sigma (j_tm Gamma r' (leg false W X B p b f)) ->
  derivable Sigma (j_tm Gamma h (M.H W X B p b f l r)) ->
  derivable Sigma (j_tm Gamma h' (M.H W X B p b f l' r')) ->
  derivable Sigma (j_tm Gamma e (eqT (leg true W X B p b f) l l')) ->
  derivable Sigma (j_tm Gamma d (eqT (leg false W X B p b f) r r')) ->
  let H := diagonal_raw_square_right W X B p b f l r r' h d in
  let K := diagonal_raw_square_left W X B p b f l l' r' H e in
  derivable Sigma (j_tm Gamma q (eqT (M.H W X B p b f l' r') K h')) ->
  exists comparison, derivable Sigma (j_tm Gamma comparison (eqT (type W X B p b f)
    (readback W X B p b f l r h) (readback W X B p b f l' r' h'))).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type l_type r_type l'_type r'_type
    h_type h'_type e_type d_type H K q_type.
  endpoints checked q_type K_type unused_target_square.
  pose proof (diagonal_raw_square_right_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type b_type f_type l_type r_type r'_type h_type d_type) as H_type.
  destruct (diagonal_readback_leg_congruence false W X B p b f l r h Sigma Gamma r' d checked
    W_type X_type B_type p_type b_type f_type l_type r_type h_type r'_type d_type) as [right right_type].
  destruct (diagonal_readback_leg_congruence true W X B p b f l r' H Sigma Gamma l' e checked
    W_type X_type B_type p_type b_type f_type l_type r'_type H_type l'_type e_type) as [left left_type].
  destruct (diagonal_readback_square_congruence _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type b_type f_type l'_type r'_type K_type h'_type q_type) as [square square_type].
  endpoints checked right_type middle_type initial_type.
  endpoints checked left_type shifted_type ignore.
  endpoints checked square_type ignore' final_type.
  endpoints checked initial_type center_type f'_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type D_type center_type f'_type middle_type initial_type right_type) as move_right.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type D_type center_type f'_type shifted_type middle_type left_type) as move_left.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type D_type center_type f'_type initial_type middle_type shifted_type move_right move_left) as move_legs.
  eexists. exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type D_type center_type f'_type initial_type shifted_type final_type move_legs square_type).
Qed.
