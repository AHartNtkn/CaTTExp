(* Cancel the common-start normalization of a square comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CommonStartCancellation
  CommonStartSquareFactorization CommonStartSquareInjectivity CommonStartSquareNaturality
  CubeComposition CylinderEvaluationPostcomposition DiagonalPathComparison Presupposition
  PullbackConeComparison ResultTypeFormation SquarePastingAlgebra.
Local Definition chain := cylinder_endpoint_chain.
Local Definition compose := PullbackConeComparison.square_chain.
Local Definition prefix := CommonStartCancellation.prefix_comparison.
Local Definition next := common_start_change_right.
Local Definition start := common_start.
Local Ltac endpoints checked h lhs rhs :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h))) as [lhs rhs].

Theorem common_start_square_denormalize Sigma Gamma W B u w a b S l0 l1 r0 r1 s0 s1 E F G L R cube :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma w (mapT W B)) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma S (eqm W B u w)) ->
  derivable Sigma (j_tm Gamma l0 (eqm W B u a)) -> derivable Sigma (j_tm Gamma l1 (eqm W B w a)) ->
  derivable Sigma (j_tm Gamma r0 (eqm W B u b)) -> derivable Sigma (j_tm Gamma r1 (eqm W B w b)) ->
  derivable Sigma (j_tm Gamma s0 (eqm W B u b)) -> derivable Sigma (j_tm Gamma s1 (eqm W B w b)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u a l0 (chain W B u w a S l1))) ->
  derivable Sigma (j_tm Gamma F (eqq W B u b r0 (chain W B u w b S r1))) ->
  derivable Sigma (j_tm Gamma G (eqq W B u b s0 (chain W B u w b S s1))) ->
  derivable Sigma (j_tm Gamma L (eqq W B u b r0 s0)) ->
  derivable Sigma (j_tm Gamma R (eqq W B w b r1 s1)) ->
  let i := start W B u a b l0 r0 in let j := start W B w a b l1 r1 in
  let n := start W B u a b l0 s0 in let k := start W B w a b l1 s1 in
  derivable Sigma (j_tm Gamma cube (eqT (eqq W B a b i k)
    (compose W B a b i j k (common_start_comparison W B u w a b S l0 l1 r0 r1 E F)
      (next W B w a b l1 r1 s1 R))
    (compose W B a b i n k (next W B u a b l0 r0 s0 L)
      (common_start_comparison W B u w a b S l0 l1 s0 s1 E G)))) ->
  let r := chain W B u w b S r1 in let s := chain W B u w b S s1 in
  exists agreement, derivable Sigma (j_tm Gamma agreement (eqT (eqq W B u b r0 s)
    (compose W B u b r0 r s F (prefix W B u w b S r1 s1 R))
    (compose W B u b r0 s0 s L G))).
Proof.
  intros checked W_type B_type u_type w_type a_type b_type S_type l0_type l1_type
    r0_type r1_type s0_type s1_type E_type F_type G_type L_type R_type i j n k cube_type r s.
  pose proof (common_start_square_change_right_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type w_type a_type b_type S_type l0_type l1_type r0_type r1_type s1_type
    E_type F_type R_type) as on_right.
  pose proof (common_start_square_change_left_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type w_type a_type b_type S_type l0_type l1_type r0_type s1_type s0_type
    E_type G_type L_type) as on_left.
  unfold common_start_square_change_right_type in on_right.
  unfold common_start_square_change_left_type in on_left.
  cbv zeta in on_right, on_left.
  endpoints checked on_right before_right after_right.
  endpoints checked on_left before_left after_left.
  pose proof (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type B_type u_type a_type b_type l0_type r0_type)
    as i_type.
  pose proof (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type B_type w_type a_type b_type l1_type s1_type)
    as k_type.
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    i_type k_type before_right after_right on_right) as orient_right.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    i_type k_type after_right before_right before_left orient_right cube_type) as cross.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type a_type b_type
    i_type k_type after_right before_left after_left cross on_left) as normalized.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type B_type
    u_type w_type b_type S_type r1_type) as r_type.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type B_type
    u_type w_type b_type S_type s1_type) as s_type.
  pose proof (CommonStartCancellation.prefix_comparison_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type w_type b_type S_type r1_type s1_type R_type) as prefix_R.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type b_type r0_type r_type s_type F_type prefix_R) as raw_left.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type b_type r0_type s0_type s_type L_type G_type) as raw_right.
  pose proof (common_start_change_right_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l0_type r0_type s_type raw_left) as norm_left.
  pose proof (common_start_change_right_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l0_type r0_type s_type raw_right) as norm_right.
  endpoints checked norm_left ignored mid_type.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type B_type
    u_type w_type a_type S_type l1_type) as ell_type.
  pose proof (common_start_change_left_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type s_type l0_type ell_type E_type) as change_left.
  pose proof (common_start_drop_prefix_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type w_type a_type b_type S_type l1_type s1_type) as drop_prefix.
  endpoints checked drop_prefix bridge_type ignored'.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type a_type b_type mid_type bridge_type k_type change_left drop_prefix) as tail_type.
  destruct (cube_cancel_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ checked W_type B_type a_type b_type
    i_type mid_type k_type tail_type norm_left norm_right normalized) as [small small_type].
  exact (common_start_change_right_injective _ _ _ _ _ _ _ _ _ _ _ _ _ checked W_type B_type
    u_type a_type b_type l0_type r0_type s_type raw_left raw_right small_type).
Qed.
