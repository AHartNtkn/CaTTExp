(* Track a chosen raw leg recovery through postcomposition. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommonStartCancellationRoundTrip CommonStartPostedChange
  CommonStartSquareFactorization CubeComposition DiagonalPathComparison
  DiagonalRetractionPasting PostUnaryCube PostUnaryEqComparison Presupposition
  PullbackConeComparison ProductProjectionTyping ResultTypeFormation.

Local Definition post := DiagonalRetractionPasting.post.
Local Definition sent W X B p a b r s e :=
  term (post_unary_eq_comparison W X B a b r s e p).
Local Definition chain := PullbackConeComparison.square_chain.

Theorem common_start_posted_recovery Sigma Gamma W X B p u a b l r s beta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma u (mapT W X)) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u a)) ->
  derivable Sigma (j_tm Gamma r (eqm W X u b)) -> derivable Sigma (j_tm Gamma s (eqm W X u b)) ->
  let h := common_start W X u a b l r in let k := common_start W X u a b l s in
  derivable Sigma (j_tm Gamma beta (eqq W X a b h k)) ->
  let E := common_start_recover_right W X u a b l r s beta in
  let U := thenm W X B u p in let A := thenm W X B a p in let C := thenm W X B b p in
  let L := post W X B u a p l in let R := post W X B u b p r in let S := post W X B u b p s in
  let H := post W X B a b p h in let K := post W X B a b p k in
  let I := common_start W B U A C L R in let J := common_start W B U A C L S in
  derivable Sigma (j_tm Gamma E (eqq W X u b r s)) /\
  exists agreement, derivable Sigma (j_tm Gamma agreement (eqT (eqq W B A C H J)
    (chain W B A C H K J (sent W X B p a b h k beta) (posted_common_start W X B p u a b l s))
    (chain W B A C H I J (posted_common_start W X B p u a b l r)
      (common_start_change_right W B U A C L R S (sent W X B p u b r s E))))).
Proof.
  intros checked W_type X_type B_type p_type u_type a_type b_type l_type r_type s_type
    h k beta_type E U A C L R S H K I J.
  destruct (common_start_recover_right_round_trip _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type u_type a_type b_type l_type r_type s_type beta_type) as [E_type [agree agree_type]].
  fold E in E_type, agree_type. split; [exact E_type|].
  pose proof (common_start_posted_change_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type u_type a_type b_type l_type r_type s_type E_type) as natural.
  pose proof (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type X_type u_type a_type b_type l_type r_type)
    as h_type.
  pose proof (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type X_type u_type a_type b_type l_type s_type)
    as k_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked agree_type))) as [raw_image_type _].
  pose proof (post_unary_cube_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type a_type b_type h_type k_type raw_image_type beta_type agree_type) as posted.
  cbv zeta in posted.
  rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted.
  pose proof (posted_common_start_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type u_type a_type b_type l_type r_type) as start_r.
  pose proof (posted_common_start_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type u_type a_type b_type l_type s_type) as start_s.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked start_r))) as [H_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked start_s))) as [K_type J_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked posted))) as [left_type right_type].
  pose proof (ProductProjectionTyping.thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as A_type.
  pose proof (ProductProjectionTyping.thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as C_type.
  pose proof (cube_append_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type A_type C_type
    H_type K_type J_type start_s left_type right_type posted) as append.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked natural))) as [source_type middle_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked append))) as [_ target_type].
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type A_type C_type H_type J_type source_type middle_type target_type natural append) as total.
  eexists. exact (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type A_type C_type H_type J_type source_type target_type total).
Qed.
