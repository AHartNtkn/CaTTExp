(* Explicit transport of a raw commuting triangle along either leg comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CommonStartCancellation
  CommonStartReflexiveComparison ConeSubstitution CylinderEvaluationPostcomposition
  DiagonalPathComparison DiagonalPathSubstitution DiagonalReadbackConeMacro DiagonalRetractionPasting
  NamedTermSubstitution PasteSubstitution PullbackSquareSubstitution PullbackConeSquareEndpointRebase PullbackProjectionComparison PostUnaryEqComparison Presupposition PullbackConeComparison ResultTypeFormation
  PullbackFormation PullbackSquareProjectionRestriction ProductProjectionTyping SourceSubstitution RelativeZeroReverseSquare SphereBridgeTyping.
Import ListNotations.
Module M := DiagonalReadbackConeMacro.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition sent := RelativeZeroReverseSquare.sent.
Local Definition compose := PullbackConeComparison.square_chain.
Local Definition chain := cylinder_endpoint_chain.
Local Definition prefix := CommonStartCancellation.prefix_comparison.
Local Definition unit := path_chain_right_unit.
Local Definition reverse := reverse_path_comparison.
Section Transport.
Context (W X B p b f : tm).
Local Definition u := M.projected W X B p f 1.
Local Definition w := M.projected W X B p f 2.
Local Definition U := thenm W X B u p.
Local Definition V := thenm W X B w p.
Local Definition C := thenm W X B b p.
Local Definition S := M.square W X B p f.
Local Definition P l := post W X B u b p l.
Local Definition Q r := post W X B w b p r.
Local Definition L l := chain W B U C C (P l) (reflT (mapT W B) C).
Local Definition R r := chain W B U V C S (Q r).
Local Definition H := M.H W X B p b f.
Definition diagonal_raw_square_right l r s h e :=
  compose W B U C (L l) (R r) (R s) h
    (prefix W B U V C S (Q r) (Q s) (sent W X B p w b r s e)).
Definition diagonal_raw_square_left l m r h e :=
  compose W B U C (L m) (P m) (R r)
    (reverse W B U C (P m) (L m) (unit W B U C (P m)))
    (compose W B U C (P m) (P l) (R r)
      (reverse W B U C (P l) (P m) (sent W X B p u b l m e))
      (compose W B U C (P l) (L l) (R r) (unit W B U C (P l)) h)).

Local Ltac endpoints checked h lhs rhs :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h))) as [lhs rhs].
Theorem diagonal_raw_square_right_typed Sigma Gamma l r s h e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W (M.D X B p))) ->
  derivable Sigma (j_tm Gamma l (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X w b)) ->
  derivable Sigma (j_tm Gamma s (eqm W X w b)) ->
  derivable Sigma (j_tm Gamma h (H l r)) ->
  derivable Sigma (j_tm Gamma e (eqq W X w b r s)) ->
  derivable Sigma (j_tm Gamma (diagonal_raw_square_right l r s h e) (H l s)).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type l_type r_type s_type h_type e_type.
  endpoints checked r_type w_type ignored.
  endpoints checked l_type u_type ignored'.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type u_type p_type) as U_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type w_type p_type) as V_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as C_type.
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type w_type b_type r_type s_type e_type) as posted.
  cbv zeta in posted. rewrite post_unary_eq_comparison_type in posted.
  endpoints checked posted Qr_type Qs_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type)
    as q0_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type B_type p_type p_type) as [q1_type square_type].
  pose proof (PullbackSquareProjectionRestriction.restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type D_type X_type X_type B_type f_type q0_type q1_type p_type p_type square_type) as S_type.
  endpoints checked h_type Ll_type Rr_type.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ W_type B_type
    U_type V_type C_type S_type Qs_type) as Rs_type.
  pose proof (CommonStartCancellation.prefix_comparison_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type V_type C_type S_type Qr_type Qs_type posted) as move.
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type C_type Ll_type Rr_type Rs_type h_type move).
Qed.
Theorem diagonal_raw_square_left_typed Sigma Gamma l m r h e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma m (eqm W X u b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X w b)) ->
  derivable Sigma (j_tm Gamma h (H l r)) ->
  derivable Sigma (j_tm Gamma e (eqq W X u b l m)) ->
  derivable Sigma (j_tm Gamma (diagonal_raw_square_left l m r h e) (H m r)).
Proof.
  intros checked W_type X_type B_type p_type b_type l_type m_type r_type h_type e_type.
  endpoints checked l_type u_type ignored.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type u_type p_type) as U_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as C_type.
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type u_type b_type l_type m_type e_type) as posted.
  cbv zeta in posted. rewrite post_unary_eq_comparison_type in posted.
  endpoints checked posted Pl_type Pm_type.
  endpoints checked h_type Ll_type Rr_type.
  pose proof (path_chain_right_unit_typed _ _ _ _ _ _ _ W_type B_type U_type C_type Pl_type) as left_unit.
  pose proof (path_chain_right_unit_typed _ _ _ _ _ _ _ W_type B_type U_type C_type Pm_type) as right_unit.
  endpoints checked right_unit discarded Lm_type.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _ W_type B_type U_type C_type
    Pl_type Pm_type posted) as reverse_posted.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _ W_type B_type U_type C_type
    Pm_type Lm_type right_unit) as reverse_right_unit.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type C_type Pl_type Ll_type Rr_type left_unit h_type) as trim.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type C_type Pm_type Pl_type Rr_type reverse_posted trim) as change_left.
  exact (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type C_type Lm_type Pm_type Rr_type reverse_right_unit change_left).
Qed.
End Transport.

Local Lemma subst_prefix rho W B u a b l h k e :
  sub rho (prefix W B u a b l h k e) =
  prefix (sub rho W) (sub rho B) (sub rho u) (sub rho a) (sub rho b)
    (sub rho l) (sub rho h) (sub rho k) (sub rho e).
Proof. unfold prefix, CommonStartCancellation.prefix_comparison. now rewrite subst_gencoh. Qed.
Local Lemma subst_unit rho W B u b l :
  sub rho (unit W B u b l) = unit (sub rho W) (sub rho B) (sub rho u) (sub rho b) (sub rho l).
Proof. unfold unit, path_chain_right_unit. now rewrite subst_gencoh. Qed.
Local Lemma subst_sent rho W X B p a b l r e :
  sub rho (sent W X B p a b l r e) =
  sent (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho l) (sub rho r) (sub rho e).
Proof. apply RelativeZeroReverseSquare.sub_sent. Qed.
Local Lemma subst_S rho W X B p f :
  sub rho (S W X B p f) =
  S (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho f).
Proof.
  unfold S, M.square, M.leg.
  now rewrite cone_square_path_substitution, M.subst_D, !subst_pull_part.
Qed.
Lemma diagonal_raw_square_right_substitution rho W X B p b f l r s h e :
  sub rho (diagonal_raw_square_right W X B p b f l r s h e) =
  diagonal_raw_square_right (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho b)
    (sub rho f) (sub rho l) (sub rho r) (sub rho s) (sub rho h) (sub rho e).
Proof.
  unfold diagonal_raw_square_right, compose, L, R, U, V, C, P, Q, u, w, chain.
  rewrite !CommonStartReflexiveComparison.sub_square_chain, subst_prefix, subst_sent,
    !DiagonalPathSubstitution.sub_chain, subst_reflT, subst_S,
    !CommonStartReflexiveComparison.sub_post, !subst_thenm, !M.subst_projected.
  reflexivity.
Qed.
Lemma diagonal_raw_square_left_substitution rho W X B p b f l m r h e :
  sub rho (diagonal_raw_square_left W X B p b f l m r h e) =
  diagonal_raw_square_left (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho b)
    (sub rho f) (sub rho l) (sub rho m) (sub rho r) (sub rho h) (sub rho e).
Proof.
  unfold diagonal_raw_square_left, compose, reverse, L, R, U, V, C, P, Q, u, w, chain.
  rewrite !CommonStartReflexiveComparison.sub_square_chain, !CommonStartReflexiveComparison.sub_reverse_comparison,
    !subst_unit, subst_sent, !DiagonalPathSubstitution.sub_chain, !subst_reflT, subst_S,
    !CommonStartReflexiveComparison.sub_post, !subst_thenm, !M.subst_projected.
  reflexivity.
Qed.
