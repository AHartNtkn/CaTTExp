(* Equality between normalized comparisons detects equality between raw comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommonStartCancellation CommonStartCancellationRoundTrip
  CommonStartReflexiveComparison CommonStartSquareFactorization ConeSubstitution CubeComposition
  DiagonalPathComparison DiagonalPathSubstitution NamedTermSubstitution Presupposition
  RenamingSound ResultTypeFormation SourceSubstitution SquareResultCongruence SubstitutionJudgment TermFormation.
Import ListNotations.
Local Definition recover := common_start_recover_right.
Local Definition normalize := common_start_change_right.
Local Lemma sub_recover f W B u a b l r s e :
  sub f (recover W B u a b l r s e) =
  recover (sub f W) (sub f B) (sub f u) (sub f a) (sub f b) (sub f l) (sub f r) (sub f s) (sub f e).
Proof.
  unfold recover, common_start_recover_right, CommonStartCancellationRoundTrip.first_part,
    CommonStartCancellationRoundTrip.compose, CommonStartCancellationRoundTrip.chain,
    CommonStartCancellationRoundTrip.prefix, CommonStartCancellationRoundTrip.unspan.
  cbv zeta.
  rewrite !CommonStartReflexiveComparison.sub_square_chain, !CommonStartReflexiveComparison.sub_reverse_comparison.
  unfold CommonStartCancellation.prefix_comparison, CommonStartCancellation.unspan.
  now rewrite !subst_gencoh, !DiagonalPathSubstitution.sub_chain, !CommonStartReflexiveComparison.sub_common_start.
Qed.
Local Lemma recover_family_at W B u a b l r s e :
  (recover (wk 1 W) (wk 1 B) (wk 1 u) (wk 1 a) (wk 1 b) (wk 1 l) (wk 1 r) (wk 1 s) (var 0))[! [e]] =
  recover W B u a b l r s e.
Proof. change (sub (at_ [e]) (recover (wk 1 W) (wk 1 B) (wk 1 u) (wk 1 a) (wk 1 b) (wk 1 l) (wk 1 r) (wk 1 s) (var 0)) = recover W B u a b l r s e). rewrite sub_recover, !SourceSubstitution.subst_args_cancel_wk. reflexivity. Qed.
Local Ltac weaken checked frame hyp :=
  let w := fresh hyp "_wk" in
  pose proof (weaken_typed_term_aligned _ _ [_] _ _ checked frame hyp) as w.
Theorem common_start_change_right_injective Sigma Gamma W B u a b l r s E F h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma u (mapT W B)) -> derivable Sigma (j_tm Gamma a (mapT W B)) ->
  derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B u a)) -> derivable Sigma (j_tm Gamma r (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma s (eqm W B u b)) ->
  derivable Sigma (j_tm Gamma E (eqq W B u b r s)) ->
  derivable Sigma (j_tm Gamma F (eqq W B u b r s)) ->
  let U := normalize W B u a b l r s E in let V := normalize W B u a b l r s F in
  let T := eqq W B a b (common_start W B u a b l r) (common_start W B u a b l s) in
  derivable Sigma (j_tm Gamma h (eqT T U V)) ->
  exists raw, derivable Sigma (j_tm Gamma raw (eqT (eqq W B u b r s) E F)).
Proof.
  intros checked W_type B_type u_type a_type b_type l_type r_type s_type E_type F_type U V T h_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h_type))) as [U_type V_type].
  fold U T in U_type. fold V T in V_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked U_type)) as T_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked E_type)) as out_formed.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 T))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (frame : derivable Sigma (j_ctx (T :: Gamma))).
  { eapply derive; [apply r_ext|constructor; [exact T_formed|constructor]]. }
  assert (form : derivable Sigma (j_tm (T :: Gamma)
    (recover (wk 1 W) (wk 1 B) (wk 1 u) (wk 1 a) (wk 1 b) (wk 1 l) (wk 1 r) (wk 1 s) (var 0))
    (wk_ty 1 (eqq W B u b r s)))).
  { weaken checked frame W_type. weaken checked frame B_type. weaken checked frame u_type.
    weaken checked frame a_type. weaken checked frame b_type. weaken checked frame l_type.
    weaken checked frame r_type. weaken checked frame s_type.
    assert (last : derivable Sigma (j_tm (T :: Gamma) (var 0) (wk_ty 1 T))).
    { eapply derive; [apply r_tm; reflexivity|constructor; [exact frame|constructor]]. }
    exact (Logic.proj1 (common_start_recover_right_round_trip _ _ _ _ _ _ _ _ _ _ _
      checked W_type_wk B_type_wk u_type_wk a_type_wk b_type_wk l_type_wk r_type_wk s_type_wk last)). }
  pose proof (square_result_congruence_typed _ _ 1 T W B u b r s _ U V h
    checked T_formed out_formed gap form U_type V_type h_type) as lifted.
  rewrite !recover_family_at in lifted.
  pose proof (common_start_recover_raw_round_trip_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l_type r_type s_type E_type) as round_E.
  pose proof (common_start_recover_raw_round_trip_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type u_type a_type b_type l_type r_type s_type F_type) as round_F.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked lifted))) as [E'_type F'_type].
  pose proof (cube_reverse_typed _ _ _ _ _ _ _ _ _ _ _ W_type B_type u_type b_type r_type s_type E'_type E_type round_E)
    as rev_E.
  pose proof (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type u_type b_type r_type s_type
    E_type E'_type F'_type rev_E lifted) as step.
  eexists. exact (cube_chain_typed _ _ _ _ _ _ _ _ _ _ _ _ _ W_type B_type u_type b_type r_type s_type
    E_type F'_type F_type step round_F).
Qed.
