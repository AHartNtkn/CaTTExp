(* Congruence of cone readback along an equality of commuting squares. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivity ContractionReflexivityTyping
  DiagonalReadbackConeMacro ConeSubstitution NamedTermSubstitution PasteSubstitution PullbackSquareSubstitution EqualityTelescopeFormation Presupposition RenamingSound
  RenamingSyntax ResultTypeFormation SourceSubstitution SquareResultCongruence
  SubstitutionJudgment TermFormation.
Import ListNotations.
Module M := DiagonalReadbackConeMacro.
Local Ltac weaken checked frame hyp :=
  let w := fresh hyp "_wk" in
  pose proof (weaken_typed_term_aligned _ _ [_] _ _ checked frame hyp) as w.

Local Definition readback_type W X B p b f :=
  eqm W (M.D X B p) (M.center W X B p b) f.
Local Lemma subst_readback_type rho W X B p b f :
  sub_ty rho (readback_type W X B p b f) =
  readback_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho b) (sub rho f).
Proof.
  unfold readback_type. rewrite subst_eqm, M.subst_D.
  unfold M.center, into_pull. rewrite PullbackSquareSubstitution.sub_pull_lift. cbn [sub_args map].
  now rewrite M.subst_seed.
Qed.
Theorem diagonal_readback_square_congruence Sigma Gamma W X B p b f l r h k e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma f (mapT W (M.D X B p))) ->
  derivable Sigma (j_tm Gamma l (eqm W X (M.projected W X B p f 1) b)) ->
  derivable Sigma (j_tm Gamma r (eqm W X (M.projected W X B p f 2) b)) ->
  let H := M.H W X B p b f l r in
  derivable Sigma (j_tm Gamma h H) -> derivable Sigma (j_tm Gamma k H) ->
  derivable Sigma (j_tm Gamma e (eqT H h k)) ->
  exists congruence, derivable Sigma (j_tm Gamma congruence
    (eqq W (M.D X B p) (M.center W X B p b) f
      (diagonal_readback_cone W X B p b f l r h) (diagonal_readback_cone W X B p b f l r k))).
Proof.
  intros checked W_type X_type B_type p_type b_type f_type l_type r_type H h_type k_type e_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h_type)) as H_formed.
  assert (frame : derivable Sigma (j_ctx (H :: Gamma))).
  { eapply derive; [apply r_ext|constructor; [exact H_formed|constructor]]. }
  weaken checked frame W_type. weaken checked frame X_type. weaken checked frame B_type.
  weaken checked frame p_type. weaken checked frame b_type. weaken checked frame f_type.
  weaken checked frame l_type. weaken checked frame r_type.
  assert (last : derivable Sigma (j_tm (H :: Gamma) (var 0) (wk_ty 1 H))).
  { eapply derive; [apply r_tm; reflexivity|constructor; [exact frame|constructor]]. }
  assert (wk_shape : wk_ty 1 H =
    M.H (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 b) (wk 1 f) (wk 1 l) (wk 1 r)).
  { unfold H, wk_ty. rewrite ren_ty_as_sub, M.subst_H. now rewrite !SourceSubstitution.wk_as_sub. }
  rewrite wk_shape in last.
  change (derivable Sigma (j_tm (H :: Gamma) (wk 1 f) (wk_ty 1 (mapT W (M.D X B p))))) in f_type_wk.
  change (derivable Sigma (j_tm (H :: Gamma) (wk 1 l) (wk_ty 1 (eqm W X (M.projected W X B p f 1) b)))) in l_type_wk.
  change (derivable Sigma (j_tm (H :: Gamma) (wk 1 r) (wk_ty 1 (eqm W X (M.projected W X B p f 2) b)))) in r_type_wk.
  unfold wk_ty in f_type_wk, l_type_wk, r_type_wk.
  rewrite ren_ty_as_sub in f_type_wk, l_type_wk, r_type_wk.
  change (sub_ty (fun i => var (1 + i)) (mapT W (M.D X B p))) with
    (mapT (sub (fun i => var (1 + i)) W) (sub (fun i => var (1 + i)) (M.D X B p))) in f_type_wk.
  rewrite M.subst_D, <- !SourceSubstitution.wk_as_sub in f_type_wk.
  rewrite subst_eqm, M.subst_projected, <- !SourceSubstitution.wk_as_sub in l_type_wk, r_type_wk.
  pose proof (diagonal_readback_cone_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type_wk X_type_wk B_type_wk p_type_wk b_type_wk f_type_wk l_type_wk r_type_wk last) as family.
  set (P := readback_type W X B p b f).
  assert (shift_type : wk_ty 1 P = readback_type (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 b) (wk 1 f)).
  { unfold P, wk_ty. rewrite ren_ty_as_sub, subst_readback_type. now rewrite <- !SourceSubstitution.wk_as_sub. }
  change (derivable Sigma (j_tm (H :: Gamma)
    (diagonal_readback_cone (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 b) (wk 1 f) (wk 1 l) (wk 1 r) (var 0))
    (readback_type (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 b) (wk 1 f)))) in family.
  rewrite <- shift_type in family.
  pose proof (diagonal_readback_cone_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type b_type f_type l_type r_type h_type) as initial.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked initial)) as P_formed.
  fold P in P_formed.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 H))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (refl_P : forall t, derivable Sigma (j_tm Gamma t P) ->
    derivable Sigma (j_tm Gamma (reflT P t) (eqT P t t))).
  { intros t t_type. apply (refl_at_typed Sigma Gamma 1 P t t).
    exact (equality_type_formation_at_last_gap _ _ _ _ _ P_formed t_type t_type). }
  pose proof (constant_result_congruence_typed _ _ 1 H P _ h k e checked
    H_formed P_formed gap refl_P family h_type k_type e_type) as comparison.
  assert (specialize : forall c, (diagonal_readback_cone (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 b) (wk 1 f) (wk 1 l) (wk 1 r) (var 0))[! [c]] =
    diagonal_readback_cone W X B p b f l r c).
  { intro c. change (sub (at_ [c]) (diagonal_readback_cone (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
      (wk 1 b) (wk 1 f) (wk 1 l) (wk 1 r) (var 0)) = diagonal_readback_cone W X B p b f l r c).
    now rewrite diagonal_readback_cone_substitution, !SourceSubstitution.subst_args_cancel_wk. }
  rewrite !specialize in comparison.
  eexists. exact comparison.
Qed.
