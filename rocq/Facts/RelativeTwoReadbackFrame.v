(* Read back a change of diagonal squares in its open observation frame.
   The two legs vary independently. The final variable compares exactly
   the transported cube against the initial cube. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping EqualityCongruenceTyping EqualityPathTransport EqualityTelescopeFormation
  PasteSubstitution Presupposition PullbackFormation RelativeOneObservationAction
  RelativeOneObservationReflection RelativeOneObservationReadback RelativeZeroNormalizedBaseCube
  RelativeZeroProjectionBeta RelativeZeroTransportNormalization RenamingSound RenamingSyntax
  ResultTypeFormation SignatureContextSubstitution SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg.

Section Frame.
Context (W X B p a b z0 z lambda : tm).
Local Definition T :=
  let D := pull X X B p p in let d := diagonal X B p in
  eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition A := eqT T z0 z.
Local Definition leg n which :=
  normalized_leg_change (wk n W) (wk n X) (wk n B) (wk n p)
    (wk n a) (wk n b) (wk n z0) which (wk n z).
Local Definition cube n :=
  normalized_base_cube (wk n W) (wk n X) (wk n B) (wk n p)
    (wk n a) (wk n b) (wk n z0) (wk n z).
Local Definition legT n which := eqq (wk n W) (wk n X) (wk n a) (wk n b)
  (normalized_projection which (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z))
  (normalized_projection which (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0)).
Local Definition leg_change n which mu :=
  eqT (legT n which) (leg n which (wk n lambda)) (leg n which mu).

Local Definition cube_change n mu lc rc :=
  relative_one_observation_displacement_type (wk n W) (wk n X) (wk n B) (wk n p)
    (wk n a) (wk n b) (wk n z0) (wk n z) (wk n lambda) mu lc rc.

Local Definition first := [A].
Local Definition second := leg_change 1 true (var 0) :: first.
Local Definition third := leg_change 2 false (var 1) :: second.
Definition relative_two_readback_frame :=
  cube_change 3 (var 2) (var 1) (var 0) :: third.
Definition relative_two_readback_type :=
  cell Eq 1 (wk_ty 4 A) (var 3) (wk 4 lambda).

Local Lemma T_shift n :
  wk_ty n T = let D := pull (wk n X) (wk n X) (wk n B) (wk n p) (wk n p) in
    let d := diagonal (wk n X) (wk n B) (wk n p) in
    eqm (wk n W) D (thenm (wk n W) (wk n X) D (wk n a) d)
      (thenm (wk n W) (wk n X) D (wk n b) d).
Proof.
  unfold T, wk_ty. cbv zeta.
  now rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution,
    <- !wk_as_sub.
Qed.

Local Lemma A_shift n :
  wk_ty n A = eqT (wk_ty n T) (wk n z0) (wk n z).
Proof.
  unfold A, wk_ty. now rewrite !ren_ty_as_sub, subst_eqT, <- !wk_as_sub.
Qed.

Local Lemma map_shift n u v :
  wk_ty n (mapT u v) = mapT (wk n u) (wk n v).
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub.
  change (mapT (sub (fun i => var (n+i)) u) (sub (fun i => var (n+i)) v)
   = mapT (wk n u) (wk n v)).
  now rewrite <- !wk_as_sub.
Qed.

Local Lemma leg_change_shift n m which mu :
  wk_ty n (leg_change m which mu) = leg_change (n+m) which (wk n mu).
Proof.
  unfold leg_change, legT, leg, wk_ty.
  rewrite ren_ty_as_sub, subst_eqT, subst_eqq, !normalized_projection_substitution,
    !normalized_leg_change_substitution.
  now rewrite <- !wk_as_sub, !wk_add.
Qed.

Local Lemma cube_change_shift n m mu lc rc :
  wk_ty n (cube_change m mu lc rc) = cube_change (n+m) (wk n mu) (wk n lc) (wk n rc).
Proof.
  unfold cube_change, wk_ty, relative_one_observation_displacement_type,
    RelativeOneObservationReflection.cube_type, RelativeOneObservationReflection.transport,
    RelativeOneObservationReflection.left, RelativeOneObservationReflection.right,
    RelativeOneObservationReflection.cube.
  rewrite ren_ty_as_sub, subst_eqT, relative_one_observation_cube_type_substitution,
    relative_one_observation_transport_substitution, !normalized_leg_change_substitution,
    !normalized_base_cube_substitution.
  now rewrite <- !wk_as_sub, !wk_add.
Qed.

Section Typed.
Context (Sigma : list opaque) (Gamma : list ty).
Hypothesis checked : definitions_ok Sigma.
Hypothesis Wt : derivable Sigma (j_tm Gamma W star).
Hypothesis Xt : derivable Sigma (j_tm Gamma X star).
Hypothesis Bt : derivable Sigma (j_tm Gamma B star).
Hypothesis pt : derivable Sigma (j_tm Gamma p (mapT X B)).
Hypothesis at' : derivable Sigma (j_tm Gamma a (mapT W X)).
Hypothesis bt : derivable Sigma (j_tm Gamma b (mapT W X)).
Hypothesis z0t : derivable Sigma (j_tm Gamma z0 T).
Hypothesis zt : derivable Sigma (j_tm Gamma z T).
Hypothesis lt : derivable Sigma (j_tm Gamma lambda A).

Local Lemma open_leg E which mu :
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  let n := length E in
  derivable Sigma (j_tm (E ++ Gamma) mu (wk_ty n A)) ->
  derivable Sigma (j_tm (E ++ Gamma) (leg n which mu) (legT n which)).
Proof.
  intros frame n mt.
  pose proof (fun t D typed => weaken_typed_term_aligned Sigma Gamma E t D checked frame typed) as wk_arg.
  pose proof (wk_arg _ _ pt) as p'.
  pose proof (wk_arg _ _ at') as a'.
  pose proof (wk_arg _ _ bt) as b'.
  pose proof (wk_arg _ _ z0t) as z0'.
  pose proof (wk_arg _ _ zt) as z'.
  rewrite map_shift in p', a', b'.
  rewrite T_shift in z0', z'.
  unfold n in mt. rewrite A_shift, T_shift in mt.
  exact (Logic.proj1 (normalized_leg_change_with_beta
    (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0)
    Sigma (E ++ Gamma) which (wk n z) mu checked
    (wk_arg _ _ Wt) (wk_arg _ _ Xt) (wk_arg _ _ Bt) p' a' b' z0' z' mt)).
Qed.

Local Lemma open_leg_change E which mu :
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  let n := length E in
  derivable Sigma (j_tm (E ++ Gamma) mu (wk_ty n A)) ->
  derivable Sigma (j_ty (E ++ Gamma) (leg_change n which mu)).
Proof.
  intros frame n mt.
  pose proof (open_leg E which (wk n lambda) frame
    (weaken_typed_term_aligned Sigma Gamma E lambda A checked frame lt)) as start_type.
  pose proof (open_leg E which mu frame mt) as end_type.
  unfold leg_change.
  apply equality_type_formation_at_last_gap; [|exact start_type|exact end_type].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked start_type)).
Qed.

Local Lemma open_cube_change E mu lc rc :
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  let n := length E in
  derivable Sigma (j_tm (E ++ Gamma) mu (wk_ty n A)) ->
  derivable Sigma (j_tm (E ++ Gamma) lc (leg_change n true mu)) ->
  derivable Sigma (j_tm (E ++ Gamma) rc (leg_change n false mu)) ->
  derivable Sigma (j_ty (E ++ Gamma) (cube_change n mu lc rc)).
Proof.
  intros frame n mt lct rct.
  pose proof (fun t D typed => weaken_typed_term_aligned Sigma Gamma E t D checked frame typed) as wk_arg.
  pose proof (wk_arg _ _ pt) as p'.
  pose proof (wk_arg _ _ at') as a'.
  pose proof (wk_arg _ _ bt) as b'.
  pose proof (wk_arg _ _ z0t) as z0'.
  pose proof (wk_arg _ _ zt) as z'.
  pose proof (wk_arg _ _ lt) as lambda'.
  pose proof (open_leg E true (wk n lambda) frame lambda') as left_lambda.
  pose proof (open_leg E true mu frame mt) as left_mu.
  pose proof (open_leg E false (wk n lambda) frame lambda') as right_lambda.
  pose proof (open_leg E false mu frame mt) as right_mu.
  rewrite map_shift in p', a', b'.
  rewrite T_shift in z0', z'. unfold n in mt.
  rewrite A_shift, T_shift in lambda', mt.
  pose proof (fun t typed =>
    normalized_base_cube_typed (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0)
      Sigma (E ++ Gamma) (wk n z) t checked (wk_arg _ _ Wt) (wk_arg _ _ Xt)
      (wk_arg _ _ Bt) p' a' b' z0' z' typed) as cube'.
  pose proof (relative_one_observation_transport_typed (wk n W) (wk n X) (wk n B) (wk n p)
    (wk n a) (wk n b) (wk n z0) (wk n z) Sigma (E ++ Gamma)
    checked (wk_arg _ _ Wt) (wk_arg _ _ Xt) (wk_arg _ _ Bt) p' a' b' z0' z' _ _ _ _ _ _ _
    left_lambda left_mu right_lambda right_mu lct rct (cube' mu mt)) as moved_cube.
  unfold cube_change, relative_one_observation_displacement_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked moved_cube)).
  - exact moved_cube.
  - exact (cube' (wk n lambda) lambda').
Qed.

Local Lemma readback_frame_typed :
  derivable Sigma (j_ctx (relative_two_readback_frame ++ Gamma)).
Proof.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as A_type.
  pose proof (reflexivity_context_extend _ _ _ A_type) as frame1.
  pose proof (variable_derivable Sigma (first ++ Gamma) 0 A frame1 eq_refl) as mu1.
  pose proof (open_leg_change first true (var 0) frame1 mu1) as left_t.
  pose proof (reflexivity_context_extend _ _ _ left_t) as frame2.
  pose proof (variable_derivable Sigma (second ++ Gamma) 1 A frame2 eq_refl) as mu2.
  pose proof (open_leg_change second false (var 1) frame2 mu2) as right_t.
  pose proof (reflexivity_context_extend _ _ _ right_t) as frame3.
  pose proof (variable_derivable Sigma (third ++ Gamma) 2 A frame3 eq_refl) as mu3.
  pose proof (variable_derivable Sigma (third ++ Gamma) 1 (leg_change 1 true (var 0)) frame3 eq_refl) as left3.
  pose proof (variable_derivable Sigma (third ++ Gamma) 0 (leg_change 2 false (var 1)) frame3 eq_refl) as right3.
  change (derivable Sigma (j_tm (third ++ Gamma) (var 1) (wk_ty 2 (leg_change 1 true (var 0))))) in left3.
  change (derivable Sigma (j_tm (third ++ Gamma) (var 0) (wk_ty 1 (leg_change 2 false (var 1))))) in right3.
  rewrite leg_change_shift in left3, right3.
  exact (reflexivity_context_extend _ _ _ (open_cube_change third (var 2) (var 1) (var 0)
    frame3 mu3 left3 right3)).
Qed.

Theorem relative_two_readback_frame_inhabited :
  exists G, derivable Sigma (j_tm (relative_two_readback_frame ++ Gamma) G relative_two_readback_type).
Proof.
  pose proof readback_frame_typed as frame.
  set (E := relative_two_readback_frame) in *.
  pose proof (fun t D typed => weaken_typed_term_aligned Sigma Gamma E t D checked frame typed) as wk_arg.
  pose proof (wk_arg _ _ pt) as p'.
  pose proof (wk_arg _ _ at') as a'.
  pose proof (wk_arg _ _ bt) as b'.
  pose proof (wk_arg _ _ z0t) as z0'.
  pose proof (wk_arg _ _ zt) as z'.
  pose proof (wk_arg _ _ lt) as lambda'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 3 A frame eq_refl) as mu'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 2 (leg_change 1 true (var 0)) frame eq_refl) as lc'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 (leg_change 2 false (var 1)) frame eq_refl) as rc'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (cube_change 3 (var 2) (var 1) (var 0)) frame eq_refl) as cc'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 3) (wk_ty 4 A))) in mu'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 2) (wk_ty 3 (leg_change 1 true (var 0))))) in lc'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 (leg_change 2 false (var 1))))) in rc'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0) (wk_ty 1 (cube_change 3 (var 2) (var 1) (var 0))))) in cc'.
  rewrite leg_change_shift in lc', rc'. rewrite cube_change_shift in cc'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 4 p) (wk_ty 4 (mapT X B)))) in p'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 4 a) (wk_ty 4 (mapT W X)))) in a'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 4 b) (wk_ty 4 (mapT W X)))) in b'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 4 z0) (wk_ty 4 T))) in z0'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 4 z) (wk_ty 4 T))) in z'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 4 lambda) (wk_ty 4 A))) in lambda'.
  rewrite map_shift in p', a', b'. rewrite T_shift in z0', z'.
  rewrite A_shift, T_shift in lambda', mu'.
  destruct (relative_one_observation_reflects (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p)
    (wk 4 a) (wk 4 b) (wk 4 z0) (wk 4 z) (wk 4 lambda) (var 3) (var 2) (var 1)
    Sigma (E ++ Gamma) (var 0) checked (wk_arg _ _ Wt) (wk_arg _ _ Xt) (wk_arg _ _ Bt)
    p' a' b' z0' z' lambda' mu' lc' rc' cc') as [comparison comparison_type].
  unfold RelativeOneObservationReflection.out_type, RelativeOneObservationReflection.T in comparison_type.
  cbv zeta in comparison_type. rewrite <- T_shift, <- A_shift in comparison_type.
  change (derivable Sigma (j_tm (E ++ Gamma) comparison (cell Eq 1 (wk_ty 4 A) (wk 4 lambda) (var 3))))
    in comparison_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked comparison_type)) as comparison_formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ comparison_formed) as [A4 [lambda4 [mu4 gap4]]].
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 (wk_ty 4 A))))
    by (eapply derive; [apply r_side|constructor]; exact gap4).
  assert (id : derivable Sigma (j_tm (E ++ Gamma) (reflT (wk_ty 4 A) (var 3))
    (cell Eq 1 (wk_ty 4 A) (var 3) (var 3)))).
  { pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ A4 mu4) as reflexivity_type.
    exact reflexivity_type. }
  exact (ex_intro _ _ (equality_path_rebase_typed Sigma (E ++ Gamma) false 1 (wk_ty 4 A)
    (var 3) (var 3) (wk 4 lambda) _ comparison checked A4 gap mu4 mu4 lambda4 id comparison_type)).
Qed.
End Typed.
Theorem relative_two_readback_instance_typed Sigma Gamma G mu lc rc cc :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (relative_two_readback_frame ++ Gamma) G relative_two_readback_type) ->
  derivable Sigma (j_tm Gamma mu A) ->
  derivable Sigma (j_tm Gamma lc (eqT (eqq W X a b
    (normalized_projection true W X B p a b z) (normalized_projection true W X B p a b z0))
    (normalized_leg_change W X B p a b z0 true z lambda)
    (normalized_leg_change W X B p a b z0 true z mu))) ->
  derivable Sigma (j_tm Gamma rc (eqT (eqq W X a b
    (normalized_projection false W X B p a b z) (normalized_projection false W X B p a b z0))
    (normalized_leg_change W X B p a b z0 false z lambda)
    (normalized_leg_change W X B p a b z0 false z mu))) ->
  derivable Sigma (j_tm Gamma cc
    (relative_one_observation_displacement_type W X B p a b z0 z lambda mu lc rc)) ->
  derivable Sigma (j_tm Gamma (G[! [cc;rc;lc;mu]]) (cell Eq 1 A mu lambda)).
Proof.
  intros checked Gt mt lct rct cct.
  assert (actual : derivable Sigma (j_args Gamma [cc;rc;lc;mu] relative_two_readback_frame)).
  { unfold relative_two_readback_frame, third, second, first.
    rewrite !arguments_ext_iff. repeat split.
    - apply arguments_empty_iff. exact (term_context _ _ _ _ mt).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type.
    - unfold leg_change, legT, leg.
      rewrite subst_eqT, subst_eqq, !normalized_projection_substitution, !normalized_leg_change_substitution.
      now rewrite !(SourceSubstitution.subst_args_cancel_wk [mu]).
    - unfold leg_change, legT, leg.
      rewrite subst_eqT, subst_eqq, !normalized_projection_substitution, !normalized_leg_change_substitution.
      now rewrite !(SourceSubstitution.subst_args_cancel_wk [lc;mu]).
    - unfold cube_change, relative_one_observation_displacement_type,
        RelativeOneObservationReflection.cube_type, RelativeOneObservationReflection.transport,
        RelativeOneObservationReflection.left, RelativeOneObservationReflection.right,
        RelativeOneObservationReflection.cube.
      rewrite subst_eqT, relative_one_observation_cube_type_substitution,
        relative_one_observation_transport_substitution, !normalized_leg_change_substitution,
        !normalized_base_cube_substitution.
      now rewrite !(SourceSubstitution.subst_args_cancel_wk [rc;lc;mu]). }
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma relative_two_readback_frame
    [cc;rc;lc;mu] G relative_two_readback_type checked actual Gt) as instance.
  unfold relative_two_readback_type in instance.
  change (derivable Sigma (j_tm Gamma (G[! [cc;rc;lc;mu]])
    (cell Eq 1 ((wk_ty 4 A)[^ [cc;rc;lc;mu]]) mu ((wk 4 lambda)[! [cc;rc;lc;mu]])))) in instance.
  pose proof (EqualityCongruenceTyping.cancel_type_weakening A [cc;rc;lc;mu]) as drop_type.
  cbn [length] in drop_type.
  rewrite drop_type, (SourceSubstitution.subst_args_cancel_wk [cc;rc;lc;mu]) in instance.
  exact instance.
Qed.
End Frame.

Section Weaken.
Context (W X B p a b z0 z lambda : tm).
Local Definition F := relative_two_readback_frame W X B p a b z0 z lambda.
Local Definition C := relative_two_readback_type W X B p a b z0 z lambda.
Local Definition shift n i := var (n+i).
Local Definition F_shift n := relative_two_readback_frame
  (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0) (wk n z) (wk n lambda).
Local Definition C_shift n := relative_two_readback_type
  (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0) (wk n z) (wk n lambda).

Local Lemma prefix_shift n : ren_prefix (Nat.add n) F = F_shift n.
Proof.
  unfold F, relative_two_readback_frame, third, second, first, ren_prefix.
  change ([
      sub_ty (up_sub 3 (shift n)) (cube_change W X B p a b z0 z lambda 3 (var 2) (var 1) (var 0));
      sub_ty (up_sub 2 (shift n)) (leg_change W X B p a b z0 z lambda 2 false (var 1));
      sub_ty (up_sub 1 (shift n)) (leg_change W X B p a b z0 z lambda 1 true (var 0));
      sub_ty (up_sub 0 (shift n)) (A W X B p a b z0 z)] = F_shift n).
  unfold F_shift, relative_two_readback_frame, third, second, first.
  unfold cube_change, relative_one_observation_displacement_type,
    RelativeOneObservationReflection.cube_type, RelativeOneObservationReflection.transport,
    RelativeOneObservationReflection.left, RelativeOneObservationReflection.right,
    RelativeOneObservationReflection.cube, leg_change, legT, leg, A, T.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)).
  cbv zeta.
  rewrite !subst_eqT, relative_one_observation_cube_type_substitution,
    relative_one_observation_transport_substitution, !normalized_base_cube_substitution,
    !subst_eqq, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution,
    !normalized_leg_change_substitution, !normalized_projection_substitution, !sub_wk_ambient.
  unfold shift. now rewrite <- !wk_as_sub.
Qed.

Local Lemma result_shift n : sub_ty (up_sub 4 (shift n)) C = C_shift n.
Proof.
  unfold C, C_shift, relative_two_readback_type.
  change (cell Eq 1 (sub_ty (up_sub 4 (shift n)) (wk_ty 4 (A W X B p a b z0 z)))
    (var 3) (sub (up_sub 4 (shift n)) (wk 4 lambda)) =
    cell Eq 1 (wk_ty 4 (A (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0) (wk n z)))
    (var 3) (wk 4 (wk n lambda))).
  rewrite subst_wk_ty, sub_wk_ambient.
  unfold shift, A, T. cbv zeta.
  now rewrite subst_eqT, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution, <- !wk_as_sub.
Qed.

Theorem relative_two_readback_frame_weaken Sigma Gamma E G :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  derivable Sigma (j_tm (F ++ Gamma) G C) ->
  derivable Sigma (j_tm (F_shift (length E) ++ E ++ Gamma)
    (sub (up_sub 4 (shift (length E))) G) (C_shift (length E))).
Proof.
  intros checked frame Gt.
  set (n := length E).
  pose proof (derivable_renaming_aligned Sigma checked _ Gt Gamma (E ++ Gamma) F (Nat.add n) eq_refl
    (typed_renaming_weaken Sigma Gamma E frame)) as typed.
  rewrite prefix_shift in typed.
  change (derivable Sigma (j_tm (F_shift n ++ E ++ Gamma) (ren (up_ren 4 (Nat.add n)) G)
    (ren_ty (up_ren 4 (Nat.add n)) C))) in typed.
  rewrite ren_tm_as_sub, ren_ty_as_sub,
    <- (SourceSubstitution.sub_agree _ _ _ (up_sub_ren_as_sub 4 (Nat.add n))),
    <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 4 (Nat.add n))) in typed.
  fold (shift n) in typed. now rewrite result_shift in typed.
Qed.
End Weaken.
