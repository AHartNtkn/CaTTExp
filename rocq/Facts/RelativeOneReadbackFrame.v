(* An ordinary context with the observed path endpoint, legs, and dependent base cube. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalPathSubstitution EqualityCongruenceTyping EqualityPathTransport EqualityTelescopeFormation
  NamedTermSubstitution PasteSubstitution Presupposition PullbackFormation RelativeOneObservationReadback
  RelativeZeroBaseComparison RelativeZeroProjectionBeta RenamingInduction RenamingSound RenamingSubstitution RenamingSyntax
  ResultTypeFormation SourceSubstitution SquareResultCongruence SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.
Local Opaque glue postc pull_sg thenm.

Section Frame.
Context (W X B p a b z0 : tm).
Local Definition d n := diagonal (wk n X) (wk n B) (wk n p).
Local Definition D n := pull (wk n X) (wk n X) (wk n B) (wk n p) (wk n p).
Local Definition f n := thenm (wk n W) (wk n X) (D n) (wk n a) (d n).
Local Definition g n := thenm (wk n W) (wk n X) (D n) (wk n b) (d n).
Local Definition T := eqm W (pull X X B p p)
  (thenm W X (pull X X B p p) a (diagonal X B p))
  (thenm W X (pull X X B p p) b (diagonal X B p)).
Local Definition leg n which := normalized_projection which (wk n W) (wk n X) (wk n B)
  (wk n p) (wk n a) (wk n b).
Local Definition leg_ty n which z := eqq (wk n W) (wk n X) (wk n a) (wk n b)
  (leg n which z) (leg n which (wk n z0)).
Local Definition cube_ty n z l r := relative_one_observation_cube_type
  (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0) z l r.
Local Definition E1 := [T].
Local Definition E2 := leg_ty 1 true (var 0) :: E1.
Local Definition E3 := leg_ty 2 false (var 1) :: E2.
Definition relative_one_readback_frame := cube_ty 3 (var 2) (var 1) (var 0) :: E3.
Definition relative_one_readback_type := eqq (wk 4 W) (D 4) (f 4) (g 4) (var 3) (wk 4 z0).

Local Lemma shift_T n : wk_ty n T = eqm (wk n W) (D n) (f n) (g n).
Proof.
  unfold wk_ty,T,D,f,g,d.
  rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
  now rewrite <- !wk_as_sub.
Qed.

Local Lemma shift_leg m n i which : wk_ty m (leg_ty n which (var i)) = leg_ty (m+n) which (var (m+i)).
Proof.
  unfold wk_ty,leg_ty,leg.
  rewrite ren_ty_as_sub, subst_eqq, !normalized_projection_substitution, <- !wk_as_sub.
  now rewrite !wk_add.
Qed.

Local Lemma shift_cube : wk_ty 1 (cube_ty 3 (var 2) (var 1) (var 0)) =
  cube_ty 4 (var 3) (var 2) (var 1).
Proof.
  unfold wk_ty,cube_ty. rewrite ren_ty_as_sub, relative_one_observation_cube_type_substitution, <- !wk_as_sub.
  now rewrite !wk_add.
Qed.


Theorem relative_one_readback_frame_inhabited Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  exists readback, derivable Sigma (j_tm (relative_one_readback_frame ++ Gamma) readback relative_one_readback_type).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t.
  assert (Tt : derivable Sigma (j_ty Gamma T)).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ checked z0t)). }
  assert (E1_valid : derivable Sigma (j_ctx (E1 ++ Gamma))) by now apply reflexivity_context_extend.
  assert (weaken : forall E, derivable Sigma (j_ctx (E ++ Gamma)) ->
    let n := length E in
    derivable Sigma (j_tm (E ++ Gamma) (wk n W) star) /\
    derivable Sigma (j_tm (E ++ Gamma) (wk n X) star) /\
    derivable Sigma (j_tm (E ++ Gamma) (wk n B) star) /\
    derivable Sigma (j_tm (E ++ Gamma) (wk n p) (mapT (wk n X) (wk n B))) /\
    derivable Sigma (j_tm (E ++ Gamma) (wk n a) (mapT (wk n W) (wk n X))) /\
    derivable Sigma (j_tm (E ++ Gamma) (wk n b) (mapT (wk n W) (wk n X))) /\
    derivable Sigma (j_tm (E ++ Gamma) (wk n z0) (eqm (wk n W) (D n) (f n) (g n)))).
  { intros E Et n. pose proof (weaken_typed_term_aligned _ _ E _ _ checked Et Wt) as W'.
    pose proof (weaken_typed_term_aligned _ _ E _ _ checked Et Xt) as X'.
    pose proof (weaken_typed_term_aligned _ _ E _ _ checked Et Bt) as B'.
    pose proof (weaken_typed_term_aligned _ _ E _ _ checked Et pt) as p'.
    pose proof (weaken_typed_term_aligned _ _ E _ _ checked Et at') as a'.
    pose proof (weaken_typed_term_aligned _ _ E _ _ checked Et bt) as b'.
    pose proof (weaken_typed_term_aligned _ _ E _ _ checked Et z0t) as z0'.
    assert (map_at : forall u v, wk_ty n (mapT u v) = mapT (wk n u) (wk n v)).
    { intros u v. unfold wk_ty. rewrite ren_ty_as_sub.
      change (mapT (sub (fun i => var (n+i)) u) (sub (fun i => var (n+i)) v) = mapT (wk n u) (wk n v)).
      now rewrite <- !wk_as_sub. }
    change (derivable Sigma (j_tm (E ++ Gamma) (wk n z0) (wk_ty n T))) in z0'.
    change (derivable Sigma (j_tm (E ++ Gamma) (wk n p) (wk_ty n (mapT X B)))) in p'.
    change (derivable Sigma (j_tm (E ++ Gamma) (wk n a) (wk_ty n (mapT W X)))) in a'.
    change (derivable Sigma (j_tm (E ++ Gamma) (wk n b) (wk_ty n (mapT W X)))) in b'.
    rewrite map_at in p',a',b'. rewrite shift_T in z0'. exact (conj W' (conj X' (conj B' (conj p' (conj a' (conj b' z0')))))). }
  assert (leg_formed : forall E n z which,
    length E = n -> derivable Sigma (j_ctx (E ++ Gamma)) ->
    derivable Sigma (j_tm (E ++ Gamma) z (eqm (wk n W) (D n) (f n) (g n))) ->
    derivable Sigma (j_ty (E ++ Gamma) (leg_ty n which z))).
  { intros E n z which width frame zt.
    destruct (weaken E frame) as (W' & X' & B' & p' & a' & b' & z0').
    rewrite width in W', X', B', p', a', b', z0'.
    destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ z Sigma (E ++ Gamma)
      checked W' X' B' p' a' b' zt) as [zl [zr _]].
    destruct (relative_zero_base_comparison_typed _ _ _ _ _ _ (wk n z0) Sigma (E ++ Gamma)
      checked W' X' B' p' a' b' z0') as [ol [or _]].
    unfold leg_ty,leg. destruct which.
    - apply equality_type_formation_at_last_gap; [|exact zl|exact ol].
      exact (Logic.proj2 (term_presupposition _ _ _ _ checked zl)).
    - apply equality_type_formation_at_last_gap; [|exact zr|exact or].
      exact (Logic.proj2 (term_presupposition _ _ _ _ checked zr)). }
  assert (E2_valid : derivable Sigma (j_ctx (E2 ++ Gamma))).
  { apply reflexivity_context_extend. eapply leg_formed; [reflexivity|exact E1_valid|].
    pose proof (variable_derivable Sigma (E1 ++ Gamma) 0 T E1_valid eq_refl) as t.
    rewrite shift_T in t. exact t. }
  assert (E3_valid : derivable Sigma (j_ctx (E3 ++ Gamma))).
  { apply reflexivity_context_extend. eapply leg_formed; [reflexivity|exact E2_valid|].
    pose proof (variable_derivable Sigma (E2 ++ Gamma) 1 T E2_valid eq_refl) as t.
    rewrite shift_T in t. exact t. }
  assert (E4_valid : derivable Sigma (j_ctx (relative_one_readback_frame ++ Gamma))).
  { apply reflexivity_context_extend.
    destruct (weaken E3 E3_valid) as (W' & X' & B' & p' & a' & b' & z0').
    cbn [E3 E2 E1 length] in W',X',B',p',a',b',z0'.
    pose proof (variable_derivable Sigma (E3 ++ Gamma) 2 T E3_valid eq_refl) as z'.
    pose proof (variable_derivable Sigma (E3 ++ Gamma) 1 (leg_ty 1 true (var 0)) E3_valid eq_refl) as l'.
    pose proof (variable_derivable Sigma (E3 ++ Gamma) 0 (leg_ty 2 false (var 1)) E3_valid eq_refl) as r'.
    rewrite shift_T in z'. rewrite shift_leg in l',r'.
    exact (relative_one_observation_cube_type_formed _ _ _ _ _ _ _ Sigma (E3 ++ Gamma) _ _ _
      checked W' X' B' p' a' b' z0' z' l' r'). }
  set (E4 := relative_one_readback_frame) in *.
  destruct (weaken E4 E4_valid) as (W' & X' & B' & p' & a' & b' & z0').
  cbn [E4 relative_one_readback_frame E3 E2 E1 length] in W',X',B',p',a',b',z0'.
  pose proof (variable_derivable Sigma (E4 ++ Gamma) 3 T E4_valid eq_refl) as z'.
  pose proof (variable_derivable Sigma (E4 ++ Gamma) 2 (leg_ty 1 true (var 0)) E4_valid eq_refl) as l'.
  pose proof (variable_derivable Sigma (E4 ++ Gamma) 1 (leg_ty 2 false (var 1)) E4_valid eq_refl) as r'.
  pose proof (variable_derivable Sigma (E4 ++ Gamma) 0 (cube_ty 3 (var 2) (var 1) (var 0)) E4_valid eq_refl) as c'.
  rewrite shift_T in z'. rewrite shift_leg in l',r'. rewrite shift_cube in c'.
  exact (relative_one_observation_readback_inhabited _ _ _ _ _ _ _ Sigma (E4 ++ Gamma) _ _ _ _
    checked W' X' B' p' a' b' z0' z' l' r' c').
Qed.

Local Lemma leg_ty_at n which i s :
  length s = n ->
  (leg_ty n which (var i))[^ s] =
  eqq W X a b (normalized_projection which W X B p a b (at_ s i)) (normalized_projection which W X B p a b z0).
Proof.
  intros <-. unfold leg_ty,leg.
  rewrite subst_eqq, !normalized_projection_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk s).
Qed.

Local Lemma cube_ty_at z l r :
  (cube_ty 3 (var 2) (var 1) (var 0))[^ [r;l;z]] = relative_one_observation_cube_type W X B p a b z0 z l r.
Proof.
  unfold cube_ty. rewrite relative_one_observation_cube_type_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [r;l;z]).
Qed.

Local Lemma readback_type_at z l r c :
  relative_one_readback_type[^ [c;r;l;z]] =
  eqq W (pull X X B p p) (thenm W X (pull X X B p p) a (diagonal X B p))
    (thenm W X (pull X X B p p) b (diagonal X B p)) z z0.
Proof.
  unfold relative_one_readback_type,f,g,D,d.
  rewrite subst_eqq,!subst_thenm,!diagonal_substitution,!pull_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [c;r;l;z]).
Qed.

Theorem relative_one_readback_instance_typed Sigma Gamma R z l r c :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (relative_one_readback_frame ++ Gamma) R relative_one_readback_type) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma l (eqq W X a b (normalized_projection true W X B p a b z)
    (normalized_projection true W X B p a b z0))) ->
  derivable Sigma (j_tm Gamma r (eqq W X a b (normalized_projection false W X B p a b z)
    (normalized_projection false W X B p a b z0))) ->
  derivable Sigma (j_tm Gamma c (relative_one_observation_cube_type W X B p a b z0 z l r)) ->
  derivable Sigma (j_tm Gamma (R[! [c;r;l;z]]) (eqT T z z0)).
Proof.
  intros checked Rt zt lt rt ct.
  assert (args : derivable Sigma (j_args Gamma [c;r;l;z] relative_one_readback_frame)).
  { apply arguments_ext_iff. split; [|now rewrite cube_ty_at].
    apply arguments_ext_iff. split; [|rewrite leg_ty_at by reflexivity; exact rt].
    apply arguments_ext_iff. split; [|rewrite leg_ty_at by reflexivity; exact lt].
    apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact (term_context _ _ _ _ zt).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma _ _ _ _ checked args Rt) as result.
  now rewrite readback_type_at in result.
Qed.
End Frame.

Section Weaken.
Context (W X B p a b z0 : tm).
Local Definition F := relative_one_readback_frame W X B p a b z0.
Local Definition C := relative_one_readback_type W X B p a b z0.
Local Definition shift n i := var (n+i).
Local Definition F_shift n := relative_one_readback_frame
  (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0).
Local Definition C_shift n := relative_one_readback_type
  (wk n W) (wk n X) (wk n B) (wk n p) (wk n a) (wk n b) (wk n z0).

Local Lemma prefix_shift n : ren_prefix (Nat.add n) F = F_shift n.
Proof.
  unfold F,relative_one_readback_frame,E3,E2,E1,ren_prefix.
  change ([
      sub_ty (up_sub 3 (shift n)) (cube_ty W X B p a b z0 3 (var 2) (var 1) (var 0));
      sub_ty (up_sub 2 (shift n)) (leg_ty W X B p a b z0 2 false (var 1));
      sub_ty (up_sub 1 (shift n)) (leg_ty W X B p a b z0 1 true (var 0));
      sub_ty (up_sub 0 (shift n)) (T W X B p a b)] = F_shift n).
  unfold F_shift,relative_one_readback_frame,E3,E2,E1.
  unfold cube_ty,leg_ty,leg,T.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)).
  rewrite relative_one_observation_cube_type_substitution, !subst_eqq, !normalized_projection_substitution,
    subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution, !sub_wk_ambient.
  unfold shift. now rewrite <- !wk_as_sub.
Qed.

Local Lemma result_shift n : sub_ty (up_sub 4 (shift n)) C = C_shift n.
Proof.
  unfold C,C_shift,relative_one_readback_type,f,g,D,d.
  rewrite subst_eqq, !subst_thenm, !diagonal_substitution, !pull_substitution, !sub_wk_ambient.
  unfold shift. now rewrite <- !wk_as_sub.
Qed.

Theorem relative_one_readback_frame_weaken Sigma Gamma E R :
  definitions_ok Sigma ->
  derivable Sigma (j_ctx (E ++ Gamma)) ->
  derivable Sigma (j_tm (F ++ Gamma) R C) ->
  derivable Sigma (j_tm (F_shift (length E) ++ E ++ Gamma)
    (sub (up_sub 4 (shift (length E))) R) (C_shift (length E))).
Proof.
  intros checked frame Rt.
  set (n := length E).
  pose proof (derivable_renaming_aligned Sigma checked _ Rt Gamma (E ++ Gamma) F (Nat.add n) eq_refl
    (typed_renaming_weaken Sigma Gamma E frame)) as typed.
  rewrite prefix_shift in typed.
  change (derivable Sigma (j_tm (F_shift n ++ E ++ Gamma) (ren (up_ren 4 (Nat.add n)) R)
    (ren_ty (up_ren 4 (Nat.add n)) C))) in typed.
  rewrite ren_tm_as_sub, ren_ty_as_sub, <- (SourceSubstitution.sub_agree _ _ _ (up_sub_ren_as_sub 4 (Nat.add n))),
    <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 4 (Nat.add n))) in typed.
  fold (shift n) in typed.
  now rewrite result_shift in typed.
Qed.
End Weaken.

Section CubeCongruence.
Context (W X B p a b z0 G z l r : tm).
Local Definition cube := relative_one_observation_cube_type W X B p a b z0 z l r.
Local Definition out := eqT (T W X B p a b) z z0.
Local Definition read h := G[! [h;r;l;z]].
Local Definition weakened := sub (up_sub 4 (fun i => var (1+i))) G.
Local Definition body := weakened[! [var 0;wk 1 r;wk 1 l;wk 1 z]].

Local Lemma body_at h : body[! [h]] = read h.
Proof.
  unfold body,weakened,read. rewrite subst_instantiated_source.
  cbn [length sub_args map].
  assert (drop : sub (up_sub 4 (at_ [h])) (sub (up_sub 4 (fun i => var (1+i))) G) = G).
  { transitivity (sub (up_sub 4 var) G).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [h] (var i)).
    - apply sub_tm_identity,up_sub_identity. intros i; reflexivity. }
  rewrite drop. now rewrite !(SourceSubstitution.subst_args_cancel_wk [h]).
Qed.

Theorem relative_one_readback_cube_change_inhabited Sigma Gamma h k e :
  definitions_ok Sigma ->
  derivable Sigma (j_tm (relative_one_readback_frame W X B p a b z0 ++ Gamma) G
    (relative_one_readback_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma z (T W X B p a b)) ->
  derivable Sigma (j_tm Gamma l
    (eqq W X a b (normalized_projection true W X B p a b z) (normalized_projection true W X B p a b z0))) ->
  derivable Sigma (j_tm Gamma r
    (eqq W X a b (normalized_projection false W X B p a b z) (normalized_projection false W X B p a b z0))) ->
  derivable Sigma (j_tm Gamma h cube) ->
  derivable Sigma (j_tm Gamma k cube) ->
  derivable Sigma (j_tm Gamma e (eqT cube h k)) ->
  exists result, derivable Sigma (j_tm Gamma result (eqT out (read h) (read k))).
Proof.
  intros checked Gt zt lt rt ht kt et.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ht)) as Ct.
  assert (frame : derivable Sigma (j_ctx (cube :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (relative_one_readback_frame_weaken W X B p a b z0 Sigma Gamma [cube] G checked frame Gt) as G'.
  pose proof (weaken_typed_term_aligned _ _ [cube] _ _ checked frame zt) as z'.
  pose proof (weaken_typed_term_aligned _ _ [cube] _ _ checked frame lt) as l'.
  pose proof (weaken_typed_term_aligned _ _ [cube] _ _ checked frame rt) as r'.
  pose proof (variable_derivable Sigma (cube :: Gamma) 0 cube frame eq_refl) as c'.
  change (derivable Sigma (j_tm (cube :: Gamma) (wk 1 z) (wk_ty 1 (T W X B p a b)))) in z'.
  unfold wk_ty,T in z',l',r'. cbn [length] in l',r'. rewrite ren_ty_as_sub, subst_eqm,!subst_thenm,
    !diagonal_substitution,!pull_substitution, <- !wk_as_sub in z'.
  rewrite ren_ty_as_sub,subst_eqq,!normalized_projection_substitution,<- !wk_as_sub in l',r'.
  unfold cube,wk_ty in c'. rewrite ren_ty_as_sub,relative_one_observation_cube_type_substitution, <- !wk_as_sub in c'.
  pose proof (relative_one_readback_instance_typed (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 z0)
    Sigma (cube :: Gamma) weakened (wk 1 z) (wk 1 l) (wk 1 r) (var 0) checked G' z' l' r' c') as body_type.
  assert (shape_body : eqT (T (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)) (wk 1 z) (wk 1 z0) =
    wk_ty 1 out).
  { unfold out,wk_ty,T. rewrite ren_ty_as_sub, subst_eqT,subst_eqm,!subst_thenm,!diagonal_substitution,!pull_substitution.
    now rewrite <- !wk_as_sub. }
  rewrite shape_body in body_type.
  pose proof (relative_one_readback_instance_typed W X B p a b z0 Sigma Gamma G z l r h checked Gt zt lt rt ht) as rh.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rh)) as out_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 cube)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall s t, eqT cube s t = cell Eq 1 cube s t).
  { intros s t. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Ct). }
  rewrite shape in et.
  pose proof (SquareResultCongruence.constant_result_congruence_typed Sigma Gamma 1 cube out body h k e
    checked Ct out_type gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t out_type)
    body_type ht kt et) as eq_read.
  exists (square_result_congruence 1 cube out body h k e).
  change (derivable Sigma (j_tm Gamma (square_result_congruence 1 cube out body h k e)
    (eqT out (body[! [h]]) (body[! [k]])))) in eq_read.
  rewrite (body_at h),(body_at k) in eq_read. exact eq_read.
Qed.
End CubeCongruence.
