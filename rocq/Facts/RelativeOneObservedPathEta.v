(* Any uniform readback of the normalized observations reflects the original path after recentering. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping DiagonalPathSubstitution EqualityPathTransport
  EqualityPointElimination EqualityReadbackAdjust EqualityTelescopeFormation NamedTermSubstitution PasteSubstitution
  Presupposition PullbackFormation RelativeOneObservationReadback RelativeOneReadbackFrame RelativeZeroNormalizedBaseCube
  RelativeZeroTransportNormalization RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation
  SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque glue postc pull_sg thenm.

Section Observations.
Context (W X B p a b z0 : tm).
Local Definition U W X B p a b :=
  let D := pull X X B p p in
  let d := diagonal X B p in
  eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition T := U W X B p a b.
Local Definition F := relative_one_readback_frame W X B p a b z0.
Local Definition C := relative_one_readback_type W X B p a b z0.
Local Definition left := normalized_leg_change W X B p a b z0 true.
Local Definition right := normalized_leg_change W X B p a b z0 false.
Local Definition cube := normalized_base_cube W X B p a b z0.
Local Definition observation z lambda := [cube z lambda;right z lambda;left z lambda;z].
Local Definition e_context := [eq_point_type true 1 T z0;T].
Local Definition lifted G := sub (up_sub 4 (fun i => var (2+i))) G.
Local Definition left2 :=
  normalized_leg_change (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0)
    true (var 1) (var 0).
Local Definition right2 :=
  normalized_leg_change (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0)
    false (var 1) (var 0).
Local Definition cube2 :=
  normalized_base_cube (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0) (var 1) (var 0).
Local Definition body G := (lifted G)[! [cube2;right2;left2;var 1]].
Local Definition id := refl (inverse_hom 1 T) z0.
Definition relative_one_observed_readback G z lambda := G[! observation z lambda].
Definition relative_one_observed_readback_base G := relative_one_observed_readback G z0 id.
Definition relative_one_observed_readback_adjusted G z lambda :=
  equality_path_rebase false 1 T z0 z0 z (relative_one_observed_readback_base G) (relative_one_observed_readback G z lambda).

Local Lemma body_at G z lambda :
  (body G)[! [lambda;z]] = relative_one_observed_readback G z lambda.
Proof.
  unfold body,lifted,relative_one_observed_readback,observation.
  rewrite subst_instantiated_source.
  assert (drop : sub (up_sub 4 (at_ [lambda;z])) (sub (up_sub 4 (fun i => var (2+i))) G) = G).
  { transitivity (sub (up_sub 4 var) G).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [lambda;z] (var i)).
    - apply sub_tm_identity,up_sub_identity. intros i; reflexivity. }
  cbn [length sub_args map]. rewrite drop.
  unfold left2,right2,cube2,left,right,cube.
  rewrite !normalized_leg_change_substitution, normalized_base_cube_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [lambda;z]).
Qed.

Local Lemma shift_T :
  wk_ty 2 T = U
    (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b).
Proof.
  unfold T,U,wk_ty; cbv zeta.
  rewrite ren_ty_as_sub,subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
  now rewrite <- !wk_as_sub.
Qed.

Theorem relative_one_observed_readback_typed Sigma Gamma G z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda (eqT T z0 z)) ->
  derivable Sigma (j_tm (F ++ Gamma) G C) ->
  derivable Sigma (j_tm Gamma (relative_one_observed_readback G z lambda) (eqT T z z0)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt Gt.
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma true z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt) as [left_type _].
  destruct (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma false z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt) as [right_type _].
  pose proof (normalized_base_cube_typed W X B p a b z0 Sigma Gamma z lambda
    checked Wt Xt Bt pt at' bt z0t zt lt) as cube_type.
  exact (relative_one_readback_instance_typed W X B p a b z0 Sigma Gamma G z _ _ _
    checked Gt zt left_type right_type cube_type).
Qed.

Theorem relative_one_observed_readback_base_typed Sigma Gamma G :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm (F ++ Gamma) G C) ->
  derivable Sigma (j_tm Gamma (relative_one_observed_readback_base G) (eqT T z0 z0)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t Gt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0t)) as Tt.
  assert (reflexive : derivable Sigma (j_ty Gamma (cell Eq 1 T z0 z0))).
  { apply reflexivity_cell_formation; try assumption. split; [discriminate|reflexivity]. }
  pose proof (refl_at_typed Sigma Gamma 1 T z0 z0 reflexive) as id_type.
  exact (relative_one_observed_readback_typed Sigma Gamma G z0 id checked Wt Xt Bt pt at' bt z0t z0t id_type Gt).
Qed.

Theorem relative_one_observed_readback_agrees_typed Sigma Gamma G z lambda :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma lambda (eqT T z0 z)) ->
  derivable Sigma (j_tm (F ++ Gamma) G C) ->
  exists eta, derivable Sigma (j_tm Gamma eta
    (eqT (eqT T z0 z) (relative_one_observed_readback_adjusted G z lambda) lambda)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt Gt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked z0t)) as Tt.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (relative_one_observed_readback_base_typed Sigma Gamma G checked Wt Xt Bt pt at' bt z0t Gt) as base_type.
  pose proof (equality_point_argument_action Sigma Gamma true 1 T z0 z lambda
    checked Tt z0t gap zt lt) as [frame _].
  change (derivable Sigma (j_ctx (e_context ++ Gamma))) in frame.
  pose proof (relative_one_readback_frame_weaken W X B p a b z0 Sigma Gamma e_context G checked frame Gt) as G2t.
  pose proof (weaken_typed_term_aligned _ _ e_context _ _ checked frame Wt) as W'.
  pose proof (weaken_typed_term_aligned _ _ e_context _ _ checked frame Xt) as X'.
  pose proof (weaken_typed_term_aligned _ _ e_context _ _ checked frame Bt) as B'.
  pose proof (weaken_typed_term_aligned _ _ e_context _ _ checked frame pt) as p'.
  pose proof (weaken_typed_term_aligned _ _ e_context _ _ checked frame at') as a'.
  pose proof (weaken_typed_term_aligned _ _ e_context _ _ checked frame bt) as b'.
  pose proof (weaken_typed_term_aligned _ _ e_context _ _ checked frame z0t) as z0'.
  cbn [e_context length] in W',X',B',p',a',b',z0'.
  assert (map_at : forall u v, wk_ty 2 (mapT u v) = mapT (wk 2 u) (wk 2 v)).
  { intros u v. unfold wk_ty. rewrite ren_ty_as_sub.
    change (mapT (sub (fun i => var (2+i)) u) (sub (fun i => var (2+i)) v) = mapT (wk 2 u) (wk 2 v)).
    now rewrite <- !wk_as_sub. }
  rewrite map_at in p',a',b'. rewrite shift_T in z0'.
  pose proof (variable_derivable Sigma (e_context ++ Gamma) 1 T frame eq_refl) as z'.
  pose proof (variable_derivable Sigma (e_context ++ Gamma) 0 (eq_point_type true 1 T z0) frame eq_refl) as l'.
  change (derivable Sigma (j_tm (e_context ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 T)) (wk 1 (wk 1 z0)) (var 1)))) in l'.
  rewrite wk_ty_plus,wk_add in l'.
  change (derivable Sigma (j_tm (e_context ++ Gamma) (var 0) (cell Eq 1 (wk_ty 2 T) (wk 2 z0) (var 1)))) in l'.
  rewrite shift_T in z',l'.
  destruct (normalized_leg_change_with_beta (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0)
    Sigma (e_context ++ Gamma) true (var 1) (var 0) checked W' X' B' p' a' b' z0' z' l') as [left_type _].
  destruct (normalized_leg_change_with_beta (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0)
    Sigma (e_context ++ Gamma) false (var 1) (var 0) checked W' X' B' p' a' b' z0' z' l') as [right_type _].
  pose proof (normalized_base_cube_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0)
    Sigma (e_context ++ Gamma) (var 1) (var 0) checked W' X' B' p' a' b' z0' z' l') as cube_type.
  pose proof (relative_one_readback_instance_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 z0)
    Sigma (e_context ++ Gamma) (lifted G) (var 1) _ _ _ checked G2t z' left_type right_type cube_type) as body_t.
  change (derivable Sigma (j_tm (e_context ++ Gamma) (body G) (cell Eq 1
    (U (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b)) (var 1) (wk 2 z0)))) in body_t.
  rewrite <- shift_T in body_t.
  assert (base_compute : (body G)[! eq_point_data 1 T z0] = relative_one_observed_readback_base G).
  { unfold eq_point_data. apply body_at. }
  assert (base_at : derivable Sigma (j_tm Gamma ((body G)[! eq_point_data 1 T z0]) (cell Eq 1 T z0 z0))).
  { now rewrite base_compute. }
  pose proof (adjusted_readback_agreement_typed 1 T z0 (body G) Sigma Gamma z lambda
    checked Tt z0t gap zt lt base_at body_t) as eta.
  exists (adjusted_readback_agreement 1 T z0 (body G) z lambda).
  change (derivable Sigma (j_tm Gamma (adjusted_readback_agreement 1 T z0 (body G) z lambda)
    (eqT (eqT T z0 z)
      (equality_path_rebase false 1 T z0 z0 z ((body G)[! eq_point_data 1 T z0]) ((body G)[! [lambda;z]])) lambda))) in eta.
  rewrite base_compute,body_at in eta. exact eta.
Qed.
End Observations.
