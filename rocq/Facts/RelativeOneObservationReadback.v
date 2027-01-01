(* Reassemble a reversed diagonal path from a pair of observed changes and its base cube. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalReadbackCoherentChange DiagonalPathReadbackChange DiagonalRestrictedLegs
  DiagonalRetractionPasting EqualityEndpointTransport EqualityTelescopeFormation Presupposition ResultTypeFormation SphereBridgeTyping PostUnaryEqComparison ProductProjectionTyping PullbackFormation
  RelativeOneBaseCubeSquare RelativeZeroBaseComparison RelativeZeroProjectionBeta RelativeZeroRawSquare.
Local Opaque glue postc pull_sg thenm.

Section Readback.
Context (W X B p a b z0 : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition f := thenm W X D a d.
Local Definition g := thenm W X D b d.
Local Definition T := eqm W D f g.
Local Definition A := thenm W X B a p.
Local Definition Z := thenm W X B b p.
Local Definition K := eqm W B A Z.
Local Definition leg which z := normalized_projection which W X B p a b z.
Local Definition first z := leg true z.
Local Definition second z := leg false z.
Local Definition base := relative_zero_base_comparison W X B p a b.
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition posted u v h :=
  term (post_unary_eq_comparison W X B a b u v h p).
Definition relative_one_observation_move z l r :=
  equality_endpoint_transport 1 K (P (first z0)) (P (second z0)) (P (first z)) (P (second z)) (base z0)
    (posted (first z) (first z0) l) (posted (second z) (second z0) r).
Definition relative_one_observation_cube_type z l r :=
  eqT (eqq W B A Z (P (first z)) (P (second z))) (relative_one_observation_move z l r) (base z).

Theorem relative_one_observation_move_typed Sigma Gamma z l r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma l (eqq W X a b (first z) (first z0))) ->
  derivable Sigma (j_tm Gamma r (eqq W X a b (second z) (second z0))) ->
  derivable Sigma (j_tm Gamma (relative_one_observation_move z l r) (eqq W B A Z (P (first z)) (P (second z)))).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt rt.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma checked Wt Xt Bt pt at' bt z0t)
    as [l0t [r0t b0t]].
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma checked Wt Xt Bt pt at' bt zt)
    as [l1t [r1t b1t]].
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (first z) (first z0) l p
    checked Wt Xt Bt pt at' bt l1t l0t lt) as plt.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (second z) (second z0) r p
    checked Wt Xt Bt pt at' bt r1t r0t rt) as prt.
  cbv zeta in plt,prt. rewrite !post_unary_eq_comparison_type in plt,prt.
  assert (post_path : forall t, derivable Sigma (j_tm Gamma t (eqm W X a b)) -> derivable Sigma (j_tm Gamma (P t) K)).
  { intros t tt. exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Bt at' bt tt pt). }
  pose proof (post_path _ l0t) as x0t.
  pose proof (post_path _ l1t) as x1t.
  pose proof (post_path _ r0t) as y0t.
  pose proof (post_path _ r1t) as y1t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x0t)) as K_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_endpoint_transport_typed Sigma Gamma 1 K _ _ _ _ (base z0) _ _
    checked K_type gap x0t y0t x1t y1t b0t plt prt) as moved.
  exact moved.
Qed.

Theorem relative_one_observation_cube_type_formed Sigma Gamma z l r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma l (eqq W X a b (first z) (first z0))) ->
  derivable Sigma (j_tm Gamma r (eqq W X a b (second z) (second z0))) ->
  derivable Sigma (j_ty Gamma (relative_one_observation_cube_type z l r)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt rt.
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma checked Wt Xt Bt pt at' bt zt)
    as [_ [_ b1t]].
  unfold relative_one_observation_cube_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked b1t)).
  - exact (relative_one_observation_move_typed Sigma Gamma z l r checked Wt Xt Bt pt at' bt z0t zt lt rt).
  - exact b1t.
Qed.

Theorem relative_one_observation_readback_inhabited Sigma Gamma z l r c :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma l (eqq W X a b (first z) (first z0))) ->
  derivable Sigma (j_tm Gamma r (eqq W X a b (second z) (second z0))) ->
  derivable Sigma (j_tm Gamma c (relative_one_observation_cube_type z l r)) ->
  exists readback, derivable Sigma (j_tm Gamma readback (eqq W D f g z z0)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt rt ct.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma checked Wt Xt Bt pt at' bt z0t)
    as [l0t [r0t _]].
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma checked Wt Xt Bt pt at' bt zt)
    as [l1t [r1t _]].
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (first z) (first z0) l p
    checked Wt Xt Bt pt at' bt l1t l0t lt) as plt.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (second z) (second z0) r p
    checked Wt Xt Bt pt at' bt r1t r0t rt) as prt.
  cbv zeta in plt,prt. rewrite !post_unary_eq_comparison_type in plt,prt.
  pose proof (relative_one_base_cube_square_typed W X B p a b z0 z _ _ c Sigma Gamma
    checked Wt Xt Bt pt at' bt z0t zt plt prt ct) as sqt.
  destruct (relative_zero_raw_square_reassembled W X B p a b Sigma Gamma z z0 l r _ checked
    Wt Xt Bt pt at' bt zt z0t lt rt sqt) as (L & R & agreement & Lt & Rt & agree_t).
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Dt at' dt) as ft.
  destruct (diagonal_restricted_legs_typed X B p W b f z Sigma Gamma checked Xt Bt pt Wt bt ft zt)
    as [zlt [zrt zct]].
  destruct (diagonal_restricted_legs_typed X B p W b f z0 Sigma Gamma checked Xt Bt pt Wt bt ft z0t)
    as [z0lt [z0rt z0ct]].
  destruct (diagonal_readback_coherent_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    Wt Xt Bt pt bt ft zlt zrt z0lt z0rt zct z0ct Lt Rt agree_t) as [comparison comparison_type].
  exact (diagonal_path_readback_change W X B p b f Sigma Gamma z z0 comparison
    checked Wt Xt Bt pt bt ft zt z0t comparison_type).
Qed.
End Readback.

From Stdlib Require Import List.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalPathSubstitution EqualityEndpointTransportActions
  NamedTermSubstitution PasteSubstitution RenamingInduction RenamingSound RenamingSubstitution RenamingSyntax
  RelativeZeroOverSubstitution SourceSubstitution TermFormation TypedRenaming.
Import ListNotations.

Lemma relative_one_observation_move_substitution rho W X B p a b z0 z l r :
  sub rho (relative_one_observation_move W X B p a b z0 z l r) =
  relative_one_observation_move (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a)
    (sub rho b) (sub rho z0) (sub rho z) (sub rho l) (sub rho r).
Proof.
  unfold relative_one_observation_move,K,P,first,second,leg,base,posted,DiagonalRetractionPasting.post.
  rewrite equality_endpoint_transport_substitution,subst_eqm. unfold A,Z. rewrite !subst_thenm.
  rewrite !relative_zero_base_comparison_substitution,!DiagonalPathSubstitution.post_equation_substitution.
  repeat change (sub rho (term ?x)) with (term (sub_cel rho x)).
  now rewrite !post_unary_eq_comparison_substitution,!normalized_projection_substitution.
Qed.

Lemma relative_one_observation_cube_type_substitution rho W X B p a b z0 z l r :
  sub_ty rho (relative_one_observation_cube_type W X B p a b z0 z l r) =
  relative_one_observation_cube_type (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a)
    (sub rho b) (sub rho z0) (sub rho z) (sub rho l) (sub rho r).
Proof.
  unfold relative_one_observation_cube_type,A,Z,P,first,second,leg,base,DiagonalRetractionPasting.post.
  rewrite subst_eqT,subst_eqq,!subst_thenm,relative_one_observation_move_substitution,
    !relative_zero_base_comparison_substitution,!DiagonalPathSubstitution.post_equation_substitution.
  now rewrite !normalized_projection_substitution.
Qed.
