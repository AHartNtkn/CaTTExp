(* Exact posted action on the base family of the two normalized observations. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalPathSubstitution DiagonalRetractionPasting
  EndpointTransportComparisonReflexivity EqualityDifferenceReadback EqualityEndpointTransportCoherentRight EqualityPathTransport EqualityTargetTransportLaws
  PostCubeReflexivity PostUnaryCube PostUnaryEqComparison Presupposition
  RelativeOneObservationReadback RelativeZeroBaseComparison RelativeZeroOverSubstitution RelativeZeroProjectionBeta
  ResultTypeFormation SphereBridgeTyping.
Local Opaque glue postc pull_sg thenm.

Section BaseAction.
Context (W X B p a b z0 z : tm).
Local Definition T :=
  let D := pull X X B p p in let d := diagonal X B p in
  eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition K := mapT W B.
Local Definition A := thenm W X B a p.
Local Definition Z := thenm W X B b p.
Local Definition H := eqq W B A Z.
Local Definition leg which q := normalized_projection which W X B p a b q.
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition base := relative_zero_base_comparison W X B p a b.
Local Definition leg_type which := eqq W X a b (leg which z) (leg which z0).
Local Definition post which h := term (post_unary_eq_comparison W X B a b (leg which z) (leg which z0) h p).
Local Definition post_cap which h k e := term (post_unary_cube W X B a b (leg which z) (leg which z0) h k e p).
Local Definition move := relative_one_observation_move W X B p a b z0 z.
Definition relative_one_observation_action l l' r r' lc rc :=
  equality_endpoint_transport_comparison 1 K A Z
    (P (leg true z0)) (P (leg false z0)) (P (leg true z)) (P (leg false z)) (base z0)
    (post true l) (post true l') (post false r) (post false r')
    (post_cap true l l' lc) (post_cap false r r' rc).

Local Definition output := H (P (leg true z)) (P (leg false z)).
Definition relative_one_observation_transport l l' r r' lc rc c :=
  target_transport 1 output (move l r) (move l' r') (base z)
    (relative_one_observation_action l l' r r' lc rc) c.
Local Definition identity which h := reflT (leg_type which) h.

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

Local Lemma leg_typed which q : derivable Sigma (j_tm Gamma q T) ->
  derivable Sigma (j_tm Gamma (leg which q) (eqm W X a b)).
Proof.
  intros qt.
  destruct (relative_zero_base_comparison_typed W X B p a b q Sigma Gamma checked Wt Xt Bt pt at' bt qt)
    as [l [r _]].
  destruct which; assumption.
Qed.
Local Lemma base_typed q : derivable Sigma (j_tm Gamma q T) ->
  derivable Sigma (j_tm Gamma (base q) (H (P (leg true q)) (P (leg false q)))).
Proof.
  intros qt.
  exact (Logic.proj2 (Logic.proj2 (relative_zero_base_comparison_typed W X B p a b q Sigma Gamma
    checked Wt Xt Bt pt at' bt qt))).
Qed.
Local Lemma projected_typed which q : derivable Sigma (j_tm Gamma q T) ->
  derivable Sigma (j_tm Gamma (P (leg which q)) (eqm W B A Z)).
Proof.
  intros qt. exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Bt at' bt (leg_typed which q qt) pt).
Qed.
Local Lemma posted_typed which h : derivable Sigma (j_tm Gamma h (leg_type which)) ->
  derivable Sigma (j_tm Gamma (post which h) (H (P (leg which z)) (P (leg which z0)))).
Proof.
  intros ht.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (leg which z) (leg which z0) h p
    checked Wt Xt Bt pt at' bt (leg_typed which z zt) (leg_typed which z0 z0t) ht) as result.
  cbv zeta in result. now rewrite post_unary_eq_comparison_type in result.
Qed.
Local Lemma cap_typed which h k e :
  derivable Sigma (j_tm Gamma h (leg_type which)) ->
  derivable Sigma (j_tm Gamma k (leg_type which)) ->
  derivable Sigma (j_tm Gamma e (eqT (leg_type which) h k)) ->
  derivable Sigma (j_tm Gamma (post_cap which h k e) (cell Eq 1 (H (P (leg which z)) (P (leg which z0)))
    (post which h) (post which k))).
Proof.
  intros ht kt et.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b (leg which z) (leg which z0) h k e p
    checked Wt Xt Bt pt at' bt (leg_typed which z zt) (leg_typed which z0 z0t) ht kt et) as result.
  cbv zeta in result. rewrite post_unary_cube_type, post_unary_eq_comparison_type in result.
  exact result.
Qed.

Theorem relative_one_observation_action_typed l l' r r' lc rc :
  derivable Sigma (j_tm Gamma l (leg_type true)) ->
  derivable Sigma (j_tm Gamma l' (leg_type true)) ->
  derivable Sigma (j_tm Gamma r (leg_type false)) ->
  derivable Sigma (j_tm Gamma r' (leg_type false)) ->
  derivable Sigma (j_tm Gamma lc (eqT (leg_type true) l l')) ->
  derivable Sigma (j_tm Gamma rc (eqT (leg_type false) r r')) ->
  derivable Sigma (j_tm Gamma (relative_one_observation_action l l' r r' lc rc)
    (eqT output (move l r) (move l' r'))).
Proof.
  intros lt l't rt r't lct rct.
  pose proof (projected_typed true z zt) as x1t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x1t)) as Kt.
  exact (equality_endpoint_transport_comparison_typed 1 K A Z _ _ _ _ _ _ _ _ _ _ Sigma Gamma _
    checked Kt (projected_typed true z0 z0t) (projected_typed false z0 z0t)
    x1t (projected_typed false z zt) (base_typed z0 z0t)
    (posted_typed true l lt) (posted_typed true l' l't) (posted_typed false r rt) (posted_typed false r' r't)
    (cap_typed true l l' lc lt l't lct) (cap_typed false r r' rc rt r't rct)).
Qed.

Theorem relative_one_observation_transport_typed l l' r r' lc rc c :
  derivable Sigma (j_tm Gamma l (leg_type true)) ->
  derivable Sigma (j_tm Gamma l' (leg_type true)) ->
  derivable Sigma (j_tm Gamma r (leg_type false)) ->
  derivable Sigma (j_tm Gamma r' (leg_type false)) ->
  derivable Sigma (j_tm Gamma lc (eqT (leg_type true) l l')) ->
  derivable Sigma (j_tm Gamma rc (eqT (leg_type false) r r')) ->
  derivable Sigma (j_tm Gamma c (relative_one_observation_cube_type W X B p a b z0 z l' r')) ->
  derivable Sigma (j_tm Gamma (relative_one_observation_transport l l' r r' lc rc c)
    (relative_one_observation_cube_type W X B p a b z0 z l r)).
Proof.
  intros lt l't rt r't lct rct ct.
  pose proof (relative_one_observation_action_typed l l' r r' lc rc lt l't rt r't lct rct) as cap.
  pose proof (relative_one_observation_move_typed W X B p a b z0 Sigma Gamma z l r checked Wt Xt Bt pt at' bt z0t zt lt rt) as mt.
  pose proof (relative_one_observation_move_typed W X B p a b z0 Sigma Gamma z l' r' checked Wt Xt Bt pt at' bt z0t zt l't r't) as m't.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked mt)) as output_type.
  assert (out_gap : derivable Sigma (j_side (s_gap Eq 1 output)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  exact (target_transport_typed Sigma Gamma 1 output (move l r) (move l' r') (base z) _ _
    checked output_type out_gap mt m't (base_typed z zt) cap ct).
Qed.

Theorem relative_one_observation_action_identity_inhabited l r lc rc lb rb :
  derivable Sigma (j_tm Gamma l (leg_type true)) ->
  derivable Sigma (j_tm Gamma r (leg_type false)) ->
  derivable Sigma (j_tm Gamma lc (eqT (leg_type true) l l)) ->
  derivable Sigma (j_tm Gamma rc (eqT (leg_type false) r r)) ->
  derivable Sigma (j_tm Gamma lb (eqT (eqT (H (P (leg true z)) (P (leg true z0))) (post true l) (post true l))
    (post_cap true l l lc) (reflT (H (P (leg true z)) (P (leg true z0))) (post true l)))) ->
  derivable Sigma (j_tm Gamma rb (eqT (eqT (H (P (leg false z)) (P (leg false z0))) (post false r) (post false r))
    (post_cap false r r rc) (reflT (H (P (leg false z)) (P (leg false z0))) (post false r)))) ->
  exists beta, derivable Sigma (j_tm Gamma beta
    (eqT (eqT output (move l r) (move l r))
      (relative_one_observation_action l l r r lc rc)
      (refl (inverse_hom 1 output) (move l r)))).
Proof.
  intros lt rt lct rct lbt rbt.
  pose proof (projected_typed true z zt) as x1t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked x1t)) as Kt.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 (eqm W B A Z))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  unfold relative_one_observation_action.
  rewrite equality_endpoint_transport_comparison_expansion.
  exact (endpoint_transport_pair_identity_inhabited 1 (eqm W B A Z)
    (P (leg true z0)) (P (leg false z0)) (P (leg true z)) (P (leg false z)) (base z0)
    (post true l) (post false r) (post_cap true l l lc) (post_cap false r r rc)
    _ _ Sigma Gamma checked Kt gap
    (projected_typed true z0 z0t) (projected_typed false z0 z0t) x1t (projected_typed false z zt)
    (base_typed z0 z0t) (posted_typed true l lt) (posted_typed false r rt)
    (cap_typed true l l lc lt lt lct)
    (cap_typed false r r rc rt rt rct) lbt rbt).
Qed.
Theorem relative_one_observation_action_reflexivity_inhabited l r :
  derivable Sigma (j_tm Gamma l (leg_type true)) ->
  derivable Sigma (j_tm Gamma r (leg_type false)) ->
  exists beta, derivable Sigma (j_tm Gamma beta
    (eqT (eqT output (move l r) (move l r))
      (relative_one_observation_action l l r r (identity true l) (identity false r))
      (refl (inverse_hom 1 output) (move l r)))).
Proof.
  intros lt rt.
  assert (leg_refl : forall which h, derivable Sigma (j_tm Gamma h (leg_type which)) ->
    derivable Sigma (j_tm Gamma (identity which h) (eqT (leg_type which) h h))).
  { intros which h ht. unfold identity,leg_type.
    apply formed_higher_reflexivity_typed.
    - exact (Logic.proj2 (term_presupposition _ _ _ _ checked ht)).
    - exact ht. }
  pose proof (post_cube_reflexivity_typed Sigma Gamma W X B p a b (leg true z) (leg true z0) l
    Wt Xt Bt pt at' bt (leg_typed true z zt) (leg_typed true z0 z0t) lt) as lbt.
  pose proof (post_cube_reflexivity_typed Sigma Gamma W X B p a b (leg false z) (leg false z0) r
    Wt Xt Bt pt at' bt (leg_typed false z zt) (leg_typed false z0 z0t) rt) as rbt.
  exact (relative_one_observation_action_identity_inhabited l r (identity true l) (identity false r) _ _
    lt rt (leg_refl true l lt) (leg_refl false r rt) lbt rbt).
Qed.
Theorem relative_one_observation_transport_identity_inhabited l r lc rc c beta :
  derivable Sigma (j_tm Gamma l (leg_type true)) ->
  derivable Sigma (j_tm Gamma r (leg_type false)) ->
  derivable Sigma (j_tm Gamma c (relative_one_observation_cube_type W X B p a b z0 z l r)) ->
  derivable Sigma (j_tm Gamma beta (eqT (eqT output (move l r) (move l r))
    (relative_one_observation_action l l r r lc rc)
    (refl (inverse_hom 1 output) (move l r)))) ->
  exists result, derivable Sigma (j_tm Gamma result (eqT (relative_one_observation_cube_type W X B p a b z0 z l r)
    (relative_one_observation_transport l l r r lc rc c) c)).
Proof.
  intros lt rt ct beta_type.
  pose proof (relative_one_observation_move_typed W X B p a b z0 Sigma Gamma z l r checked Wt Xt Bt pt at' bt z0t zt lt rt) as mt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked mt)) as output_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 output)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  set (A' := relative_one_observation_cube_type W X B p a b z0 z l r).
  set (q := relative_one_observation_action l l r r lc rc).
  set (id := refl (inverse_hom 1 output) (move l r)).
  change (derivable Sigma (j_tm Gamma beta (eqT (eqT output (move l r) (move l r)) q id))) in beta_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked beta_type))) as [qt idt].
  pose proof (target_transport_path_change_typed 1 output (move l r) (move l r) (base z) c Sigma Gamma q id beta
    checked output_type gap mt mt (base_typed z zt) ct qt idt beta_type) as first.
  pose proof (target_transport_reflexivity_typed 1 output (move l r) (base z) c Sigma Gamma
    checked output_type gap mt (base_typed z zt) ct) as second.
  pose proof (target_transport_typed Sigma Gamma 1 output (move l r) (move l r) (base z) q c
    checked output_type gap mt mt (base_typed z zt) qt ct) as whole.
  pose proof (target_transport_typed Sigma Gamma 1 output (move l r) (move l r) (base z) id c
    checked output_type gap mt mt (base_typed z zt) idt ct) as mid.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ct)) as A_type.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A')))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall h k, eqT A' h k = cell Eq 1 A' h k).
  { intros h k. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ A_type). }
  change (derivable Sigma (j_tm Gamma (target_transport_path_change 1 output (move l r) (move l r) (base z) c q id beta)
    (eqT A' (relative_one_observation_transport l l r r lc rc c)
      (target_transport 1 output (move l r) (move l r) (base z) id c)))) in first.
  change (derivable Sigma (j_tm Gamma (target_transport_reflexivity 1 output (move l r) (base z) c)
    (eqT A' (target_transport 1 output (move l r) (move l r) (base z) id c) c))) in second.
  change (exists result, derivable Sigma (j_tm Gamma result (eqT A'
    (relative_one_observation_transport l l r r lc rc c) c))).
  rewrite !shape in first,second |- *.
  eexists. exact (equality_path_rebase_typed Sigma Gamma true 1 A' _ _ _ _ _
    checked A_type A_gap whole mid ct first second).
Qed.
Theorem relative_one_observation_transport_reflexivity_inhabited l r c :
  derivable Sigma (j_tm Gamma l (leg_type true)) ->
  derivable Sigma (j_tm Gamma r (leg_type false)) ->
  derivable Sigma (j_tm Gamma c (relative_one_observation_cube_type W X B p a b z0 z l r)) ->
  exists result, derivable Sigma (j_tm Gamma result (eqT (relative_one_observation_cube_type W X B p a b z0 z l r)
    (relative_one_observation_transport l l r r (identity true l) (identity false r) c) c)).
Proof.
  intros lt rt ct.
  destruct (relative_one_observation_action_reflexivity_inhabited l r lt rt) as [beta beta_type].
  exact (relative_one_observation_transport_identity_inhabited l r (identity true l) (identity false r) c beta
    lt rt ct beta_type).
Qed.
End Typed.
End BaseAction.

From CaTTExp.Facts Require Import NamedTermSubstitution PasteSubstitution.
Lemma relative_one_observation_action_substitution rho W X B p a b z0 z l l' r r' lc rc :
  sub rho (relative_one_observation_action W X B p a b z0 z l l' r r' lc rc) =
  relative_one_observation_action (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) (sub rho z) (sub rho l) (sub rho l') (sub rho r) (sub rho r') (sub rho lc) (sub rho rc).
Proof.
  unfold relative_one_observation_action,post_cap,post,leg,base,K,A,Z,P,DiagonalRetractionPasting.post.
  rewrite equality_endpoint_transport_comparison_substitution,!subst_thenm.
  rewrite !DiagonalPathSubstitution.post_equation_substitution,!relative_zero_base_comparison_substitution,!post_square_term_substitution.
  repeat change (sub rho (term ?t)) with (term (sub_cel rho t)).
  now rewrite !post_unary_cube_substitution,!normalized_projection_substitution.
Qed.

Lemma relative_one_observation_transport_substitution rho W X B p a b z0 z l l' r r' lc rc c :
  sub rho (relative_one_observation_transport W X B p a b z0 z l l' r r' lc rc c) =
  relative_one_observation_transport (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho b)
    (sub rho z0) (sub rho z) (sub rho l) (sub rho l') (sub rho r) (sub rho r') (sub rho lc) (sub rho rc) (sub rho c).
Proof.
  unfold relative_one_observation_transport,output,move,H,A,Z,P,leg,base,DiagonalRetractionPasting.post.
  rewrite target_transport_substitution,relative_one_observation_action_substitution,
    !relative_one_observation_move_substitution,!relative_zero_base_comparison_substitution.
  now rewrite subst_eqq,!subst_thenm,!DiagonalPathSubstitution.post_equation_substitution,!normalized_projection_substitution.
Qed.
