(* The two normalized over fields constrain the comparison of the recovered base cubes. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DiagonalRetractionPasting EqualityDifferenceReadback EqualityEndpointTransport
  EqualityEndpointTransportCoherentRight EqualityEndpointTransportNaturality EqualityOverComparisonCancellation
  EqualityPathTransport PostSquareBoundaryPairCoherence PostUnaryCube PostUnaryEqComparison Presupposition
  RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroNormalizedBaseCube RelativeZeroNormalizedOverTransport
  RelativeZeroOverTransport RelativeZeroProjectionBeta RelativeZeroRightChange RelativeZeroTransportNormalization
  ResultTypeFormation SphereBridgeTyping.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Compare.
Context (W X B p a b z0 z field over lambda mu lc rc agreement : tm).
Local Definition T := RelativeZeroTransportNormalization.T W X B p a b.
Local Definition A := eqm W X a b.
Local Definition K := eqm W B (thenm W X B a p) (thenm W X B b p).
Local Definition P := DiagonalRetractionPasting.post W X B a b p.
Local Definition leg which t := normalized_projection which W X B p a b t.
Local Definition first t := leg true t.
Local Definition second t := leg false t.
Local Definition U := relative_zero_field_type W X B p a b z.
Local Definition V t := eqq W B (thenm W X B a p) (thenm W X B b p) (P (first t)) (P (second t)).
Local Definition old := V z0.
Local Definition out := V z.
Local Definition image t := normalized_posted_square W X B p a b z t.
Local Definition base := relative_zero_base_comparison W X B p a b.
Local Definition first_change q := normalized_leg_change W X B p a b z0 true z q.
Local Definition second_change q := normalized_leg_change W X B p a b z0 false z q.
Local Definition left q := normalized_base_leg_change W X B p a b z0 true z q.
Local Definition right q := normalized_base_leg_change W X B p a b z0 false z q.
Local Definition cube l r t s c := term (post_unary_cube W X B a b l r t s c p).
Local Definition lcap := cube (first z) (first z0) (first_change lambda) (first_change mu) lc.
Local Definition rcap := cube (second z) (second z0) (second_change lambda) (second_change mu) rc.
Local Definition on_base t :=
  equality_endpoint_transport_comparison 1 (mapT W B) (thenm W X B a p) (thenm W X B b p)
    (P (first z0)) (P (second z0)) (P (first z)) (P (second z)) t
    (left lambda) (left mu) (right lambda) (right mu) lcap rcap.
Local Definition delta :=
  relative_zero_right_change_path W X B p a b z0 z field lambda mu lc rc.
Local Definition normal q := normalized_field_transport W X B p a b z0 field z q.
Local Definition posted_delta := cube (first z) (second z) (normal lambda) (normal mu) delta.
Local Definition initial_post := normalized_posted_square W X B p a b z0 field.
Local Definition moved t q := normalized_base_move W X B p a b z0 t z q.
Local Definition C2 q := normalized_posted_field W X B p a b z0 field z q.
Local Definition C3 q :=
  equality_endpoint_transport_path_change 1 K (P (first z0)) (P (second z0)) (P (first z)) (P (second z))
    (left q) (right q) initial_post (base z0) over.
Local Definition C4 q := normalized_base_cube W X B p a b z0 z q.
Local Definition mid_tail q :=
  target_transport 1 out (moved initial_post q) (moved (base z0) q) (base z) (C3 q) (C4 q).
Local Definition tail q := normalized_over_tail W X B p a b z0 field over z q.
Local Definition input_type :=
  eqT (eqT out (image (normal lambda)) (base z))
    (target_transport 1 out (image (normal lambda)) (image (normal mu)) (base z) posted_delta (tail mu))
    (tail lambda).
Definition relative_one_base_cube_comparison_type :=
  eqT (eqT out (moved (base z0) lambda) (base z))
    (target_transport 1 out (moved (base z0) lambda) (moved (base z0) mu) (base z) (on_base (base z0)) (C4 mu))
    (C4 lambda).

Theorem relative_one_base_cube_comparison_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma mu (eqT T z0 z)) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma over (relative_zero_over_type W X B p a b z0 field)) ->
  derivable Sigma (j_tm Gamma lc (eqT (eqq W X a b (first z) (first z0)) (first_change lambda) (first_change mu))) ->
  derivable Sigma (j_tm Gamma rc (eqT (eqq W X a b (second z) (second z0)) (second_change lambda) (second_change mu))) ->
  derivable Sigma (j_tm Gamma delta (eqT U (normal lambda) (normal mu))) ->
  derivable Sigma (j_tm Gamma agreement input_type) ->
  exists comparison, derivable Sigma (j_tm Gamma comparison relative_one_base_cube_comparison_type).
Proof.
  intros checked Wt Xt Bt pt a_type bt z0t zt lt mt field_t over_t lct rct dt agreement_t.
  destruct (relative_zero_base_comparison_typed W X B p a b z0 Sigma Gamma
    checked Wt Xt Bt pt a_type bt z0t) as [l0t [r0t base0t]].
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma
    checked Wt Xt Bt pt a_type bt zt) as [l1t [r1t baset]].
  assert (post_leg : forall t, derivable Sigma (j_tm Gamma t A) -> derivable Sigma (j_tm Gamma (P t) K)).
  { intros t t_type. exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Wt Xt Bt a_type bt t_type pt). }
  pose proof (post_leg _ l0t) as pl0.
  pose proof (post_leg _ r0t) as pr0.
  pose proof (post_leg _ l1t) as pl1.
  pose proof (post_leg _ r1t) as pr1.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked pl1)) as K_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked baset)) as out_type.
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (out_gap : derivable Sigma (j_side (s_gap Eq 1 out)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (first_change_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (first_change q) (eqq W X a b (first z) (first z0)))).
  { intros. exact (Logic.proj1 (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma true z q
      checked Wt Xt Bt pt a_type bt z0t zt H)). }
  assert (second_change_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (second_change q) (eqq W X a b (second z) (second z0)))).
  { intros. exact (Logic.proj1 (normalized_leg_change_with_beta W X B p a b z0 Sigma Gamma false z q
      checked Wt Xt Bt pt a_type bt z0t zt H)). }
  assert (left_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (left q) (cell Eq 1 K (P (first z)) (P (first z0))))).
  { intros. now apply normalized_base_leg_change_typed. }
  assert (right_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (right q) (cell Eq 1 K (P (second z)) (P (second z0))))).
  { intros. now apply normalized_base_leg_change_typed. }
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (first z0) (second z0) field p
    checked Wt Xt Bt pt a_type bt l0t r0t field_t) as initial_post_typed.
  cbn zeta in initial_post_typed. rewrite post_unary_eq_comparison_type in initial_post_typed.
  change (derivable Sigma (j_tm Gamma initial_post old)) in initial_post_typed.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b (first z) (first z0) (first_change lambda) (first_change mu) lc p
    checked Wt Xt Bt pt a_type bt l1t l0t (first_change_typed _ lt) (first_change_typed _ mt) lct) as lcap_t.
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b (second z) (second z0) (second_change lambda) (second_change mu) rc p
    checked Wt Xt Bt pt a_type bt r1t r0t (second_change_typed _ lt) (second_change_typed _ mt) rct) as rcap_t.
  cbn zeta in lcap_t,rcap_t. rewrite post_unary_cube_type,post_unary_eq_comparison_type in lcap_t,rcap_t.
  change (derivable Sigma (j_tm Gamma lcap (eqT (cell Eq 1 K (P (first z)) (P (first z0))) (left lambda) (left mu)))) in lcap_t.
  change (derivable Sigma (j_tm Gamma rcap (eqT (cell Eq 1 K (P (second z)) (P (second z0))) (right lambda) (right mu)))) in rcap_t.
  pose proof over_t as over_shape.
  unfold relative_zero_over_type in over_shape. cbn zeta in over_shape. rewrite post_unary_eq_comparison_type in over_shape.
  change (derivable Sigma (j_tm Gamma over (eqT old initial_post (base z0)))) in over_shape.
  pose proof (equality_endpoint_transport_naturality_typed 1 (mapT W B) (thenm W X B a p) (thenm W X B b p)
    (P (first z0)) (P (second z0)) (P (first z)) (P (second z))
    (left lambda) (left mu) (right lambda) (right mu) lcap rcap Sigma Gamma initial_post (base z0) over
    checked K_type pl0 pr0 pl1 pr1 (left_typed _ lt) (left_typed _ mt) (right_typed _ lt) (right_typed _ mt)
    lcap_t rcap_t initial_post_typed base0t over_shape) as C3_square.
  destruct (post_square_boundary_pair_coherence_typed W X B p a b (first z0) (second z0) (first z) (second z)
    field (first_change lambda) (first_change mu) (second_change lambda) (second_change mu) lc rc Sigma Gamma
    checked Wt Xt Bt pt a_type bt l0t r0t l1t r1t field_t
    (first_change_typed _ lt) (first_change_typed _ mt) (second_change_typed _ lt) (second_change_typed _ mt) lct rct)
    as [C2_square C2_square_type].
  assert (move_typed : forall t q, derivable Sigma (j_tm Gamma t old) -> derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (moved t q) out)).
  { intros t q tt qt. exact (normalized_base_move_typed W X B p a b z0 Sigma Gamma t z q
      checked Wt Xt Bt pt a_type bt z0t zt qt tt). }
  assert (normal_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (normal q) U)).
  { intros. now apply normalized_field_transport_typed. }
  assert (image_typed : forall t, derivable Sigma (j_tm Gamma t U) -> derivable Sigma (j_tm Gamma (image t) out)).
  { intros t tt. pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b (first z) (second z) t p
      checked Wt Xt Bt pt a_type bt l1t r1t tt) as post.
    cbn zeta in post. now rewrite post_unary_eq_comparison_type in post. }
  assert (on_base_typed : forall t, derivable Sigma (j_tm Gamma t old) ->
    derivable Sigma (j_tm Gamma (on_base t) (eqT out (moved t lambda) (moved t mu)))).
  { intros t tt. unfold on_base,moved,normalized_base_move.
    exact (equality_endpoint_transport_comparison_typed 1 (mapT W B) (thenm W X B a p) (thenm W X B b p)
      (P (first z0)) (P (second z0)) (P (first z)) (P (second z)) t
      (left lambda) (left mu) (right lambda) (right mu) lcap Sigma Gamma rcap
      checked K_type pl0 pr0 pl1 pr1 tt (left_typed _ lt) (left_typed _ mt)
      (right_typed _ lt) (right_typed _ mt) lcap_t rcap_t). }
  assert (C2_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (C2 q) (eqT out (image (normal q)) (moved initial_post q)))).
  { intros. now apply normalized_posted_field_typed. }
  assert (C3_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (C3 q) (eqT out (moved initial_post q) (moved (base z0) q)))).
  { intros q qt. unfold C3,moved,normalized_base_move.
    exact (equality_endpoint_transport_path_change_typed 1 K (P (first z0)) (P (second z0)) (P (first z)) (P (second z))
      (left q) (right q) Sigma Gamma initial_post (base z0) over checked K_type K_gap pl0 pr0 pl1 pr1
      (left_typed _ qt) (right_typed _ qt) initial_post_typed base0t over_shape). }
  assert (C4_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (C4 q) (eqT out (moved (base z0) q) (base z)))).
  { intros. now apply normalized_base_cube_typed. }
  assert (mid_tail_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (mid_tail q) (eqT out (moved initial_post q) (base z)))).
  { intros q qt. unfold mid_tail.
    exact (target_transport_typed Sigma Gamma 1 out _ _ _ _ _ checked out_type out_gap
      (move_typed _ _ initial_post_typed qt) (move_typed _ _ base0t qt) baset (C3_typed _ qt) (C4_typed _ qt)). }
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b (first z) (second z) (normal lambda) (normal mu) delta p
    checked Wt Xt Bt pt a_type bt l1t r1t (normal_typed _ lt) (normal_typed _ mt) dt) as posted_delta_t.
  cbn zeta in posted_delta_t. rewrite post_unary_cube_type,post_unary_eq_comparison_type in posted_delta_t.
  unfold input_type,tail,normalized_over_tail in agreement_t.
  destruct (equality_over_comparison_tail_typed 1 out (image (normal lambda)) (image (normal mu))
    (moved initial_post lambda) (moved initial_post mu) (base z) posted_delta (C2 lambda) (C2 mu) (on_base initial_post)
    (mid_tail lambda) (mid_tail mu) C2_square agreement Sigma Gamma checked out_type out_gap
    (image_typed _ (normal_typed _ lt)) (image_typed _ (normal_typed _ mt))
    (move_typed _ _ initial_post_typed lt) (move_typed _ _ initial_post_typed mt) baset
    posted_delta_t (C2_typed _ lt) (C2_typed _ mt) (on_base_typed _ initial_post_typed)
    (mid_tail_typed _ lt) (mid_tail_typed _ mt) C2_square_type agreement_t) as [after_C2 after_C2_t].
  unfold mid_tail in after_C2_t.
  set (left_route := target_transport 1 out (moved initial_post lambda) (moved initial_post mu)
    (moved (base z0) mu) (on_base initial_post) (C3 mu)).
  set (right_route := target_transport 1 out (moved initial_post lambda) (moved (base z0) lambda)
    (moved (base z0) mu) (C3 lambda) (on_base (base z0))).
  set (span := eqT out (moved initial_post lambda) (moved (base z0) mu)).
  pose proof (target_transport_typed Sigma Gamma 1 out _ _ _ _ _ checked out_type out_gap
    (move_typed _ _ initial_post_typed lt) (move_typed _ _ initial_post_typed mt) (move_typed _ _ base0t mt)
    (on_base_typed _ initial_post_typed) (C3_typed _ mt)) as left_type.
  pose proof (target_transport_typed Sigma Gamma 1 out _ _ _ _ _ checked out_type out_gap
    (move_typed _ _ initial_post_typed lt) (move_typed _ _ base0t lt) (move_typed _ _ base0t mt)
    (C3_typed _ lt) (on_base_typed _ base0t)) as right_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left_type)) as span_type.
  assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 span)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT span x y = cell Eq 1 span x y) by reflexivity.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ span_type left_type) as id_type.
  change (derivable Sigma (j_tm Gamma
    (equality_endpoint_transport_naturality 1 (mapT W B) (thenm W X B a p) (thenm W X B b p)
      (P (first z0)) (P (second z0)) (P (first z)) (P (second z))
      (left lambda) (left mu) (right lambda) (right mu) lcap rcap initial_post (base z0) over)
    (eqT span right_route left_route))) in C3_square.
  rewrite shape in id_type,C3_square.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 span _ _ _ _ _
    checked span_type span_gap left_type left_type right_type id_type C3_square) as reverse_C3.
  rewrite <- shape in reverse_C3.
  unfold relative_one_base_cube_comparison_type.
  exact (equality_over_comparison_tail_typed 1 out (moved initial_post lambda) (moved initial_post mu)
    (moved (base z0) lambda) (moved (base z0) mu) (base z)
    (on_base initial_post) (C3 lambda) (C3 mu) (on_base (base z0)) (C4 lambda) (C4 mu) _
    after_C2 Sigma Gamma checked out_type out_gap
    (move_typed _ _ initial_post_typed lt) (move_typed _ _ initial_post_typed mt)
    (move_typed _ _ base0t lt) (move_typed _ _ base0t mt) baset
    (on_base_typed _ initial_post_typed) (C3_typed _ lt) (C3_typed _ mt) (on_base_typed _ base0t)
    (C4_typed _ lt) (C4_typed _ mt) reverse_C3 after_C2_t).
Qed.
End Compare.
