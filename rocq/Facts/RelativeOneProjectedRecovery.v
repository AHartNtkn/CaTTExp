(* The first comparison determines both normalized projections of the posted lift. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalComparedFields DiagonalProjectedComparison DiagonalRetractionPasting
  EqualityDifferenceReadback EqualityOverComparisonCancellation EqualityPathTransport PostCubeTransport PostUnaryCube
  PostUnaryEqComparison Presupposition PullbackFormation RelativeOneBaseCubeComparison RelativeOnePairReadback
  RelativeOnePairTransport RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroNormalizedOverTransport RelativeZeroOverTransport RelativeZeroRightChange RelativeZeroTransportNormalization
  ResultTypeFormation SphereBridgeTyping UnaryPostWhiskSyntax.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Recover.
Context (W X B p a b h k lambda e0 r0 : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition projection := DiagonalRetractionPasting.post W X D a b d.
Local Definition z0 := projection h.
Local Definition z := projection k.
Local Definition center := DiagonalRetractionPasting.post W X D a a d (reflT (mapT W X) a).
Local Definition initial := relative_zero_seeded_fields W X B p a b h e0 r0.
Local Definition terminal := relative_zero_seeded_fields W X B p a b k e0 r0.
Local Definition field q := relative_zero_field_type W X B p a b q.
Local Definition leg := RelativeZeroProjectionBeta.normalized_projection.
Local Definition T := eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition chosen := diagonal_projected_comparison true W X B p a b h k lambda.
Local Definition posted := term (post_unary_eq_comparison W X D a b h k chosen d).
Local Definition leg_move which q := normalized_leg_change W X B p a b z0 which z q.
Local Definition leg_type which := eqq W X a b (leg which W X B p a b z) (leg which W X B p a b z0).
Local Definition compared q := ty_of (diagonal_compared_seeded_hom W X B p a b h k q e0 r0).
Local Definition compared_over q e :=
  diagonal_compared_over B p (diagonal_compared_seeded_hom W X B p a b h k q e0 r0)
    (diagonal_compared_seeded_base W X B p a b h k q e0 r0) e.
Local Definition normalized_pair q c constraint :=
  relative_one_normalized_posted_over W X B p a b h k q e0 r0 c constraint.
Local Definition normalized_comparison q c :=
  relative_one_normalized_posted_over_type W X B p a b h k q e0 r0 c.

Local Definition actual q := relative_zero_field_transport W X B p a b z0 z q (fst initial).
Local Definition normal q := normalized_field_transport W X B p a b z0 (fst initial) z q.
Local Definition normalizes q := relative_zero_transport_normalization W X B p a b z0 (fst initial) z q.
Local Definition tail q := normalized_over_tail W X B p a b z0 (fst initial) (snd initial) z q.
Local Definition l := leg true W X B p a b z.
Local Definition r := leg false W X B p a b z.
Local Definition square := eqq W B (thenm W X B a p) (thenm W X B b p)
  (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p r).
Local Definition image t := term (post_unary_eq_comparison W X B a b l r t p).
Local Definition cube x y e := term (post_unary_cube W X B a b l r x y e p).
Local Definition base := relative_zero_base_comparison W X B p a b z.
Local Definition normalized_change left right :=
  relative_zero_right_change_path W X B p a b z0 z (fst initial) lambda posted left right.
Definition relative_one_normalized_tail_comparison_type left right :=
  eqT (eqT square (image (normal lambda)) base)
    (target_transport 1 square (image (normal lambda)) (image (normal posted)) base
      (cube (normal lambda) (normal posted) (normalized_change left right)) (tail posted)) (tail lambda).

Theorem relative_one_projected_recovery_typed Sigma Gamma c constraint :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma lambda (eqT T z0 z)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma c (compared lambda)) ->
  derivable Sigma (j_tm Gamma constraint (compared_over lambda c)) ->
  exists left right reference_first reference_base first_agreement tail_agreement base_agreement,
    derivable Sigma (j_tm Gamma chosen (eqq W X a b h k)) /\
    derivable Sigma (j_tm Gamma left (eqT (leg_type true) (leg_move true lambda) (leg_move true posted))) /\
    derivable Sigma (j_tm Gamma right (eqT (leg_type false) (leg_move false lambda) (leg_move false posted))) /\
    derivable Sigma (j_tm Gamma reference_first (compared posted)) /\
    derivable Sigma (j_tm Gamma reference_base (compared_over posted reference_first)) /\
    derivable Sigma (j_tm Gamma
      (relative_zero_right_change_path W X B p a b z0 z (fst initial) lambda posted left right)
      (eqT (field z) (normalized_field_transport W X B p a b z0 (fst initial) z lambda)
        (normalized_field_transport W X B p a b z0 (fst initial) z posted))) /\
    derivable Sigma (j_tm Gamma first_agreement
      (relative_zero_right_change_comparison_type W X B p a b z0 z (fst initial) (fst terminal)
        lambda posted c reference_first left right)) /\
    derivable Sigma (j_tm Gamma (normalized_pair lambda c constraint) (normalized_comparison lambda c)) /\
    derivable Sigma (j_tm Gamma (normalized_pair posted reference_first reference_base) (normalized_comparison posted reference_first)) /\
    derivable Sigma (j_tm Gamma tail_agreement (relative_one_normalized_tail_comparison_type left right)) /\
    derivable Sigma (j_tm Gamma base_agreement
      (relative_one_base_cube_comparison_type W X B p a b z0 z lambda posted left right)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type e0_type r0_type c_type constraint_type.
  pose proof (diagonal_projected_comparison_typed true W X B p a b h k Sigma Gamma lambda
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type) as chosen_type.
  pose proof (diagonal_projected_comparison_posting_typed true W X B p a b h k lambda Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type) as left_type.
  destruct (relative_one_posted_square_inhabited W X B p a b h k chosen e0 r0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type k_type chosen_type e0_type r0_type)
    as [e_ref [r_ref [e_type r_type]]].
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type h_type d_type) as z0_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D_type a_type b_type k_type d_type) as z_type.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D a b h k chosen d
    checked W_type X_type D_type d_type a_type b_type h_type k_type chosen_type) as posted_type.
  cbn zeta in posted_type. rewrite post_unary_eq_comparison_type in posted_type.
  destruct (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b h e0 r0
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type) as [initial_first initial_second].
  destruct (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b k e0 r0
    checked W_type X_type B_type p_type a_type b_type k_type e0_type r0_type) as [terminal_first terminal_second].
  destruct (relative_zero_recovers_right_typed W X B p a b z0 z (fst initial) (fst terminal) lambda posted c e_ref
    (diagonal_projected_comparison_posting true W X B p a b h k lambda) Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type z_type initial_first terminal_first
    lambda_type posted_type c_type e_type left_type) as [right_type [first_path_type [first_agreement first_agreement_type]]].
  pose proof (relative_one_normalized_posted_over_typed W X B p a b h k lambda e0 r0 Sigma Gamma c constraint
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type e0_type r0_type c_type constraint_type)
    as original_comparison.
  pose proof (relative_one_normalized_posted_over_typed W X B p a b h k posted e0 r0 Sigma Gamma e_ref r_ref
    checked W_type X_type B_type p_type a_type b_type h_type k_type posted_type e0_type r0_type e_type r_type)
    as reconstructed_comparison.
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type) as [l_type [r_type' base_type]].
  assert (actual_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (actual q) (field z))).
  { intros. now apply relative_zero_field_transport_typed. }
  assert (normal_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (normal q) (field z))).
  { intros. now apply normalized_field_transport_typed. }
  assert (normalizes_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (normalizes q) (eqT (field z) (actual q) (normal q)))).
  { intros. now apply relative_zero_transport_normalization_typed. }
  assert (tail_typed : forall q, derivable Sigma (j_tm Gamma q (eqT T z0 z)) ->
    derivable Sigma (j_tm Gamma (tail q) (eqT square (image (normal q)) base))).
  { intros q q_type.
    pose proof (Logic.proj1 (normalized_over_components_typed W X B p a b z0 (fst initial) (snd initial) z q Sigma Gamma
      checked W_type X_type B_type p_type a_type b_type z0_type z_type q_type initial_first initial_second)) as typ.
    unfold relative_zero_over_type in typ. cbn zeta in typ.
    now rewrite post_unary_eq_comparison_type in typ. }
  assert (image_typed : forall t, derivable Sigma (j_tm Gamma t (field z)) ->
    derivable Sigma (j_tm Gamma (image t) square)).
  { intros t t_type.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l r t p
      checked W_type X_type B_type p_type a_type b_type l_type r_type' t_type) as typ.
    cbn zeta in typ. now rewrite post_unary_eq_comparison_type in typ. }
  assert (cube_typed : forall x y e, derivable Sigma (j_tm Gamma x (field z)) ->
    derivable Sigma (j_tm Gamma y (field z)) -> derivable Sigma (j_tm Gamma e (eqT (field z) x y)) ->
    derivable Sigma (j_tm Gamma (cube x y e) (eqT square (image x) (image y)))).
  { intros x y e x_type y_type e_type'.
    pose proof (post_unary_cube_typed Sigma Gamma W X B a b l r x y e p
      checked W_type X_type B_type p_type a_type b_type l_type r_type' x_type y_type e_type') as typ.
    cbn zeta in typ. now rewrite post_unary_cube_type, post_unary_eq_comparison_type in typ. }

  set (left := diagonal_projected_comparison_posting true W X B p a b h k lambda).
  set (right := relative_zero_recovers_right W X B p a b z0 z (fst initial) (fst terminal) lambda posted c e_ref left).
  set (path := normalized_change left right).
  change (derivable Sigma (j_tm Gamma path (eqT (field z) (normal lambda) (normal posted)))) in first_path_type.
  destruct (post_cube_transport_square_typed W X B p a b l r Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type l_type r_type'
    (actual lambda) (actual posted) (normal lambda) (normal posted) (fst terminal)
    (normalizes lambda) (normalizes posted) c e_ref path first_agreement
    (actual_typed _ lambda_type) (actual_typed _ posted_type) (normal_typed _ lambda_type) (normal_typed _ posted_type) terminal_first
    (normalizes_typed _ lambda_type) (normalizes_typed _ posted_type) c_type e_type first_path_type first_agreement_type)
    as [posted_square posted_square_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked base_type)) as square_type.
  assert (square_gap : derivable Sigma (j_side (s_gap Eq 1 square)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  unfold relative_zero_over_type in terminal_second. cbn zeta in terminal_second.
  rewrite post_unary_eq_comparison_type in terminal_second.
  pose proof original_comparison as orig_over.
  pose proof reconstructed_comparison as ref_over.
  unfold relative_one_normalized_posted_over_type in orig_over,ref_over.
  unfold normalized_over_transport in orig_over,ref_over.
  unfold relative_one_posted_over_transport in orig_over,ref_over.
  destruct (equality_over_comparison_cancellation_typed 1 square (image (actual lambda)) (image (actual posted))
    (image (normal lambda)) (image (normal posted)) (image (fst terminal)) base
    (cube (actual lambda) (normal lambda) (normalizes lambda)) (cube (actual posted) (normal posted) (normalizes posted))
    (cube (actual lambda) (fst terminal) c) (cube (actual posted) (fst terminal) e_ref)
    (cube (normal lambda) (normal posted) path) (snd terminal) (tail lambda) (tail posted)
    posted_square (normalized_pair lambda c constraint) (normalized_pair posted e_ref r_ref) Sigma Gamma
    checked square_type square_gap
    (image_typed _ (actual_typed _ lambda_type)) (image_typed _ (actual_typed _ posted_type))
    (image_typed _ (normal_typed _ lambda_type)) (image_typed _ (normal_typed _ posted_type))
    (image_typed _ terminal_first) base_type
    (cube_typed _ _ _ (actual_typed _ lambda_type) (normal_typed _ lambda_type) (normalizes_typed _ lambda_type))
    (cube_typed _ _ _ (actual_typed _ posted_type) (normal_typed _ posted_type) (normalizes_typed _ posted_type))
    (cube_typed _ _ _ (actual_typed _ lambda_type) terminal_first c_type)
    (cube_typed _ _ _ (actual_typed _ posted_type) terminal_first e_type)
    (cube_typed _ _ _ (normal_typed _ lambda_type) (normal_typed _ posted_type) first_path_type)
    terminal_second (tail_typed _ lambda_type) (tail_typed _ posted_type) posted_square_type
    orig_over ref_over) as [tail_agreement tail_agreement_type].
  destruct (relative_one_base_cube_comparison_typed W X B p a b z0 z (fst initial) (snd initial)
    lambda posted left right tail_agreement Sigma Gamma checked W_type X_type B_type p_type a_type b_type
    z0_type z_type lambda_type posted_type initial_first initial_second left_type right_type first_path_type
    tail_agreement_type) as [base_agreement base_agreement_type].
  eexists left,right,e_ref,r_ref,first_agreement,tail_agreement,base_agreement.
  exact (conj chosen_type (conj left_type (conj right_type (conj e_type (conj r_type
    (conj first_path_type (conj first_agreement_type (conj original_comparison
      (conj reconstructed_comparison (conj tail_agreement_type base_agreement_type)))))))))).
Qed.
End Recover.
