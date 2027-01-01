(* The first comparison determines both normalized projections of the posted lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalComparedFields DiagonalProjectedComparison DiagonalRetractionPasting
  PostUnaryEqComparison PullbackFormation RelativeOnePairReadback RelativeOnePairTransport RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroOverTransport RelativeZeroRightChange RelativeZeroTransportNormalization SphereBridgeTyping UnaryPostWhiskSyntax.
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
  relative_one_normalized_pair W X B p a b h k q e0 r0 c constraint.
Local Definition normalized_comparison q c :=
  relative_one_normalized_comparison_type W X B p a b h k q e0 r0 c.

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
  exists left right reference_first reference_base first_agreement,
    derivable Sigma (j_tm Gamma chosen (eqq W X a b h k)) /\
    derivable Sigma (j_tm Gamma left (eqT (leg_type true) (leg_move true lambda) (leg_move true posted))) /\
    derivable Sigma (j_tm Gamma right (eqT (leg_type false) (leg_move false lambda) (leg_move false posted))) /\
    derivable Sigma (j_tm Gamma reference_first (compared posted)) /\
    derivable Sigma (j_tm Gamma reference_base (compared_over posted reference_first)) /\
    derivable Sigma (j_tm Gamma first_agreement
      (relative_zero_right_change_comparison_type W X B p a b z0 z (fst initial) (fst terminal)
        lambda posted c reference_first left right)) /\
    derivable Sigma (j_tm Gamma (normalized_pair lambda c constraint) (normalized_comparison lambda c)) /\
    derivable Sigma (j_tm Gamma (normalized_pair posted reference_first reference_base) (normalized_comparison posted reference_first)).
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
  pose proof (Logic.proj1 (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b h e0 r0
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type)) as initial_first.
  pose proof (Logic.proj1 (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b k e0 r0
    checked W_type X_type B_type p_type a_type b_type k_type e0_type r0_type)) as terminal_first.
  destruct (relative_zero_recovers_right_typed W X B p a b z0 z (fst initial) (fst terminal) lambda posted c e_ref
    (diagonal_projected_comparison_posting true W X B p a b h k lambda) Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type z_type initial_first terminal_first
    lambda_type posted_type c_type e_type left_type) as [right_type [first_agreement first_agreement_type]].
  pose proof (relative_one_normalized_pair_typed W X B p a b h k lambda e0 r0 Sigma Gamma c constraint
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type e0_type r0_type c_type constraint_type)
    as original_comparison.
  pose proof (relative_one_normalized_pair_typed W X B p a b h k posted e0 r0 Sigma Gamma e_ref r_ref
    checked W_type X_type B_type p_type a_type b_type h_type k_type posted_type e0_type r0_type e_type r_type)
    as reconstructed_comparison.
  eexists _,_,e_ref,r_ref,first_agreement.
  exact (conj chosen_type (conj left_type (conj right_type (conj e_type (conj r_type
    (conj first_agreement_type (conj original_comparison reconstructed_comparison))))))).
Qed.
End Recover.
