(* The original-base level-one fields supply the raw relative truncation witnesses. *)
From Stdlib Require Import List.
Import ListNotations.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DiagonalComparedFields DiagonalProjectedComparison DiagonalRetractionPasting
  EqualityPathTransport PostUnaryEqComparison Presupposition ProductProjectionTyping PullbackFormation
  RelativeOneObservationReflection RelativeOneProjectedRecovery RelativeOneProjectedType RelativeTruncation
  RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroInnerTransport RelativeZeroOverTransport RelativeZeroSignatureArguments
  RelativeZeroSignature RelativeZeroSignatureReverse ResultTypeFormation SphereBridgeTyping.
Local Opaque thenm postc glue pull_sg cone_beta.

Theorem relative_one_fields_to_raw Sigma Gamma X B p e r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma e (relative_one_projected_type X B p)) ->
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B p
    (relative_one_projected_hom X B p) (relative_one_projected_base X B p) e)) ->
  exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 3 X B p))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 3 X B p) s).
Proof.
  intros checked X_type B_type p_type e_type r_type.
  set (D1 := pull X X B p p).
  set (d1 := diagonal X B p).
  set (D2 := pull X X D1 d1 d1).
  set (d2 := diagonal X D1 d1).
  set (P := pull_sg X X D2 d2 d2).
  set (W := gen P 0).
  set (a := gen P 1).
  set (b := gen P 2).
  set (z := gen P 3).
  set (h := relative_zero_first_path W X D1 d1 a b z).
  set (k := relative_zero_second_path W X D1 d1 a b z).
  set (lambda := relative_zero_base_comparison W X D1 d1 a b z).
  assert (D1_type : derivable Sigma (j_tm Gamma D1 star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type).
  assert (d1_type : derivable Sigma (j_tm Gamma d1 (mapT X D1)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type).
  assert (D2_type : derivable Sigma (j_tm Gamma D2 star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type D1_type d1_type d1_type).
  assert (d2_type : derivable Sigma (j_tm Gamma d2 (mapT X D2)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type D1_type d1_type).
  assert (W_type : derivable Sigma (j_tm Gamma W star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type D2_type d2_type d2_type).
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type D2_type d2_type d2_type) as a_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type D2_type d2_type d2_type) as [b_type z_type].
  destruct (relative_zero_base_comparison_typed W X D1 d1 a b z Sigma Gamma
    checked W_type X_type D1_type d1_type a_type b_type z_type) as [h_type [k_type lambda_type]].
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma
    checked W_type X_type B_type p_type a_type) as seed.
  unfold relative_one_projected_type,relative_one_projected_hom,relative_one_projected_base,
    diagonal_compared_hom,diagonal_compared_base in e_type,r_type.
  change (derivable Sigma (j_tm Gamma e
    (ty_of (diagonal_compared_seeded_hom W X B p a b h k lambda
      (fst (carrier_fields_base W X B p a)) (snd (carrier_fields_base W X B p a)))))) in e_type.
  change (derivable Sigma (j_tm Gamma r (diagonal_compared_over B p
    (diagonal_compared_seeded_hom W X B p a b h k lambda
      (fst (carrier_fields_base W X B p a)) (snd (carrier_fields_base W X B p a)))
    (diagonal_compared_seeded_base W X B p a b h k lambda
      (fst (carrier_fields_base W X B p a)) (snd (carrier_fields_base W X B p a))) e))) in r_type.
  destruct (carrier_fields_base W X B p a) as [e0 r0].
  destruct seed as [e0_type r0_type].
  cbn [fst snd] in e_type,r_type,e0_type,r0_type.
  destruct (relative_one_projected_recovery_typed W X B p a b h k lambda e0 r0 Sigma Gamma e r
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type e0_type r0_type e_type r_type)
    as (lc & rc & reference_first & reference_base & first_agreement & tail_agreement & base_agreement &
      m_type & lc_type & rc_type & _ & _ & _ & _ & _ & _ & _ & agreement_type).
  set (m := diagonal_projected_comparison true W X B p a b h k lambda).
  set (mu := term (post_unary_eq_comparison W X D1 a b h k m d1)).
  set (P1 := DiagonalRetractionPasting.post W X D1 a b d1).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D1_type a_type b_type h_type d1_type)
    as h_posted.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type D1_type a_type b_type k_type d1_type)
    as k_posted.
  set (T := eqm W D1 (thenm W X D1 a d1) (thenm W X D1 b d1)).
  set (S := eqT T (P1 h) (P1 k)).
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D1 a b h k m d1 checked
    W_type X_type D1_type d1_type a_type b_type h_type k_type m_type) as mu_type.
  cbv zeta in mu_type. rewrite post_unary_eq_comparison_type in mu_type.
  change (derivable Sigma (j_tm Gamma mu S)) in mu_type.
  change (derivable Sigma (j_tm Gamma lambda S)) in lambda_type.
  change (derivable Sigma (j_tm Gamma base_agreement
    (relative_one_observation_displacement_type W X B p a b (P1 h) (P1 k) lambda mu lc rc))) in agreement_type.
  destruct (relative_one_observation_reflects W X B p a b (P1 h) (P1 k) lambda mu lc rc Sigma Gamma base_agreement
    checked W_type X_type B_type p_type a_type b_type h_posted k_posted lambda_type mu_type lc_type rc_type agreement_type)
    as [comparison comparison_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked mu_type)) as S_type.
  assert (S_gap : derivable Sigma (j_side (s_gap Eq 1 S)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT S x y = cell Eq 1 S x y).
  { intros x y. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ S_type). }
  change (derivable Sigma (j_tm Gamma comparison (eqT S lambda mu))) in comparison_type.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ S_type mu_type) as mu_refl.
  change (derivable Sigma (j_tm Gamma (reflT S mu) (eqT S mu mu))) in mu_refl.
  rewrite shape in comparison_type,mu_refl.
  set (over := equality_path_rebase false 1 S mu mu lambda (reflT S mu) comparison).
  assert (over_shape : relative_zero_over_type W X D1 d1 a b z m = cell Eq 1 S mu lambda).
  { unfold relative_zero_over_type. cbv zeta. rewrite post_unary_eq_comparison_type.
    exact (shape mu lambda). }
  assert (over_type : derivable Sigma (j_tm Gamma over (relative_zero_over_type W X D1 d1 a b z m))).
  { rewrite over_shape. exact (equality_path_rebase_typed Sigma Gamma false 1 S mu mu lambda (reflT S mu) comparison
      checked S_type S_gap mu_type mu_type lambda_type mu_refl comparison_type). }
  change (derivable Sigma (j_tm Gamma m (relative_zero_field_type W X D1 d1 a b z))) in m_type.
  assert (args : derivable Sigma (j_args Gamma [over;m;d1;X] (sg_ctx (entries (relative_zero_signature D1))))).
  { exact (relative_zero_signature_arguments Sigma Gamma X D1 d1 m over X_type d1_type m_type over_type). }
  exact (relative_zero_signature_to_raw Sigma Gamma X D1 d1 m over checked X_type D1_type d1_type args).
Qed.
