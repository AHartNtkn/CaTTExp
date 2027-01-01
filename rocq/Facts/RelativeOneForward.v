(* A raw section at relative level one supplies the projected pair. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DiagonalComparedFields DiagonalRetractionPasting
  PostUnaryEqComparison ProductProjectionTyping PullbackFormation RelativeOnePairTransport
  RelativeOneProjectedType RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroOverTransport.

Local Opaque thenm postc glue pull_sg cone_beta.

Theorem relative_one_raw_to_fields Sigma Gamma X B p s equations :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma s (fst (trunc_over 3 X B p))) ->
  Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 3 X B p) s) ->
  exists e r, derivable Sigma (j_tm Gamma e (relative_one_projected_type X B p)) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p
      (relative_one_projected_hom X B p) (relative_one_projected_base X B p) e)).
Proof.
  intros checked X_type B_type p_type s_type equations_type.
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
  change (derivable Sigma (j_tm Gamma s (fst (trunc_over 2 X D1 d1)))) in s_type.
  change (Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations
    (snd (trunc_over 2 X D1 d1) s)) in equations_type.
  destruct (relative_zero_raw_to_fields Sigma Gamma X D1 d1 s equations
    checked X_type D1_type d1_type s_type equations_type) as [m [comparison [m_type comparison_type]]].
  change (derivable Sigma (j_tm Gamma m (eqq W X a b h k))) in m_type.
  set (posted := term (post_unary_eq_comparison W X D1 a b h k m d1)).
  set (S := eqq W D1 (thenm W X D1 a d1) (thenm W X D1 b d1)
    (DiagonalRetractionPasting.post W X D1 a b d1 h) (DiagonalRetractionPasting.post W X D1 a b d1 k)).
  unfold relative_zero_over_type in comparison_type. cbn zeta in comparison_type.
  rewrite post_unary_eq_comparison_type in comparison_type.
  change (derivable Sigma (j_tm Gamma comparison (eqT S posted lambda))) in comparison_type.
  pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D1 a b h k m d1
    checked W_type X_type D1_type d1_type a_type b_type h_type k_type m_type) as posted_type.
  cbn zeta in posted_type. rewrite post_unary_eq_comparison_type in posted_type.
  change (derivable Sigma (j_tm Gamma posted S)) in posted_type.
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma
    checked W_type X_type B_type p_type a_type) as seed.
  unfold relative_one_projected_type, relative_one_projected_hom, relative_one_projected_base.
  unfold diagonal_compared_hom, diagonal_compared_base.
  set (seed_pair := carrier_fields_base W X B p a).
  change (exists e r,
    derivable Sigma (j_tm Gamma e (ty_of (diagonal_compared_seeded_hom W X B p a b h k lambda
      (fst seed_pair) (snd seed_pair)))) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p
      (diagonal_compared_seeded_hom W X B p a b h k lambda (fst seed_pair) (snd seed_pair))
      (diagonal_compared_seeded_base W X B p a b h k lambda (fst seed_pair) (snd seed_pair)) e))).
  unfold seed_pair.
  destruct (carrier_fields_base W X B p a) as [e0 r0] eqn:seed_eq.
  destruct seed as [e0_type r0_type].
  destruct (relative_one_posted_square_inhabited W X B p a b h k m e0 r0 Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type h_type k_type m_type e0_type r0_type)
    as [e [r [e_type r_type]]].
  pose proof (relative_one_pair_transport_typed true W X B p a b h k posted lambda e0 r0 Sigma Gamma
    comparison e r checked W_type X_type B_type p_type a_type b_type h_type k_type posted_type lambda_type
    comparison_type e0_type r0_type e_type r_type) as result.
  cbn zeta in result.
  match type of result with
  | (let '(_,_) := ?pair in _) => destruct pair as [f t] in result
  end.
  exists f, t. exact result.
Qed.
