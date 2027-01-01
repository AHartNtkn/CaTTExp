(* Read the base field as comparison of dependent lower witnesses. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalComparedFields DiagonalRetractionPasting EqualityDifferenceReadback
  EqualityPathTransport NativeCubeDependentTransport PostUnaryCube PostUnaryEqComparison ProductProjectionTyping
  PullbackFormation RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroNativeCenter RelativeZeroNormalizedOverTransport RelativeZeroOverTransport ResultTypeFormation SphereBridgeTyping UnaryPostWhiskSyntax.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Readback.
Context (W X B p a b h k lambda e0 r0 : tm).
Local Definition Z := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition q := DiagonalRetractionPasting.post W X Z a b d.
Local Definition z := q k.
Local Definition z0 := q h.
Local Definition center := DiagonalRetractionPasting.post W X Z a a d (reflT (mapT W X) a).
Local Definition initial := relative_zero_seeded_fields W X B p a b h e0 r0.
Local Definition transported :=
  relative_zero_native_transported_fields W X B p a b z0 z lambda (fst initial) (snd initial).
Local Definition terminal := relative_zero_seeded_fields W X B p a b k e0 r0.
Local Definition e := fst transported.
Local Definition f := fst terminal.
Local Definition r := snd transported.
Local Definition s := snd terminal.
Local Definition l := relative_zero_first_path W X B p a b z.
Local Definition u := relative_zero_second_path W X B p a b z.
Local Definition C := relative_zero_field_type W X B p a b z.
Local Definition R t := relative_zero_over_type W X B p a b z t.
Local Definition K := eqq W B (thenm W X B a p) (thenm W X B b p)
  (DiagonalRetractionPasting.post W X B a b p l) (DiagonalRetractionPasting.post W X B a b p u).
Local Definition image t := term (post_unary_eq_comparison W X B a b l u t p).
Local Definition base := relative_zero_base_comparison W X B p a b z.
Local Definition posted c := term (post_unary_cube W X B a b l u e f c p).
Local Definition target := eqT K (image e) base.
Local Definition H := diagonal_compared_seeded_hom W X B p a b h k lambda e0 r0.
Local Definition base_constraint := diagonal_compared_seeded_base W X B p a b h k lambda e0 r0.

Definition relative_one_pair_readback c constraint :=
  equality_path_rebase true 1 target
    (native_cube_over_transport W X B p a b z f s e c)
    (native_cube_base_transport W X B p a b z f s e c) r
    (native_cube_transport_comparison W X B p a b z f s e c)
    (transport_from_difference 1 K (image e) (image f) base r s (posted c) constraint).

Theorem relative_one_pair_readback_typed Sigma Gamma c constraint :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma lambda (eqq W Z (thenm W X Z a d) (thenm W X Z b d) z0 z)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma c (ty_of H)) ->
  derivable Sigma (j_tm Gamma constraint (diagonal_compared_over B p H base_constraint c)) ->
  derivable Sigma (j_tm Gamma (relative_one_pair_readback c constraint)
    (eqT (R e) (native_cube_over_transport W X B p a b z f s e c) r)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type e0_type r0_type c_type constraint_type.
  assert (Z_type : derivable Sigma (j_tm Gamma Z star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type).
  assert (d_type : derivable Sigma (j_tm Gamma d (mapT X Z)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type Z_type
    a_type b_type h_type d_type) as z0_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type Z_type
    a_type b_type k_type d_type) as z_type.
  pose proof (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b h e0 r0
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type) as initial_type.
  fold initial in initial_type.
  assert (initial_types :
    derivable Sigma (j_tm Gamma (fst initial) (relative_zero_field_type W X B p a b z0)) /\
    derivable Sigma (j_tm Gamma (snd initial) (relative_zero_over_type W X B p a b z0 (fst initial)))).
  { destruct initial. exact initial_type. }
  destruct initial_types as [initial_first initial_second].
  pose proof (relative_zero_native_transported_fields_typed Sigma Gamma W X B p a b z0 z lambda (fst initial) (snd initial)
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type initial_first initial_second) as source.
  fold transported in source.
  assert (source_types : derivable Sigma (j_tm Gamma e C) /\ derivable Sigma (j_tm Gamma r (R e))).
  { unfold e,r,R. destruct transported. exact source. }
  pose proof (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b k e0 r0
    checked W_type X_type B_type p_type a_type b_type k_type e0_type r0_type) as dest.
  fold terminal in dest.
  assert (dest_types : derivable Sigma (j_tm Gamma f C) /\ derivable Sigma (j_tm Gamma s (R f))).
  { unfold f,s,R. destruct terminal. exact dest. }
  destruct source_types as [e_type r_type], dest_types as [f_type s_type].
  change (derivable Sigma (j_tm Gamma c (eqT C e f))) in c_type.
  pose proof (native_cube_transport_comparison_typed W X B p a b z f s Sigma Gamma e c
    checked W_type X_type B_type p_type a_type b_type z_type f_type e_type c_type s_type) as native_agreement.
  rewrite native_cube_transport_type_expansion in native_agreement.
  change (derivable Sigma (j_tm Gamma (native_cube_transport_comparison W X B p a b z f s e c)
    (eqT target (native_cube_over_transport W X B p a b z f s e c)
      (native_cube_base_transport W X B p a b z f s e c)))) in native_agreement.
  destruct (relative_zero_base_comparison_typed W X B p a b z Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z_type) as [l_type [u_type base_type]].
  assert (on_K : forall term, derivable Sigma (j_tm Gamma term C) ->
    derivable Sigma (j_tm Gamma (image term) K)).
  { intros t t_type.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X B a b l u t p
      checked W_type X_type B_type p_type a_type b_type l_type u_type t_type) as on_base.
    cbn zeta in on_base. rewrite post_unary_eq_comparison_type in on_base. exact on_base. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (on_K e e_type))) as K_type.
  assert (K_gap : derivable Sigma (j_side (s_gap Eq 1 K)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (post_unary_cube_typed Sigma Gamma W X B a b l u e f c p
    checked W_type X_type B_type p_type a_type b_type l_type u_type e_type f_type c_type) as posted_type.
  cbn zeta in posted_type. rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted_type.
  change (derivable Sigma (j_tm Gamma (posted c) (cell Eq 1 K (image e) (image f)))) in posted_type.
  assert (constraint_aligned : derivable Sigma (j_tm Gamma constraint
    (eqT (cell Eq 1 K (image e) (image f)) (posted c)
      (equality_path_rebase false 1 K (image e) base (image f) r s)))).
  { unfold diagonal_compared_over in constraint_type.
    rewrite <- (unary_post_whisk_hom H c B p ltac:(discriminate)) in constraint_type.
    change (derivable Sigma (j_tm Gamma constraint
      (eqT (ty_of (hom_of (post_unary_cube W X B a b l u e f c p))) (posted c) base_constraint)))
      in constraint_type.
    rewrite post_unary_cube_type, post_unary_eq_comparison_type in constraint_type.
    exact constraint_type. }
  unfold R, relative_zero_over_type in r_type,s_type. cbn zeta in r_type,s_type.
  rewrite post_unary_eq_comparison_type in r_type,s_type.
  change (derivable Sigma (j_tm Gamma r target)) in r_type.
  change (derivable Sigma (j_tm Gamma s (cell Eq 1 K (image f) base))) in s_type.
  assert (mid : derivable Sigma (j_tm Gamma (native_cube_base_transport W X B p a b z f s e c) target)).
  { exact (target_transport_typed Sigma Gamma 1 K (image e) (image f) base (posted c) s
      checked K_type K_gap (on_K e e_type) (on_K f f_type) base_type posted_type s_type). }
  pose proof (transport_from_difference_typed 1 K (image e) (image f) base r s Sigma Gamma (posted c) constraint
    checked K_type K_gap (on_K e e_type) (on_K f f_type) base_type r_type s_type posted_type constraint_aligned) as last.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)) as target_type.
  assert (target_gap : derivable Sigma (j_side (s_gap Eq 1 target)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked native_agreement))) as [first _].
  assert (target_eq : R e = target).
  { unfold R, relative_zero_over_type. cbn zeta.
    rewrite post_unary_eq_comparison_type. reflexivity. }
  assert (shape : forall x y, eqT target x y = cell Eq 1 target x y) by reflexivity.
  rewrite target_eq. rewrite shape in native_agreement |- *.
  exact (equality_path_rebase_typed Sigma Gamma true 1 target _ _ _ _ _
    checked target_type target_gap first mid r_type native_agreement last).
Qed.
Local Definition normalized_second :=
  normalized_over_transport W X B p a b z0 (fst initial) (snd initial) z lambda.
Local Definition normalizes_second :=
  normalized_over_transport_agrees W X B p a b z0 (fst initial) (snd initial) z lambda.
Definition relative_one_normalized_pair c constraint :=
  equality_path_rebase false 1 (R e)
    (native_cube_over_transport W X B p a b z f s e c) r normalized_second
    (relative_one_pair_readback c constraint) normalizes_second.

Definition relative_one_normalized_comparison_type c :=
  eqT (R e) (native_cube_over_transport W X B p a b z f s e c) normalized_second.

Theorem relative_one_normalized_pair_typed Sigma Gamma c constraint :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma lambda (eqq W Z (thenm W X Z a d) (thenm W X Z b d) z0 z)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma c (ty_of H)) ->
  derivable Sigma (j_tm Gamma constraint (diagonal_compared_over B p H base_constraint c)) ->
  derivable Sigma (j_tm Gamma (relative_one_normalized_pair c constraint) (relative_one_normalized_comparison_type c)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type e0_type r0_type c_type constraint_type.
  assert (Z_type : derivable Sigma (j_tm Gamma Z star))
    by exact (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type).
  assert (d_type : derivable Sigma (j_tm Gamma d (mapT X Z)))
    by exact (diagonal_typed _ _ _ _ _ checked X_type B_type p_type).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type Z_type
    a_type b_type h_type d_type) as z0_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type Z_type
    a_type b_type k_type d_type) as z_type.
  pose proof (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b h e0 r0
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type) as initial_type.
  fold initial in initial_type.
  assert (initial_types :
    derivable Sigma (j_tm Gamma (fst initial) (relative_zero_field_type W X B p a b z0)) /\
    derivable Sigma (j_tm Gamma (snd initial) (relative_zero_over_type W X B p a b z0 (fst initial)))).
  { destruct initial. exact initial_type. }
  destruct initial_types as [initial_first initial_second].
  pose proof (relative_zero_native_transported_fields_typed Sigma Gamma W X B p a b z0 z lambda (fst initial) (snd initial)
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type initial_first initial_second) as from_transport.
  fold transported in from_transport.
  assert (source_types : derivable Sigma (j_tm Gamma e C) /\ derivable Sigma (j_tm Gamma r (R e))).
  { unfold e,r,R. destruct transported. exact from_transport. }
  pose proof (relative_zero_seeded_fields_typed W X B p a Sigma Gamma b k e0 r0
    checked W_type X_type B_type p_type a_type b_type k_type e0_type r0_type) as dest.
  fold terminal in dest.
  assert (dest_types : derivable Sigma (j_tm Gamma f C) /\ derivable Sigma (j_tm Gamma s (R f))).
  { unfold f,s,R. destruct terminal. exact dest. }
  destruct source_types as [e_type r_type], dest_types as [f_type s_type].
  change (derivable Sigma (j_tm Gamma c (eqT C e f))) in c_type.
  pose proof (relative_one_pair_readback_typed Sigma Gamma c constraint
    checked W_type X_type B_type p_type a_type b_type h_type k_type lambda_type e0_type r0_type c_type constraint_type)
    as readback.
  pose proof (normalized_over_transport_agrees_typed W X B p a b z0 (fst initial) (snd initial)
    Sigma Gamma z lambda checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type initial_first initial_second)
    as normalizes.
  pose proof (normalized_over_transport_typed W X B p a b z0 (fst initial) (snd initial) z lambda Sigma Gamma
    checked W_type X_type B_type p_type a_type b_type z0_type z_type lambda_type initial_first initial_second)
    as normal_type.
  assert (R_type : derivable Sigma (j_ty Gamma (R e)))
    by exact (Logic.proj2 (term_presupposition _ _ _ _ checked r_type)).
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 (R e))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall x y, eqT (R e) x y = cell Eq 1 (R e) x y) by reflexivity.
  unfold relative_one_normalized_comparison_type. rewrite shape.
  unfold relative_one_normalized_pair.
  apply equality_path_rebase_typed.
  - exact checked.
  - exact R_type.
  - exact gap.
  - exact (Logic.proj1 (Presupposition.typed_cell_endpoints _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked readback)))).
  - exact r_type.
  - exact normal_type.
  - exact readback.
  - exact normalizes.
Qed.
End Readback.
