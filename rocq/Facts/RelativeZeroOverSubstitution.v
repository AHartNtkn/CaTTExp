(* Literal substitution for the base comparison in the level-zero fields. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommonStartReflexiveComparison ConeSubstitution
  DiagonalCommutationSubstitution DiagonalPathComparison DiagonalPathSubstitution NamedTermSubstitution
  PasteSubstitution PullbackFormation RelativeZeroBaseComparison RelativeZeroFieldTransport
  SourceSubstitution.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Lemma relative_zero_base_comparison_substitution rho W X B p a b z :
  sub rho (relative_zero_base_comparison W X B p a b z) =
  relative_zero_base_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho z).
Proof.
  unfold relative_zero_base_comparison.
  rewrite !CommonStartReflexiveComparison.sub_square_chain.
  unfold RelativeZeroBaseComparison.base_comparison.
  rewrite CommonStartReflexiveComparison.sub_reverse_comparison.
  unfold common_start_comparison.
  rewrite subst_gencoh. cbn [sub_args map].
  cbv [RelativeZeroBaseComparison.eq_a RelativeZeroBaseComparison.eq_b].
  rewrite !DiagonalRestrictionSubstitution.sub_square_chain.
  unfold RelativeZeroBaseComparison.unit, path_chain_right_unit.
  rewrite !subst_gencoh. cbn [sub_args map].
  unfold RelativeZeroBaseComparison.left_natural, RelativeZeroBaseComparison.right_natural.
  rewrite !CommonStartReflexiveComparison.sub_posted_common_start.
  cbv [RelativeZeroBaseComparison.left_origin RelativeZeroBaseComparison.right_origin
    RelativeZeroBaseComparison.post DiagonalRetractionPasting.post].
  rewrite !DiagonalPathSubstitution.post_equation_substitution.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z true) as first.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a b z false) as second.
  cbv iota in first, second. rewrite first, second.
  cbv [RelativeZeroBaseComparison.left_base RelativeZeroBaseComparison.right_base].
  rewrite !CommonStartReflexiveComparison.sub_common_start.
  cbv [RelativeZeroBaseComparison.Ua RelativeZeroBaseComparison.Ub RelativeZeroBaseComparison.Wa
    RelativeZeroBaseComparison.Wb RelativeZeroBaseComparison.post DiagonalRetractionPasting.post
    RelativeZeroBaseComparison.chain].
  rewrite !DiagonalPathSubstitution.post_equation_substitution, !DiagonalCommutationSubstitution.sub_chain.
  cbv [RelativeZeroBaseComparison.la RelativeZeroBaseComparison.lb RelativeZeroBaseComparison.ra
    RelativeZeroBaseComparison.rb RelativeZeroBaseComparison.S].
  rewrite !diagonal_restricted_first_substitution, !diagonal_restricted_second_substitution,
    !diagonal_restricted_legs_commute_substitution, !cone_square_path_substitution.
  cbv [RelativeZeroBaseComparison.A RelativeZeroBaseComparison.C RelativeZeroBaseComparison.U
    RelativeZeroBaseComparison.V RelativeZeroBaseComparison.on_base RelativeZeroBaseComparison.u
    RelativeZeroBaseComparison.w RelativeZeroBaseComparison.reflx RelativeZeroBaseComparison.x
    RelativeZeroBaseComparison.q0 RelativeZeroBaseComparison.q1 RelativeZeroBaseComparison.d
    RelativeZeroBaseComparison.D RelativeZeroBaseComparison.P].
  rewrite !subst_reflT, !subst_thenm, !diagonal_substitution.
  change (sub_ty rho (mapT W (gen (pull_sg X X B p p) 0)))
    with (mapT (sub rho W) (sub rho (gen (pull_sg X X B p p) 0))).
  change (sub_ty rho (mapT W (thenm W X B a p)))
    with (mapT (sub rho W) (sub rho (thenm W X B a p))).
  change (sub_ty rho (mapT W (thenm W X B b p)))
    with (mapT (sub rho W) (sub rho (thenm W X B b p))).
  rewrite !DiagonalPathSubstitution.post_equation_substitution.
  rewrite !diagonal_restricted_first_substitution, !diagonal_restricted_second_substitution, !subst_reflT.
  change (sub_ty rho (mapT W (gen (pull_sg X X B p p) 0)))
    with (mapT (sub rho W) (sub rho (gen (pull_sg X X B p p) 0))).
  change (sub_ty rho (mapT W B)) with (mapT (sub rho W) (sub rho B)).
  rewrite !subst_thenm, !diagonal_substitution, !subst_pull_part. reflexivity.
Qed.
