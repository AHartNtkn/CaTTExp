(* The signature fields at the reflexive path on the diagonal. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalCommutationSubstitution DiagonalPathSubstitution
  NamedTermSubstitution PasteSubstitution PostcompositionSubstitution RelativeZeroFieldTransport SourceSubstitution.
From CaTTExp.Facts Require Import CommonStartReflexiveComparison ContractionReflexivity
  CylinderEvaluationPostcomposition DiagonalIdentityComparison DiagonalPathComparison
  DiagonalRestrictedLegs DiagonalRetractionPasting PostUnaryEqComparison Presupposition
  ProductProjectionTyping PullbackConeComparison PullbackConeSquareEndpointRebase
  PullbackFormation PullbackSquareProjectionRestriction RelativeZeroBaseComparison
  ResultTypeFormation SphereBridgeTyping.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition chain := cylinder_endpoint_chain.
Local Definition square_chain := PullbackConeComparison.square_chain.

Section Reflexive.
Context (W X B p a : tm).
Local Definition P := pull_sg X X B p p.
Local Definition D := gen P 0.
Local Definition d := diagonal X B p.
Local Definition x := thenm W X D a d.
Local Definition z := reflT (mapT W D) x.
Local Definition q0 := gen P 1.
Local Definition q1 := gen P 2.
Local Definition u := thenm W D X x q0.
Local Definition w := thenm W D X x q1.
Local Definition l := diagonal_restricted_first X B p W a x z.
Local Definition r := diagonal_restricted_second X B p W a x z.
Local Definition path0 := relative_zero_first_path W X B p a a z.
Local Definition path1 := relative_zero_second_path W X B p a a z.
Local Definition lambda := relative_zero_base_comparison W X B p a a z.
Definition relative_zero_reflexive_comparison := common_start_reflexive_comparison W X u w a l r.
Local Definition on_base y := thenm W X B y p.
Local Definition A := on_base a.
Local Definition U := on_base u.
Local Definition V := on_base w.
Local Definition L := post W X B u a p l.
Local Definition R := post W X B w a p r.
Local Definition S := cone_square_path W D X X B x q0 q1 p p (gen P 3).
Local Definition commute := diagonal_restricted_legs_commute X B p W a x z.
Local Definition triangle := square_chain W B U A L
  (chain W B U A A L (reflT (mapT W B) A)) (chain W B U V A S R)
  (path_chain_right_unit W B U A L) commute.
Local Definition origin0 := post W X B a a p path0.
Local Definition origin1 := post W X B a a p path1.
Local Definition base0 := common_start W B U A A L L.
Local Definition base1 := common_start W B V A A R R.
Local Definition natur0 := posted_common_start W X B p u a a l l.
Local Definition natur1 := posted_common_start W X B p w a a r r.
Local Definition natur1_rev := reverse_path_comparison W B A A origin1 base1 natur1.
Local Definition canonical := common_start_reflexive_comparison W B U V A L R.
Local Definition actual := common_start_comparison W B U V A A S L R L R triangle triangle.
Local Definition projected := post_unary_eq_comparison W X B a a path0 path1 relative_zero_reflexive_comparison p.
Definition relative_zero_reflexive_over :=
  sandwich_comparison W B A A origin0 base0 base1 origin1 natur0 canonical natur1_rev actual (term projected)
    (projected_common_start_reflexivity W B U V A S L R triangle)
    (posted_common_start_reflexivity W X B p u w a l r).

Local Ltac cell_ends H checked ltype rtype :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked H))) as [ltype rtype].

Theorem relative_zero_reflexive_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma relative_zero_reflexive_comparison (eqq W X a a path0 path1)) /\
  derivable Sigma (j_tm Gamma relative_zero_reflexive_over
    (eqT (ty_of (hom_of projected)) (term projected) lambda)).
Proof.
  intros checked W_type X_type B_type p_type a_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D in D_type. fold D d in d_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type)
    as q0_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type B_type p_type p_type) as [q1_type square_type].
  fold D q0 in q0_type. fold D q1 in q1_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as x_type.
  fold x in x_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type x_type) as z_type.
  destruct (diagonal_restricted_legs_typed X B p W a x z Sigma Gamma
    checked X_type B_type p_type W_type a_type x_type z_type) as [l_type [r_type commute_type]].
  fold l r u w in l_type, r_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type x_type q0_type) as u_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type x_type q1_type) as w_type.
  fold u in u_type. fold w in w_type.
  pose proof (common_start_reflexive_comparison_typed _ _ _ _ _ _ _ _ _
    W_type X_type u_type w_type a_type l_type r_type) as field.
  split; [exact field|].
  pose proof (posted_common_start_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type u_type a_type a_type l_type l_type) as nat0_type.
  pose proof (posted_common_start_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type w_type a_type a_type r_type r_type) as nat1_type.
  cell_ends nat0_type checked origin0_type base0_type.
  cell_ends nat1_type checked origin1_type base1_type.
  cell_ends commute_type checked unit_type route_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type u_type p_type) as U_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type w_type p_type) as V_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as A_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    u_type a_type l_type p_type) as L_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    w_type a_type r_type p_type) as R_type.
  pose proof (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type D_type X_type X_type B_type x_type q0_type q1_type p_type p_type square_type) as S_type.
  pose proof (path_chain_right_unit_typed _ _ _ _ _ _ _ W_type B_type U_type A_type L_type) as right_unit.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type A_type L_type unit_type route_type right_unit commute_type) as triangle_type.
  pose proof (projected_common_start_reflexivity_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type V_type A_type S_type L_type R_type triangle_type) as base_match.
  cell_ends base_match checked canonical_type actual_type.
  pose proof (posted_common_start_reflexivity_typed _ _ _ _ _ _ _ _ _ _ _
    checked W_type X_type B_type p_type u_type w_type a_type l_type r_type) as post_match.
  cell_ends post_match checked posted_type _unused.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type B_type A_type A_type origin1_type base1_type nat1_type) as rev_type.
  unfold projected at 1. rewrite post_unary_eq_comparison_type.
  change (derivable Sigma (j_tm Gamma relative_zero_reflexive_over (eqT (eqq W B A A origin0 origin1)
    (term projected) lambda))).
  exact (sandwich_comparison_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type A_type A_type origin0_type base0_type base1_type origin1_type
    nat0_type canonical_type rev_type actual_type posted_type base_match post_match).
Qed.
End Reflexive.

Section Substitution.
Context (rho : nat -> tm) (W X B p a : tm).

Local Lemma subst_reflexive_map U V :
  sub_ty rho (mapT U V) = mapT (sub rho U) (sub rho V).
Proof. reflexivity. Qed.

Lemma relative_zero_reflexive_comparison_substitution :
  sub rho (relative_zero_reflexive_comparison W X B p a) =
  relative_zero_reflexive_comparison (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a).
Proof.
  unfold relative_zero_reflexive_comparison.
  rewrite CommonStartReflexiveComparison.sub_reflexive_comparison.
  unfold l, r, u, w, z, x, q0, q1, D, d, P.
  rewrite diagonal_restricted_first_substitution, diagonal_restricted_second_substitution,
    !subst_reflT, !subst_reflexive_map, !subst_thenm, !diagonal_substitution, !subst_pull_part.
  reflexivity.
Qed.

Local Lemma diagonal_position_substitution i :
  sub rho (gen (P X B p) i) = gen (P (sub rho X) (sub rho B) (sub rho p)) i.
Proof. unfold P. apply subst_pull_part. Qed.

Local Lemma reflexive_start_substitution :
  sub rho (x W X B p a) = x (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a).
Proof.
  unfold x,D,d. now rewrite subst_thenm, diagonal_position_substitution, diagonal_substitution.
Qed.

Local Lemma reflexive_path_substitution :
  sub rho (z W X B p a) = z (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a).
Proof.
  unfold z,D. now rewrite subst_reflT, subst_reflexive_map,
    diagonal_position_substitution, reflexive_start_substitution.
Qed.

Local Lemma reflexive_leg_substitution :
  sub rho (l W X B p a) = l (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) /\
  sub rho (r W X B p a) = r (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a).
Proof.
  split.
  - unfold l. now rewrite diagonal_restricted_first_substitution, reflexive_start_substitution, reflexive_path_substitution.
  - unfold r. now rewrite diagonal_restricted_second_substitution, reflexive_start_substitution, reflexive_path_substitution.
Qed.

Local Lemma reflexive_endpoint_substitution :
  sub rho (u W X B p a) = u (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) /\
  sub rho (w W X B p a) = w (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a).
Proof.
  split; unfold u,w,D,q0,q1;
    now rewrite subst_thenm, !diagonal_position_substitution, reflexive_start_substitution.
Qed.

Lemma relative_zero_reflexive_over_substitution :
  sub rho (relative_zero_reflexive_over W X B p a) =
  relative_zero_reflexive_over (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a).
Proof.
  unfold relative_zero_reflexive_over, sandwich_comparison.
  rewrite subst_gencoh. cbn [sub_args map].
  unfold natur0, natur1_rev, natur1, canonical, actual.
  unfold projected_common_start_reflexivity, posted_common_start_reflexivity,
    posted_common_start, reverse_path_comparison, common_start_reflexive_comparison,
    common_start_comparison.
  repeat (rewrite !subst_gencoh; cbn [sub_args map]).
  assert (coh_action : forall D T args, sub rho (coh D T args) = coh D T (sub_args rho args))
    by (intros; reflexivity).
  rewrite !coh_action. cbn [sub_args map].
  unfold projected.
  change (sub rho (term (post_unary_eq_comparison W X B a a (path0 W X B p a) (path1 W X B p a)
    (relative_zero_reflexive_comparison W X B p a) p))) with
    (term (sub_cel rho (post_unary_eq_comparison W X B a a (path0 W X B p a) (path1 W X B p a)
      (relative_zero_reflexive_comparison W X B p a) p))).
  rewrite post_unary_eq_comparison_substitution, relative_zero_reflexive_comparison_substitution.
  unfold origin0, origin1, base0, base1, post, DiagonalRetractionPasting.post.
  rewrite !CommonStartReflexiveComparison.sub_common_start,
    !DiagonalPathSubstitution.post_equation_substitution.
  unfold triangle.
  rewrite !CommonStartReflexiveComparison.sub_square_chain.
  unfold path_chain_right_unit.
  rewrite !subst_gencoh. cbn [sub_args map].
  unfold chain.
  rewrite !DiagonalCommutationSubstitution.sub_chain.
  unfold commute, S, L, R, A, U, V, on_base, post, DiagonalRetractionPasting.post.
  rewrite diagonal_restricted_legs_commute_substitution, !cone_square_path_substitution,
    !DiagonalPathSubstitution.post_equation_substitution.
  unfold path0,path1.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a a (z W X B p a) true) as src.
  pose proof (RelativeZeroFieldTransport.relative_zero_path_substitution rho W X B p a a (z W X B p a) false) as tgt.
  cbn iota in src,tgt. rewrite !src, !tgt.
  destruct reflexive_leg_substitution as [left right].
  destruct reflexive_endpoint_substitution as [first second].
  rewrite !left, !right, !first, !second, !reflexive_start_substitution, !reflexive_path_substitution.
  unfold q0,q1,D.
  now rewrite !diagonal_position_substitution, !subst_reflT, !subst_reflexive_map,
    !subst_thenm, !first, !second.
Qed.
End Substitution.
