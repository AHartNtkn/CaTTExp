(* Recover the raw cone square after moving both projection paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommonStartPostedRecovery CommonStartSquareFactorization CubeComposition
  DiagonalIdentityComparison DiagonalPathComparison DiagonalRestrictedLegs DiagonalRetractionPasting
  ContractionReflexivityTyping PullbackFormation PostUnaryEqComparison Presupposition ProductProjectionTyping
  RelativeZeroBaseComparison RelativeZeroReverseSquare ResultTypeFormation
  CommonStartSquareDenormalization DiagonalRawSquareReassembly DiagonalRawSquareTransport
  DiagonalReadbackConeMacro RelativeZeroPostedSquareRebase SphereBridgeTyping.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition sent := RelativeZeroReverseSquare.sent.
Local Definition chain := PullbackConeComparison.square_chain.
Module C := RelativeZeroBaseComparison.

Section Rebase.
Context (W X B p a b : tm).
Local Definition D := C.D X B p.
Local Definition d := C.d X B p.
Local Definition U := C.U W X B p a.
Local Definition V := C.V W X B p a.
Local Definition A := C.A W X B p a.
Local Definition Z := C.C W X B p b.
Local Definition left_base := C.left_base W X B p a b.
Local Definition right_base := C.right_base W X B p a b.
Local Definition left_origin := C.left_origin W X B p a b.
Local Definition right_origin := C.right_origin W X B p a b.
Local Definition left_natural := C.left_natural W X B p a b.
Local Definition right_natural := C.right_natural W X B p a b.
Local Definition left_path := relative_zero_first_path W X B p a b.
Local Definition right_path := relative_zero_second_path W X B p a b.
Local Definition normalized := relative_zero_base_comparison W X B p a b.
Local Definition core := C.base_comparison W X B p a b.
Local Definition lu := C.u W X B p a.
Local Definition ru := C.w W X B p a.
Local Definition la := C.la W X B p a.
Local Definition ra := C.ra W X B p a.
Local Definition lb := C.lb W X B p a b.
Local Definition rb := C.rb W X B p a b.
Local Definition Lu := C.Ua W X B p a.
Local Definition Ru := C.Wa W X B p a.
Local Definition Lb := C.Ub W X B p a b.
Local Definition Rb := C.Wb W X B p a b.

Local Ltac endpoints checked h lhs rhs :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked h))) as [lhs rhs].
Local Ltac type_of checked h H :=
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked h)) as H.
Local Opaque postc glue thenm pull_sg diagonal_restricted_first diagonal_restricted_second common_start.
Theorem relative_zero_raw_square_reassembled Sigma Gamma k z beta other square :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma k (eqm W D (thenm W X D a d) (thenm W X D b d))) ->
  derivable Sigma (j_tm Gamma z (eqm W D (thenm W X D a d) (thenm W X D b d))) ->
  derivable Sigma (j_tm Gamma beta (eqq W X a b (left_path k) (left_path z))) ->
  derivable Sigma (j_tm Gamma other (eqq W X a b (right_path k) (right_path z))) ->
  derivable Sigma (j_tm Gamma square (eqT (eqq W B A Z (left_origin k) (right_origin z))
    (chain W B A Z (left_origin k) (right_origin k) (right_origin z) (normalized k)
      (sent W X B p a b (right_path k) (right_path z) other))
    (chain W B A Z (left_origin k) (left_origin z) (right_origin z)
      (sent W X B p a b (left_path k) (left_path z) beta) (normalized z)))) ->
  let f := C.x W X B p a in
  let hk := diagonal_restricted_legs_commute X B p W b f k in
  let hz := diagonal_restricted_legs_commute X B p W b f z in
  exists L R agreement,
  derivable Sigma (j_tm Gamma L (eqq W X lu b (lb k) (lb z))) /\
  derivable Sigma (j_tm Gamma R (eqq W X ru b (rb k) (rb z))) /\
  derivable Sigma (j_tm Gamma agreement
    (eqT (DiagonalReadbackConeMacro.H W X B p b f (lb z) (rb z))
      (diagonal_raw_square_left W X B p b f (lb k) (lb z) (rb z)
        (diagonal_raw_square_right W X B p b f (lb k) (rb k) (rb z) hk R) L) hz)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type k_type z_type beta_type other_type square_type f hk hz.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold (C.D X B p) in D_type. fold (C.D X B p) in d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as x_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type x_type) as refl_type.
  destruct (diagonal_restricted_legs_typed _ _ _ _ _ _ _ _ _
    checked X_type B_type p_type W_type a_type x_type refl_type) as [la_type [ra_type commute_a]].
  destruct (diagonal_restricted_legs_typed _ _ _ _ _ _ _ _ _
    checked X_type B_type p_type W_type b_type x_type k_type) as [lk_type [rk_type commute_k]].
  destruct (diagonal_restricted_legs_typed _ _ _ _ _ _ _ _ _
    checked X_type B_type p_type W_type b_type x_type z_type) as [lz_type [rz_type commute_z]].
  endpoints checked la_type lu_type la_end.
  endpoints checked ra_type ru_type ra_end.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as A_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as Z_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type lu_type p_type) as U_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type ru_type p_type) as V_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    lu_type a_type la_type p_type) as La_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    ru_type a_type ra_type p_type) as Ra_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    lu_type b_type lk_type p_type) as Lk_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    ru_type b_type rk_type p_type) as Rk_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    lu_type b_type lz_type p_type) as Lz_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    ru_type b_type rz_type p_type) as Rz_type.
  pose proof (path_chain_right_unit_typed _ _ _ _ _ _ _ W_type B_type U_type A_type La_type) as unit_a.
  pose proof (path_chain_right_unit_typed _ _ _ _ _ _ _ W_type B_type U_type Z_type Lk_type) as unit_k.
  pose proof (path_chain_right_unit_typed _ _ _ _ _ _ _ W_type B_type U_type Z_type Lz_type) as unit_z.
  endpoints checked commute_a unit_left_a route_a.
  endpoints checked commute_k unit_left_k route_k.
  endpoints checked commute_z unit_left_z route_z.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type A_type La_type unit_left_a route_a unit_a commute_a) as normalized_a.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type Z_type Lk_type unit_left_k route_k unit_k commute_k) as normalized_k.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type Z_type Lz_type unit_left_z route_z unit_z commute_z) as normalized_z.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type)
    as q0_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type B_type p_type p_type) as [q1_type square_restriction_type].
  pose proof (PullbackSquareProjectionRestriction.restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type D_type X_type X_type B_type x_type q0_type q1_type p_type p_type square_restriction_type) as S_type.
  destruct (relative_zero_posted_square_rebase W X B p a b Sigma Gamma k z beta other square checked
    W_type X_type B_type p_type a_type b_type k_type z_type beta_type other_type square_type)
    as (L & R & bridge & L_type & R_type & bridge_type).
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type lu_type b_type lk_type lz_type L_type) as posted_left.
  pose proof (post_unary_eq_comparison_typed _ _ _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type p_type ru_type b_type rk_type rz_type R_type) as posted_right.
  cbv zeta in posted_left, posted_right. rewrite !post_unary_eq_comparison_type in posted_left, posted_right.
  destruct (common_start_square_denormalize _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    checked W_type B_type U_type V_type A_type Z_type S_type La_type Ra_type Lk_type Rk_type Lz_type Rz_type
    normalized_a normalized_k normalized_z posted_left posted_right bridge_type) as [raw raw_type].
  pose proof (CommonStartCancellation.prefix_comparison_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type V_type Z_type S_type Rk_type Rz_type posted_right) as right_change.
  destruct (diagonal_raw_square_reassemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type B_type U_type Z_type Lk_type unit_left_k route_k route_z Lz_type unit_left_z
    unit_k commute_k right_change posted_left unit_z commute_z raw_type) as [assembled assembled_type].
  exists L, R, assembled. exact (conj L_type (conj R_type assembled_type)).
Qed.
End Rebase.
