(* Project a path on the diagonal to two paths of the original carrier,
   and compare their images in the original base. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ContractionReflexivity ContractionReflexivityTyping
  CylinderEvaluationPostcomposition DiagonalIdentityComparison DiagonalPathComparison DiagonalRestrictedLegs
  DiagonalRetractionPasting Presupposition ProductProjectionTyping
  PullbackConeComparison PullbackConeSquareEndpointRebase PullbackFormation
  ResultTypeFormation SphereBridgeTyping.
Import ListNotations.
Local Opaque thenm wh postc glue pull_sg cone_beta.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition chain := cylinder_endpoint_chain.

Section Comparisons.
Context (W X B p a b z : tm).
Local Definition P := pull_sg X X B p p.
Local Definition D := gen P 0.
Local Definition d := diagonal X B p.
Local Definition x := thenm W X D a d.
Local Definition reflx := reflT (mapT W D) x.
Local Definition q0 := gen P 1.
Local Definition q1 := gen P 2.
Local Definition u := thenm W D X x q0.
Local Definition w := thenm W D X x q1.
Local Definition la := diagonal_restricted_first X B p W a x reflx.
Local Definition ra := diagonal_restricted_second X B p W a x reflx.
Local Definition lb := diagonal_restricted_first X B p W b x z.
Local Definition rb := diagonal_restricted_second X B p W b x z.
Definition relative_zero_first_path := common_start W X u a b la lb.
Definition relative_zero_second_path := common_start W X w a b ra rb.
Local Definition on_base y := thenm W X B y p.
Local Definition Ua := post W X B u a p la.
Local Definition Wa := post W X B w a p ra.
Local Definition Ub := post W X B u b p lb.
Local Definition Wb := post W X B w b p rb.
Local Definition A := on_base a.
Local Definition C := on_base b.
Local Definition U := on_base u.
Local Definition V := on_base w.
Local Definition S := cone_square_path W D X X B x q0 q1 p p (gen P 3).
Local Definition unit := path_chain_right_unit.
Local Definition eq_a := PullbackConeComparison.square_chain W B U A Ua (chain W B U A A Ua (reflT (mapT W B) A))
  (chain W B U V A S Wa) (unit W B U A Ua) (diagonal_restricted_legs_commute X B p W a x reflx).
Local Definition eq_b := PullbackConeComparison.square_chain W B U C Ub (chain W B U C C Ub (reflT (mapT W B) C))
  (chain W B U V C S Wb) (unit W B U C Ub) (diagonal_restricted_legs_commute X B p W b x z).
Local Definition left_origin := post W X B a b p relative_zero_first_path.
Local Definition right_origin := post W X B a b p relative_zero_second_path.
Local Definition left_base := common_start W B U A C Ua Ub.
Local Definition right_base := common_start W B V A C Wa Wb.
Local Definition left_natural := posted_common_start W X B p u a b la lb.
Local Definition right_natural := posted_common_start W X B p w a b ra rb.
Local Definition base_comparison := common_start_comparison W B U V A C S Ua Wa Ub Wb eq_a eq_b.
Definition relative_zero_base_comparison :=
  PullbackConeComparison.square_chain W B A C left_origin left_base right_origin left_natural
    (PullbackConeComparison.square_chain W B A C left_base right_base right_origin base_comparison
      (reverse_path_comparison W B A C right_origin right_base right_natural)).

Local Ltac cell_ends H checked ltype rtype :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked H))) as [ltype rtype].

Theorem relative_zero_base_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (eqm W D x (thenm W X D b d))) ->
  derivable Sigma (j_tm Gamma relative_zero_first_path (eqm W X a b)) /\
  derivable Sigma (j_tm Gamma relative_zero_second_path (eqm W X a b)) /\
  derivable Sigma (j_tm Gamma relative_zero_base_comparison (eqq W B A C left_origin right_origin)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D in D_type. fold D d in d_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type)
    as q0_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type B_type p_type p_type) as [q1_type _].
  fold D q0 in q0_type. fold D q1 in q1_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as x_type.
  fold x in x_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type x_type) as refl_type.
  destruct (diagonal_restricted_legs_typed X B p W a x reflx Sigma Gamma
    checked X_type B_type p_type W_type a_type x_type refl_type) as [la_type [ra_type commute_a]].
  destruct (diagonal_restricted_legs_typed X B p W b x z Sigma Gamma
    checked X_type B_type p_type W_type b_type x_type z_type) as [lb_type [rb_type commute_b]].
  fold la ra u w in la_type, ra_type. fold lb rb u w in lb_type, rb_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type x_type q0_type) as u_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type x_type q1_type) as w_type.
  fold u in u_type. fold w in w_type.
  pose proof (posted_common_start_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type u_type a_type b_type la_type lb_type) as natural_left.
  pose proof (posted_common_start_typed _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type w_type a_type b_type ra_type rb_type) as natural_right.
  cell_ends natural_left checked left_origin_type left_base_type.
  cell_ends natural_right checked right_origin_type right_base_type.
  cell_ends commute_a checked unit_left_a_type route_a_type.
  cell_ends commute_b checked unit_left_b_type route_b_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type u_type p_type) as U_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type w_type p_type) as V_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as A_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as C_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    u_type a_type la_type p_type) as Ua_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    w_type a_type ra_type p_type) as Wa_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    u_type b_type lb_type p_type) as Ub_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type
    w_type b_type rb_type p_type) as Wb_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type B_type p_type p_type) as [_ square_type].
  pose proof (PullbackSquareProjectionRestriction.restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    W_type D_type X_type X_type B_type x_type q0_type q1_type p_type p_type square_type) as S_type.
  pose proof (path_chain_right_unit_typed _ _ _ _ _ _ _ W_type B_type U_type A_type Ua_type) as unit_a.
  pose proof (path_chain_right_unit_typed _ _ _ _ _ _ _ W_type B_type U_type C_type Ub_type) as unit_b.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type A_type Ua_type unit_left_a_type route_a_type unit_a commute_a) as eq_a_type.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type C_type Ub_type unit_left_b_type route_b_type unit_b commute_b) as eq_b_type.
  pose proof (common_start_comparison_typed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type B_type U_type V_type A_type C_type S_type Ua_type Wa_type Ub_type Wb_type eq_a_type eq_b_type)
    as comparison.
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type B_type A_type C_type right_origin_type right_base_type natural_right) as reverse_right.
  split.
  { unfold relative_zero_first_path.
    exact (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type X_type u_type a_type b_type la_type lb_type). }
  split.
  { unfold relative_zero_second_path.
    exact (common_start_typed _ _ _ _ _ _ _ _ _ checked W_type X_type w_type a_type b_type ra_type rb_type). }
  unfold relative_zero_base_comparison.
  apply PullbackConeComparison.square_chain_typed with (y := left_base); try assumption.
  apply PullbackConeComparison.square_chain_typed with (y := right_base); assumption.
Qed.
End Comparisons.
