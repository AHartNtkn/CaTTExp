(* A split diagonal identifies both pullback projections over the original map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivity
  CylinderEvaluationPostcomposition LiftArrowTransformEquations Presupposition ProductProjectionTyping PullbackConeSquareEndpointRebase
  PullbackEndpointCommutationPasting PullbackSquareProjectionRestriction ResultTypeFormation SelfPullCellCoherences
  SelfPullSupportingCoherences SphereBridgeTyping UnaryArrowTransport.
From CaTTExp.Facts Require Import DiagonalIdentitySquare DiagonalSquarePasting PostedSpanCancellation SolveLeftSquare.
Import ListNotations.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post := DiagonalSquarePasting.post.
Local Definition word := DiagonalSquarePasting.word.
Local Definition span := PostedSpanCancellation.common_end.
Local Definition cancel_right := PullbackEndpointCommutationPasting.solve_right.

Section Compatibility.
Context (W X B p a b z d s da db c : tm).
Local Definition I := id_ob W.
Local Definition ix := id_ob X.
Local Definition sd := thenm W X W s d.
Local Definition revc := reverse_map_equality W W sd I c.
Local Definition a0 := thenm W W X I a.
Local Definition b0 := thenm W W X I b.
Local Definition a1 := thenm W X X s (thenm X W X d a).
Local Definition b1 := thenm W X X s (thenm X W X d b).
Local Definition m := thenm W X X s ix.
Local Definition on_p y := thenm W X B y p.
Local Definition la := unit_l W X a.
Local Definition lb := unit_l W X b.
Local Definition move a :=
  chain W X (thenm W W X I a) (thenm W W X sd a) (thenm W X X s (thenm X W X d a))
    (post W W X I sd a revc) (assoc3 W X W X s d a).
Local Definition wa := wh W X X s (thenm X W X d a) ix da.
Local Definition wb := wh W X X s (thenm X W X d b) ix db.
Local Definition l := word W X a a0 a1 m la (move a) wa.
Local Definition r := word W X b b0 b1 m lb (move b) wb.
Local Definition S := cone_square_path W W X X B I a b p p z.
Local Definition T := cone_square_path W X X X B s (thenm X W X d a) (thenm X W X d b) p p
  (cone_square_path X W X X B d a b p p z).
Local Definition rho := restricted_given_square W X X X B s ix ix p p
  (reflT (mapT X B) (thenm X X B ix p)).
Local Definition L0 := post W X B a0 a p la.
Local Definition R0 := post W X B b0 b p lb.
Local Definition L1 := post W X B a0 a1 p (move a).
Local Definition R1 := post W X B b0 b1 p (move b).
Local Definition L2 := post W X B a1 m p wa.
Local Definition R2 := post W X B b1 m p wb.
Definition diagonal_restriction_hypothesis :=
  eqq W B (on_p a1) (on_p m) (chain W B (on_p a1) (on_p m) (on_p m) L2 rho)
    (chain W B (on_p a1) (on_p b1) (on_p m) T R2).

Local Definition T_eq h := cancel_right true W B (on_p a1) (on_p b1) (on_p m)
  (chain W B (on_p a1) (on_p m) (on_p m) L2 rho) T R2 h.
Local Definition S_eq := cancel_right false W B (on_p a0) (on_p b0) (on_p b1)
  (chain W B (on_p a0) (on_p a1) (on_p b1) L1 T) S R1
  (cone_square_endpoint_rebase W X W X X B s d I a b p p revc z).
Local Definition z_eq := solve_left W B (on_p a0) (on_p a) (on_p b)
  L0 (chain W B (on_p a0) (on_p b0) (on_p b) S R0) z
  (identity_restriction W X B a b p z).
Local Definition rho_eq := DiagonalSquarePasting.restricted_refl W X B s p.
Local Definition l_eq := DiagonalSquarePasting.posted_word W X B p a a0 a1 m la (move a) wa.
Local Definition r_eq := DiagonalSquarePasting.posted_word W X B p b b0 b1 m lb (move b) wb.
Local Definition commute h :=
  diagonal_square_pasting W B (on_p a) (on_p b) (on_p a0) (on_p b0) (on_p a1) (on_p b1) (on_p m)
    L0 R0 L1 R1 L2 R2 rho T S z (post W X B a m p l) (post W X B b m p r)
    rho_eq (T_eq h) S_eq z_eq l_eq r_eq.
Definition diagonal_compatible_projection := span W X a b m l r.
Definition diagonal_compatible_projection_over h :=
  posted_span_cancellation W X B p a b m l r z (commute h).
Definition diagonal_compatible_projection_over_type :=
  eqq W B (on_p a) (on_p b) (post W X B a b p diagonal_compatible_projection) z.

Local Opaque thenm wh glue assoc3 postc.
Local Ltac cell_ends H checked ltype rtype :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked H))) as [ltype rtype].
Local Ltac typed_post checked W_type X_type B_type a_type b_type l_type p_type :=
  exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type l_type p_type).

Theorem diagonal_compatible_projection_typed Sigma Gamma h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z (eqm W B (on_p a) (on_p b))) ->
  derivable Sigma (j_tm Gamma d (mapT X W)) -> derivable Sigma (j_tm Gamma s (mapT W X)) ->
  derivable Sigma (j_tm Gamma da (eqm X X (thenm X W X d a) ix)) ->
  derivable Sigma (j_tm Gamma db (eqm X X (thenm X W X d b) ix)) ->
  derivable Sigma (j_tm Gamma c (eqm W W sd I)) ->
  derivable Sigma (j_tm Gamma h diagonal_restriction_hypothesis) ->
  derivable Sigma (j_tm Gamma diagonal_compatible_projection (eqm W X a b)) /\
  derivable Sigma (j_tm Gamma (diagonal_compatible_projection_over h) diagonal_compatible_projection_over_type).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type z_type d_type s_type da_type db_type c_type H.
  pose proof (object_identity_typed _ _ _ W_type) as I_type. fold I in I_type.
  pose proof (object_identity_typed _ _ _ X_type) as ix_type. fold ix in ix_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type W_type s_type d_type) as sd_type. fold sd in sd_type.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ W_type W_type sd_type I_type c_type) as revc_type. fold revc in revc_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type X_type I_type a_type) as a0_type. fold a0 in a0_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type X_type I_type b_type) as b0_type. fold b0 in b0_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ X_type W_type X_type d_type a_type) as da_map.
  pose proof (thenm_typed _ _ _ _ _ _ _ X_type W_type X_type d_type b_type) as db_map.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type X_type s_type da_map) as a1_type. fold a1 in a1_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type X_type s_type db_map) as b1_type. fold b1 in b1_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type X_type s_type ix_type) as m_type. fold m in m_type.
  pose proof (DiagonalIdentitySquare.unit_l_typed _ _ _ _ _ checked W_type X_type a_type) as la_type.
  pose proof (DiagonalIdentitySquare.unit_l_typed _ _ _ _ _ checked W_type X_type b_type) as lb_type.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked W_type X_type X_type s_type da_map ix_type da_type) as wa_type.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked W_type X_type X_type s_type db_map ix_type db_type) as wb_type.
  assert (move_typed : forall q, derivable Sigma (j_tm Gamma q (mapT W X)) ->
    derivable Sigma (j_tm Gamma (move q)
      (eqm W X (thenm W W X I q) (thenm W X X s (thenm X W X d q))))).
  { intros q q_type. unfold move. apply cylinder_endpoint_chain_typed.
    - exact W_type.
    - exact X_type.
    - now apply thenm_typed.
    - now apply thenm_typed.
    - apply thenm_typed; try assumption. now apply thenm_typed.
    - typed_post checked W_type W_type X_type I_type sd_type revc_type q_type.
    - now apply assoc3_typed. }
  pose proof (move_typed a a_type) as ma_type.
  pose proof (move_typed b b_type) as mb_type.
  assert (word_typed : forall a A C alpha l h,
    derivable Sigma (j_tm Gamma a (mapT W X)) ->
    derivable Sigma (j_tm Gamma A (mapT W X)) ->
    derivable Sigma (j_tm Gamma C (mapT W X)) ->
    derivable Sigma (j_tm Gamma alpha (eqm W X A a)) ->
    derivable Sigma (j_tm Gamma l (eqm W X A C)) ->
    derivable Sigma (j_tm Gamma h (eqm W X C m)) ->
    derivable Sigma (j_tm Gamma (word W X a A C m alpha l h) (eqm W X a m))).
  { intros q A C alpha leg cap q_type A_type C_type alpha_type leg_type cap_type.
    unfold word, DiagonalSquarePasting.word, DiagonalSquarePasting.unprefix.
    apply cylinder_endpoint_chain_typed; try assumption.
    - now apply reverse_map_equality_typed.
    - now apply cylinder_endpoint_chain_typed. }
  pose proof (word_typed _ _ _ _ _ _ a_type a0_type a1_type la_type ma_type wa_type) as l_type.
  pose proof (word_typed _ _ _ _ _ _ b_type b0_type b1_type lb_type mb_type wb_type) as r_type.
  split.
  - exact (common_end_typed _ _ _ _ _ _ _ _ _ checked W_type X_type a_type b_type m_type l_type r_type).
  - assert (posted : forall y, derivable Sigma (j_tm Gamma y (mapT W X)) ->
      derivable Sigma (j_tm Gamma (on_p y) (mapT W B))).
    { intros y y_type. unfold on_p. now apply thenm_typed. }
    pose proof (posted _ a_type) as ap_type.
    pose proof (posted _ b_type) as bp_type.
    pose proof (posted _ a0_type) as a0p_type.
    pose proof (posted _ b0_type) as b0p_type.
    pose proof (posted _ a1_type) as a1p_type.
    pose proof (posted _ b1_type) as b1p_type.
    pose proof (posted _ m_type) as mp_type.
    assert (L0_type : derivable Sigma (j_tm Gamma L0 (eqm W B (on_p a0) (on_p a)))).
    { typed_post checked W_type X_type B_type a0_type a_type la_type p_type. }
    assert (R0_type : derivable Sigma (j_tm Gamma R0 (eqm W B (on_p b0) (on_p b)))).
    { typed_post checked W_type X_type B_type b0_type b_type lb_type p_type. }
    assert (L1_type : derivable Sigma (j_tm Gamma L1 (eqm W B (on_p a0) (on_p a1)))).
    { typed_post checked W_type X_type B_type a0_type a1_type ma_type p_type. }
    assert (R1_type : derivable Sigma (j_tm Gamma R1 (eqm W B (on_p b0) (on_p b1)))).
    { typed_post checked W_type X_type B_type b0_type b1_type mb_type p_type. }
    assert (L2_type : derivable Sigma (j_tm Gamma L2 (eqm W B (on_p a1) (on_p m)))).
    { typed_post checked W_type X_type B_type a1_type m_type wa_type p_type. }
    assert (R2_type : derivable Sigma (j_tm Gamma R2 (eqm W B (on_p b1) (on_p m)))).
    { typed_post checked W_type X_type B_type b1_type m_type wb_type p_type. }
    assert (S_type : derivable Sigma (j_tm Gamma S (eqm W B (on_p a0) (on_p b0)))).
    { exact (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
        W_type W_type X_type X_type B_type I_type a_type b_type p_type p_type z_type). }
    pose proof (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      X_type W_type X_type X_type B_type d_type a_type b_type p_type p_type z_type) as Sd_type.
    assert (T_type : derivable Sigma (j_tm Gamma T (eqm W B (on_p a1) (on_p b1)))).
    { exact (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
        W_type X_type X_type X_type B_type s_type da_map db_map p_type p_type Sd_type). }
    pose proof (DiagonalSquarePasting.restricted_refl_typed _ _ _ _ _ _ _ W_type X_type B_type s_type p_type) as rho_eq_type.
    cell_ends rho_eq_type checked rho_type ignored.
    pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _
      W_type B_type a1p_type mp_type mp_type L2_type rho_type) as chain_L2.
    pose proof (PullbackEndpointCommutationPasting.solve_right_typed _ _ true _ _ _ _ _ _ _ _ _ checked
      W_type B_type a1p_type b1p_type mp_type chain_L2 T_type R2_type H) as T_eq_type.
    pose proof (cone_square_endpoint_rebase_typed W X W X X B s d I a b p p revc z Sigma Gamma checked
      W_type X_type W_type X_type X_type B_type s_type d_type I_type a_type b_type p_type p_type revc_type z_type) as rebase.
    pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _
      W_type B_type a0p_type a1p_type b1p_type L1_type T_type) as chain_L1.
    pose proof (PullbackEndpointCommutationPasting.solve_right_typed _ _ false _ _ _ _ _ _ _ _ _ checked
      W_type B_type a0p_type b0p_type b1p_type chain_L1 S_type R1_type rebase) as S_eq_type.
    pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _
      W_type B_type a0p_type b0p_type bp_type S_type R0_type) as chain_S.
    pose proof (identity_restriction_typed W X B a b p z Sigma Gamma checked
      W_type X_type B_type a_type b_type p_type z_type) as normalized.
    pose proof (solve_left_typed _ _ _ _ _ _ _ _ _ _ _ checked
      W_type B_type a0p_type ap_type bp_type L0_type chain_S z_type normalized) as z_eq_type.
    pose proof (DiagonalSquarePasting.posted_word_typed _ _ _ _ _ _ _ _ _ _ _ _ _
      W_type X_type B_type p_type a_type a0_type a1_type m_type la_type ma_type wa_type) as l_eq_type.
    pose proof (DiagonalSquarePasting.posted_word_typed _ _ _ _ _ _ _ _ _ _ _ _ _
      W_type X_type B_type p_type b_type b0_type b1_type m_type lb_type mb_type wb_type) as r_eq_type.
    cell_ends l_eq_type checked L_type ignored_L.
    cell_ends r_eq_type checked R_type ignored_R.
    assert (commutes : derivable Sigma (j_tm Gamma (commute h) (posted_span_commutes W X B p a b m l r z))).
    { exact (diagonal_square_pasting_typed Sigma Gamma W B
        (on_p a) (on_p b) (on_p a0) (on_p b0) (on_p a1) (on_p b1) (on_p m)
        L0 R0 L1 R1 L2 R2 rho T S z (post W X B a m p l) (post W X B b m p r)
        rho_eq (T_eq h) S_eq z_eq l_eq r_eq
        W_type B_type ap_type bp_type a0p_type b0p_type a1p_type b1p_type mp_type
        L0_type R0_type L1_type R1_type L2_type R2_type rho_type T_type S_type z_type L_type R_type
        rho_eq_type T_eq_type S_eq_type z_eq_type l_eq_type r_eq_type). }
    exact (posted_span_cancellation_typed W X B p a b m l r z Sigma Gamma _ checked
      W_type X_type B_type p_type a_type b_type m_type l_type r_type z_type commutes).
Qed.
End Compatibility.

(* The two presentations of the restricted diagonal square used by the conversions. *)
From CaTTExp.Facts Require Import DiagonalSquareRestriction.

Theorem diagonal_restriction_shape X B p s :
  let P := pull_sg X X B p p in let W := gen P 0 in
  let a := gen P 1 in let b := gen P 2 in let z := gen P 3 in
  let d := diagonal X B p in let i := id_ob X in let seed := diagonal_square_seed X B p in
  let da := cone_beta P [seed;i;i;X] 1 in let db := cone_beta P [seed;i;i;X] 2 in
  diagonal_restriction_hypothesis W X B p a b z d s da db =
  pullback_square_projection_restriction_type X X B p p X i i seed W s.
Proof.
  cbv zeta.
  unfold diagonal_restriction_hypothesis, PullbackSquareProjectionRestriction.pullback_square_projection_restriction_type.
  cbv [DiagonalProjectionCompatibility.L2 DiagonalProjectionCompatibility.R2
    DiagonalProjectionCompatibility.T DiagonalProjectionCompatibility.rho DiagonalProjectionCompatibility.on_p
    DiagonalProjectionCompatibility.wa DiagonalProjectionCompatibility.wb DiagonalProjectionCompatibility.post
    DiagonalProjectionCompatibility.a1 DiagonalProjectionCompatibility.b1 DiagonalProjectionCompatibility.m
    DiagonalProjectionCompatibility.ix DiagonalProjectionCompatibility.chain
    PullbackSquareProjectionRestriction.left_route PullbackSquareProjectionRestriction.right_route
    PullbackSquareProjectionRestriction.A PullbackSquareProjectionRestriction.B
    PullbackSquareProjectionRestriction.C PullbackSquareProjectionRestriction.D
    PullbackSquareProjectionRestriction.left_restricted PullbackSquareProjectionRestriction.right_restricted
    PullbackSquareProjectionRestriction.given_restricted PullbackSquareProjectionRestriction.restricted_cone_square
    PullbackSquareProjectionRestriction.ordinary_cone_square PullbackSquareProjectionRestriction.post
    PullbackSquareProjectionRestriction.eta_E PullbackSquareProjectionRestriction.eta_S
    PullbackSquareProjectionRestriction.chain PullbackSquareProjectionRestriction.a PullbackSquareProjectionRestriction.b
    PullbackSquareProjectionRestriction.ap PullbackSquareProjectionRestriction.bt
    PullbackSquareProjectionRestriction.kp PullbackSquareProjectionRestriction.kt
    PullbackSquareProjectionRestriction.up PullbackSquareProjectionRestriction.vt
    PullbackSquareProjectionRestriction.k PullbackSquareProjectionRestriction.args
    PullbackSquareProjectionRestriction.P PullbackSquareProjectionRestriction.U
    PullbackSquareProjectionRestriction.u PullbackSquareProjectionRestriction.v'
    PullbackConeSquareEndpointRebase.cone_square_path diagonal into_pull diagonal_square_seed
    restricted_given_square PullbackSquareProjectionRestriction.rebase].
  reflexivity.
Qed.
