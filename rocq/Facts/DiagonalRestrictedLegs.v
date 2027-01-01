(* Restrict the diagonal cone along an equality of maps into the pullback. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivity
  CylinderEvaluationPostcomposition Presupposition ProductProjectionTyping PullbackConeSquareEndpointRebase
  PullbackEndpointCommutationPasting PullbackFormation PullbackSquareProjectionRestriction ResultTypeFormation
  SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences SphereBridgeTyping.
From CaTTExp.Facts Require Import DiagonalProjectionCompatibility DiagonalRetractionPasting
  DiagonalSquarePasting DiagonalSquareRestriction.
Import ListNotations.
Local Definition chain := cylinder_endpoint_chain.
Local Definition post := DiagonalRetractionPasting.post.
Local Definition path := DiagonalRetractionPasting.path.

Section Comparison.
Context (X B p W c k delta : tm).
Local Definition P := pull_sg X X B p p.
Local Definition D := gen P 0.
Local Definition a := gen P 1.
Local Definition b := gen P 2.
Local Definition z := gen P 3.
Local Definition d := diagonal X B p.
Local Definition a0 := thenm W D X k a.
Local Definition b0 := thenm W D X k b.
Local Definition da := thenm X D X d a.
Local Definition db := thenm X D X d b.
Local Definition a1 := thenm W X X c da.
Local Definition b1 := thenm W X X c db.
Local Definition ix := id_ob X.
Local Definition m := thenm W X X c ix.
Local Definition on_p q := thenm W X B q p.
Local Definition seed := diagonal_square_seed X B p.
Local Definition da_beta := cone_beta P [seed;ix;ix;X] 1.
Local Definition db_beta := cone_beta P [seed;ix;ix;X] 2.
Local Definition wa := wh W X X c da ix da_beta.
Local Definition wb := wh W X X c db ix db_beta.
Local Definition u := unit_r W X c.
Local Definition move q :=
  let cd := thenm W X D c d in
  chain W X (thenm W D X k q) (thenm W D X cd q) (thenm W X X c (thenm X D X d q))
    (post W D X k cd q delta) (assoc3 W X D X c d q).
Definition diagonal_restricted_first := path W X a0 a1 m c (move a) wa u.
Definition diagonal_restricted_second := path W X b0 b1 m c (move b) wb u.
Local Definition S := cone_square_path W D X X B k a b p p z.
Local Definition T := cone_square_path W X X X B c da db p p (cone_square_path X D X X B d a b p p z).
Local Definition rho := restricted_given_square W X X X B c ix ix p p (diagonal_square_seed X B p).
Local Definition lp := post W X B a0 a1 p (move a).
Local Definition rp := post W X B b0 b1 p (move b).
Local Definition hp := post W X B a1 m p wa.
Local Definition kp := post W X B b1 m p wb.
Local Definition up := post W X B m c p u.
Local Definition T_eq :=
  PullbackEndpointCommutationPasting.solve_right true W B (on_p a1) (on_p b1) (on_p m)
    (chain W B (on_p a1) (on_p m) (on_p m) hp rho) T kp (diagonal_square_restriction X B p W c).
Local Definition S_eq :=
  PullbackEndpointCommutationPasting.solve_right false W B (on_p a0) (on_p b0) (on_p b1)
    (chain W B (on_p a0) (on_p a1) (on_p b1) lp T) S rp
    (cone_square_endpoint_rebase W X D X X B c d k a b p p delta z).
Local Definition L_eq := DiagonalRetractionPasting.posted_path W X B p a0 a1 m c (move a) wa u.
Local Definition R_eq := DiagonalRetractionPasting.posted_path W X B p b0 b1 m c (move b) wb u.
Local Definition rho_eq := DiagonalSquarePasting.restricted_refl W X B c p.
Definition diagonal_restricted_legs_commute :=
  restriction_commutes W B (on_p a0) (on_p b0) (on_p a1) (on_p b1) (on_p m) (on_p c) lp rp hp kp up
    rho T S (post W X B a0 c p diagonal_restricted_first) (post W X B b0 c p diagonal_restricted_second) rho_eq T_eq S_eq L_eq R_eq.
Local Opaque thenm postc wh assoc3 glue pull_sg cone_beta.
Local Ltac cell_ends H checked ltype rtype :=
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked H))) as [ltype rtype].
Local Ltac typed_post checked W_type X_type B_type a_type b_type l_type p_type :=
  exact (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W_type X_type B_type a_type b_type l_type p_type).
Theorem diagonal_restricted_legs_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma k (mapT W D)) ->
  derivable Sigma (j_tm Gamma delta (eqm W D k (thenm W X D c d))) ->
  derivable Sigma (j_tm Gamma diagonal_restricted_first (eqm W X a0 c)) /\
  derivable Sigma (j_tm Gamma diagonal_restricted_second (eqm W X b0 c)) /\
  derivable Sigma (j_tm Gamma diagonal_restricted_legs_commute
    (DiagonalRetractionPasting.route W B (on_p a0) (on_p b0) (on_p c)
      (post W X B a0 c p diagonal_restricted_first)
      (post W X B b0 c p diagonal_restricted_second) S)).
Proof.
  intros checked X_type B_type p_type W_type c_type k_type delta_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as a_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma X X B p p checked X_type X_type B_type p_type p_type)
    as [b_type z_type].
  fold P D a b z in D_type, a_type, b_type, z_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type. fold d in d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type c_type d_type) as cd_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type k_type a_type) as a0_type. fold a0 in a0_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type D_type X_type k_type b_type) as b0_type. fold b0 in b0_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ X_type D_type X_type d_type a_type) as da_type. fold da in da_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ X_type D_type X_type d_type b_type) as db_type. fold db in db_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type X_type c_type da_type) as a1_type. fold a1 in a1_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type X_type c_type db_type) as b1_type. fold b1 in b1_type.
  pose proof (object_identity_typed _ _ _ X_type) as ix_type. fold ix in ix_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type X_type c_type ix_type) as m_type. fold m in m_type.
  pose proof (diagonal_square_seed_typed _ _ _ _ _ checked X_type B_type p_type) as seed_type. fold seed in seed_type.
  pose proof (pull_projection_beta_typed Sigma Gamma X X B p p X ix ix seed true
    checked X_type X_type B_type p_type p_type X_type ix_type ix_type seed_type) as da_beta_type.
  pose proof (pull_projection_beta_typed Sigma Gamma X X B p p X ix ix seed false
    checked X_type X_type B_type p_type p_type X_type ix_type ix_type seed_type) as db_beta_type.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked W_type X_type X_type c_type da_type ix_type da_beta_type) as wa_type.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked W_type X_type X_type c_type db_type ix_type db_beta_type) as wb_type.
  pose proof (unit_r_typed _ _ _ _ _ W_type X_type c_type) as u_type.
  assert (move_typed : forall q, derivable Sigma (j_tm Gamma q (mapT D X)) ->
    derivable Sigma (j_tm Gamma (move q)
      (eqm W X (thenm W D X k q) (thenm W X X c (thenm X D X d q))))).
  { intros q q_type. unfold move. apply cylinder_endpoint_chain_typed.
    - exact W_type.
    - exact X_type.
    - now apply thenm_typed.
    - now apply thenm_typed.
    - apply thenm_typed; try assumption. now apply thenm_typed.
    - typed_post checked W_type D_type X_type k_type cd_type delta_type q_type.
    - now apply assoc3_typed. }
  pose proof (move_typed a a_type) as ma_type.
  pose proof (move_typed b b_type) as mb_type.
  assert (L_type : derivable Sigma (j_tm Gamma diagonal_restricted_first (eqm W X a0 c))).
  { unfold diagonal_restricted_first, path, DiagonalRetractionPasting.path. apply cylinder_endpoint_chain_typed; try assumption.
    now apply cylinder_endpoint_chain_typed. }
  assert (R_type : derivable Sigma (j_tm Gamma diagonal_restricted_second (eqm W X b0 c))).
  { unfold diagonal_restricted_second, path, DiagonalRetractionPasting.path. apply cylinder_endpoint_chain_typed; try assumption.
    now apply cylinder_endpoint_chain_typed. }
  assert (posted : forall y, derivable Sigma (j_tm Gamma y (mapT W X)) ->
    derivable Sigma (j_tm Gamma (on_p y) (mapT W B))).
  { intros y y_type. unfold on_p. now apply thenm_typed. }
  pose proof (posted _ c_type) as ap_type.
  pose proof (posted _ a0_type) as a0p_type.
  pose proof (posted _ b0_type) as b0p_type.
  pose proof (posted _ a1_type) as a1p_type.
  pose proof (posted _ b1_type) as b1p_type.
  pose proof (posted _ m_type) as mp_type.
  assert (lp_type : derivable Sigma (j_tm Gamma lp (eqm W B (on_p a0) (on_p a1)))).
  { typed_post checked W_type X_type B_type a0_type a1_type ma_type p_type. }
  assert (rp_type : derivable Sigma (j_tm Gamma rp (eqm W B (on_p b0) (on_p b1)))).
  { typed_post checked W_type X_type B_type b0_type b1_type mb_type p_type. }
  assert (hp_type : derivable Sigma (j_tm Gamma hp (eqm W B (on_p a1) (on_p m)))).
  { typed_post checked W_type X_type B_type a1_type m_type wa_type p_type. }
  assert (kp_type : derivable Sigma (j_tm Gamma kp (eqm W B (on_p b1) (on_p m)))).
  { typed_post checked W_type X_type B_type b1_type m_type wb_type p_type. }
  assert (up_type : derivable Sigma (j_tm Gamma up (eqm W B (on_p m) (on_p c)))).
  { typed_post checked W_type X_type B_type m_type c_type u_type p_type. }
  assert (S_type : derivable Sigma (j_tm Gamma S (eqm W B (on_p a0) (on_p b0)))).
  { exact (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type D_type X_type X_type B_type k_type a_type b_type p_type p_type z_type). }
  pose proof (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
    X_type D_type X_type X_type B_type d_type a_type b_type p_type p_type z_type) as Sd_type.
  assert (T_type : derivable Sigma (j_tm Gamma T (eqm W B (on_p a1) (on_p b1)))).
  { exact (restricted_given_square_typed _ _ _ _ _ _ _ _ _ _ _ _ _ checked
      W_type X_type X_type X_type B_type c_type da_type db_type p_type p_type Sd_type). }
  pose proof (DiagonalSquarePasting.restricted_refl_typed _ _ _ _ _ _ _ W_type X_type B_type c_type p_type) as rho_eq_type.
  cell_ends rho_eq_type checked rho_type ignored.
  pose proof (diagonal_square_restriction_typed Sigma Gamma X B p W c checked X_type B_type p_type W_type c_type) as H.
  change (derivable Sigma (j_tm Gamma (diagonal_square_restriction X B p W c)
    (eqq W B (on_p a1) (on_p m) (chain W B (on_p a1) (on_p m) (on_p m) hp rho)
      (chain W B (on_p a1) (on_p b1) (on_p m) T kp)))) in H.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _
    W_type B_type a1p_type mp_type mp_type hp_type rho_type) as chain_hp.
  pose proof (PullbackEndpointCommutationPasting.solve_right_typed _ _ true _ _ _ _ _ _ _ _ _ checked
    W_type B_type a1p_type b1p_type mp_type chain_hp T_type kp_type H) as T_eq_type.
  pose proof (cone_square_endpoint_rebase_typed W X D X X B c d k a b p p delta z Sigma Gamma checked
    W_type X_type D_type X_type X_type B_type c_type d_type k_type a_type b_type p_type p_type delta_type z_type) as rebase.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _
    W_type B_type a0p_type a1p_type b1p_type lp_type T_type) as chain_lp.
  pose proof (PullbackEndpointCommutationPasting.solve_right_typed _ _ false _ _ _ _ _ _ _ _ _ checked
    W_type B_type a0p_type b0p_type b1p_type chain_lp S_type rp_type rebase) as S_eq_type.
  pose proof (DiagonalRetractionPasting.posted_path_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type a0_type a1_type m_type c_type ma_type wa_type u_type) as L_eq_type.
  pose proof (DiagonalRetractionPasting.posted_path_typed _ _ _ _ _ _ _ _ _ _ _ _ _
    W_type X_type B_type p_type b0_type b1_type m_type c_type mb_type wb_type u_type) as R_eq_type.
  cell_ends L_eq_type checked Lp_type ignored_L.
  cell_ends R_eq_type checked Rp_type ignored_R.
  pose proof (restriction_commutes_typed Sigma Gamma W B (on_p a0) (on_p b0) (on_p a1) (on_p b1) (on_p m) (on_p c)
    lp rp hp kp up rho T S (post W X B a0 c p diagonal_restricted_first) (post W X B b0 c p diagonal_restricted_second) rho_eq T_eq S_eq L_eq R_eq
    W_type B_type a0p_type b0p_type a1p_type b1p_type mp_type ap_type lp_type rp_type hp_type kp_type up_type
    rho_type T_type S_type Lp_type Rp_type rho_eq_type T_eq_type S_eq_type L_eq_type R_eq_type) as commute_type.
  exact (conj L_type (conj R_type commute_type)).
Qed.
End Comparison.
