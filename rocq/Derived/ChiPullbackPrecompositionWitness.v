(* Read the precomposition of a pullback lift as a compatible triple of cone data. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderEndpointCancellation CanonicalCylinderPostcomposition ContractionReflexivityTyping CylinderEndpointPostcompositionCoherences
  CylinderEvaluationPostcomposition Presupposition ProductProjectionTyping PullbackConeReadout
  PullbackConeSquareEndpointRebase PullbackFormation PullbackSquareProjectionRestriction
  SelfPullCellCoherences SelfPullSupportingCoherences SphereBridgeTyping ResultTypeFormation TermFormation UnaryMapEquations.
From CaTTExp.Derived Require Import ChiCoordinateTriangleReturn ChiPostMapPasting ChiPullbackPrecompositionSquare.
Import ListNotations.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation post := CylinderEndpointPostcompositionCoherences.post_eq.
Local Opaque thenm assoc3 wh postc glue.

Section Precompose.
Context (E S X p t W V g a b z : tm).
Local Abbreviation P := (pull_sg E S X p t).
Local Abbreviation U := (gen P 0).
Local Abbreviation e := (gen P 1).
Local Abbreviation q := (gen P 2).
Local Abbreviation k := (into_pull E S X p t V a b z).
Local Abbreviation f := (thenm W V U g k).
Local Abbreviation delta := (reflT (mapT W U) f).
Local Abbreviation args := [z;b;a;V].
Local Abbreviation e_k := (thenm V U E k e).
Local Abbreviation q_k := (thenm V U S k q).
Local Abbreviation ep := (thenm U E X e p).
Local Abbreviation qt := (thenm U S X q t).
Local Abbreviation old_e := (thenm W U E f e).
Local Abbreviation old_q := (thenm W U S f q).
Local Abbreviation mid_e := (thenm W V E g e_k).
Local Abbreviation mid_q := (thenm W V S g q_k).
Local Abbreviation new_e := (thenm W V E g a).
Local Abbreviation new_q := (thenm W V S g b).
Local Abbreviation L0 := (thenm W E X old_e p).
Local Abbreviation R0 := (thenm W S X old_q t).
Local Abbreviation L1 := (thenm W E X mid_e p).
Local Abbreviation R1 := (thenm W S X mid_q t).
Local Abbreviation L2 := (thenm W E X new_e p).
Local Abbreviation R2 := (thenm W S X new_q t).
Local Abbreviation at_f := (pullback_cone_readout_square E S X p t W f).
Local Abbreviation at_k := (PullbackSquareProjectionRestriction.ordinary_cone_square E S X p t V a b z).
Local Abbreviation at_mid := (restricted_given_square W V E S X g e_k q_k p t at_k).
Local Abbreviation at_given := (restricted_given_square W V E S X g a b p t z).
Local Definition map_change Z v :=
  let before := thenm W U Z f v in
  let after := thenm W V Z g (thenm V U Z k v) in
  chain W Z before before after (post W U Z f f delta v) (assoc3 W V U Z g k v).
Local Abbreviation first0 := (map_change E e).
Local Abbreviation second0 := (map_change S q).
Local Abbreviation first1 := (wh W V E g e_k a (cone_beta P args 1)).
Local Abbreviation second1 := (wh W V S g q_k b (cone_beta P args 2)).
Definition pullback_precomposition_first := chain W E old_e mid_e new_e first0 first1.
Definition pullback_precomposition_second := chain W S old_q mid_q new_q second0 second1.
Local Abbreviation l0 := (post W E X old_e mid_e first0 p).
Local Abbreviation r0 := (post W S X old_q mid_q second0 t).
Local Abbreviation l1 := (post W E X mid_e new_e first1 p).
Local Abbreviation r1 := (post W S X mid_q new_q second1 t).
Local Abbreviation l := (post W E X old_e new_e pullback_precomposition_first p).
Local Abbreviation r := (post W S X old_q new_q pullback_precomposition_second t).
Local Abbreviation at_right := (chain W X L1 R1 R2 at_mid r1).
Local Abbreviation at_left := (chain W X L1 L2 R2 l1 at_given).
Definition pullback_precomposition_witness :=
  chi_pullback_precomposition_square W X L0 R0 L1 R1 L2 R2 at_f at_mid at_given l0 r0 l1 r1 l r
    (cone_square_endpoint_rebase W V U E S X g k f e q p t delta (gen P 3))
    (ChiCoordinateTriangleReturn.reverse_comparison W X L1 R2 at_left at_right
      (pullback_square_projection_restriction E S X p t V a b z W g))
    (chi_post_map_paste true W E X p old_e mid_e new_e first0 first1)
    (chi_post_map_paste true W S X t old_q mid_q new_q second0 second1).
Definition pullback_precomposition_witness_type :=
  chi_pullback_precomposition_square_type W X L0 R0 L2 R2 at_f at_given l r.

Theorem pullback_precomposition_witness_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma t (mapT S X)) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma b (mapT V S)) ->
  derivable Sigma (j_tm Gamma z (eqm V X (thenm V E X a p) (thenm V S X b t))) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma g (mapT W V)) ->
  derivable Sigma (j_tm Gamma pullback_precomposition_first (eqm W E old_e new_e)) /\
  derivable Sigma (j_tm Gamma pullback_precomposition_second (eqm W S old_q new_q)) /\
  derivable Sigma (j_tm Gamma pullback_precomposition_witness pullback_precomposition_witness_type).
Proof.
  intros registry E_type S_type X_type p_type t_type V_type a_type b_type z_type W_type g_type.
  pose proof (pull_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as U_type.
  pose proof (pull_first_projection_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Sigma Gamma E S X p t registry E_type S_type X_type p_type t_type)
    as (q_type & universal).
  pose proof (into_pull_typed Sigma Gamma E S X p t V a b z registry
    E_type S_type X_type p_type t_type V_type a_type b_type z_type) as k_type.
  pose proof (thenm_typed Sigma Gamma W V U g k W_type V_type U_type g_type k_type) as f_type.
  pose proof (unary_map_refl_typed Sigma Gamma W U f W_type U_type f_type) as delta_type.
  pose proof (thenm_typed Sigma Gamma V U E k e V_type U_type E_type k_type e_type) as ke_type.
  pose proof (thenm_typed Sigma Gamma V U S k q V_type U_type S_type k_type q_type) as kq_type.
  pose proof (thenm_typed Sigma Gamma W U E f e W_type U_type E_type f_type e_type) as old_e_type.
  pose proof (thenm_typed Sigma Gamma W U S f q W_type U_type S_type f_type q_type) as old_q_type.
  pose proof (thenm_typed Sigma Gamma W V E g e_k W_type V_type E_type g_type ke_type) as mid_e_type.
  pose proof (thenm_typed Sigma Gamma W V S g q_k W_type V_type S_type g_type kq_type) as mid_q_type.
  pose proof (thenm_typed Sigma Gamma W V E g a W_type V_type E_type g_type a_type) as new_e_type.
  pose proof (thenm_typed Sigma Gamma W V S g b W_type V_type S_type g_type b_type) as new_q_type.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t V a b z true registry
    E_type S_type X_type p_type t_type V_type a_type b_type z_type) as beta_e.
  pose proof (pull_projection_beta_typed Sigma Gamma E S X p t V a b z false registry
    E_type S_type X_type p_type t_type V_type a_type b_type z_type) as beta_q.
  cbv zeta in beta_e, beta_q.
  pose proof (wh_typed Sigma Gamma W V E g e_k a _ registry W_type V_type E_type g_type ke_type a_type beta_e)
    as first1_type.
  pose proof (wh_typed Sigma Gamma W V S g q_k b _ registry W_type V_type S_type g_type kq_type b_type beta_q)
    as second1_type.
  assert (change_typed : forall Z v,
    derivable Sigma (j_tm Gamma Z star) -> derivable Sigma (j_tm Gamma v (mapT U Z)) ->
    derivable Sigma (j_tm Gamma (map_change Z v)
      (eqm W Z (thenm W U Z f v) (thenm W V Z g (thenm V U Z k v))))).
  {
    intros Z v Z_type v_type.
    pose proof (thenm_typed Sigma Gamma W U Z f v W_type U_type Z_type f_type v_type) as before.
    pose proof (thenm_typed Sigma Gamma V U Z k v V_type U_type Z_type k_type v_type) as at_k_type.
    pose proof (thenm_typed Sigma Gamma W V Z g _ W_type V_type Z_type g_type at_k_type) as after.
    unfold map_change. eapply cylinder_endpoint_chain_typed; try eassumption.
    - exact (sphere_post_equation_typed Sigma Gamma W U Z f f delta v registry
        W_type U_type Z_type f_type f_type delta_type v_type).
    - exact (assoc3_typed Sigma Gamma W V U Z g k v W_type V_type U_type Z_type g_type k_type v_type).
  }
  pose proof (change_typed E e E_type e_type) as first0_type.
  pose proof (change_typed S q S_type q_type) as second0_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E old_e mid_e new_e first0 first1
    W_type E_type old_e_type mid_e_type new_e_type first0_type first1_type) as left_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W S old_q mid_q new_q second0 second1
    W_type S_type old_q_type mid_q_type new_q_type second0_type second1_type) as right_type.
  split; [exact left_type|]. split; [exact right_type|].
  pose proof (cone_square_endpoint_rebase_typed W V U E S X g k f e q p t delta (gen P 3) Sigma Gamma
    registry W_type V_type U_type E_type S_type X_type g_type k_type f_type e_type q_type p_type t_type delta_type universal)
    as first_square.
  pose proof (pullback_square_projection_restriction_typed E S X p t V a b z W g Sigma Gamma registry
    E_type S_type X_type p_type t_type V_type a_type b_type z_type W_type g_type) as second_square.
  unfold pullback_square_projection_restriction_type, PullbackSquareProjectionRestriction.left_route,
    PullbackSquareProjectionRestriction.right_route in second_square.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_square)) as first_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second_square)) as second_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ first_formed) as (frame0 & first_path & _ & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ second_formed) as (frame1 & left_path & right_path & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ frame0) as (_ & L0_type & _ & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ frame1) as (_ & L1_type & R2_type & _).
  pose proof (thenm_typed Sigma Gamma W S X old_q t W_type S_type X_type old_q_type t_type) as R0_type.
  pose proof (thenm_typed Sigma Gamma W S X mid_q t W_type S_type X_type mid_q_type t_type) as R1_type.
  pose proof (thenm_typed Sigma Gamma W E X new_e p W_type E_type X_type new_e_type p_type) as L2_type.
  pose proof (ChiPullbackPrecompositionSquare.reverse_comparison_typed Sigma Gamma W X L1 R2 at_left at_right _
    W_type X_type L1_type R2_type left_path right_path second_square) as second_back.
  pose proof (chi_post_map_paste_typed Sigma Gamma true W E X p old_e mid_e new_e first0 first1
    W_type E_type X_type p_type old_e_type mid_e_type new_e_type first0_type first1_type) as left_compare.
  pose proof (chi_post_map_paste_typed Sigma Gamma true W S X t old_q mid_q new_q second0 second1
    W_type S_type X_type t_type old_q_type mid_q_type new_q_type second0_type second1_type) as right_compare.
  pose proof (fun Y q Y_type q_type x y l x_type y_type l_type =>
    sphere_post_equation_typed Sigma Gamma W Y X x y l q registry W_type Y_type X_type x_type y_type l_type q_type)
    as post_typed.
  pose proof (post_typed E p E_type p_type old_e mid_e first0 old_e_type mid_e_type first0_type) as l0_type.
  pose proof (post_typed S t S_type t_type old_q mid_q second0 old_q_type mid_q_type second0_type) as r0_type.
  pose proof (post_typed E p E_type p_type mid_e new_e first1 mid_e_type new_e_type first1_type) as l1_type.
  pose proof (post_typed S t S_type t_type mid_q new_q second1 mid_q_type new_q_type second1_type) as r1_type.
  pose proof (post_typed E p E_type p_type old_e new_e pullback_precomposition_first old_e_type new_e_type left_type)
    as l_type.
  pose proof (post_typed S t S_type t_type old_q new_q pullback_precomposition_second old_q_type new_q_type right_type)
    as r_type.
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X L0 R0 R1 at_f r0 first_path) as (at_f_type & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X L1 R1 R2 at_mid r1 right_path) as (at_mid_type & _).
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X L1 L2 R2 l1 at_given left_path) as (_ & at_given_type).
  exact (chi_pullback_precomposition_square_typed W X L0 R0 L1 R1 L2 R2 at_f at_mid at_given l0 r0 l1 r1 l r
    _ _ _ _ Sigma Gamma registry W_type X_type L0_type R0_type L1_type R1_type L2_type R2_type
    at_f_type at_mid_type at_given_type l0_type r0_type l1_type r1_type l_type r_type
    first_square second_back left_compare right_compare).
Qed.
End Precompose.
