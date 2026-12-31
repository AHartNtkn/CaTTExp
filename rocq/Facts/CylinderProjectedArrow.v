(* The binary projection determines the evaluated arrow once the endpoint paths agree. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderPostcomposition CylinderEndpointPasting CylinderEndpointProjection
  CylinderEquationEvaluation CylinderEvaluationComparison CylinderEvaluationPostcomposition CylinderMoveCongruence
  CylinderPostcomposition DirectedArrowEquality DirectedPullbackCylinder FibrationUnaryWhiskering
  LaxCommaProjectionTransport Presupposition ProductProjectionTyping ResultTypeFormation SphereBridgeTyping UnaryCanonicalCylinder.

Local Lemma interval_equation_type_shape side W X m n eq :
  cylinder_equation_evaluation_type side W I_ X m n eq (Iend false) (Iend true) Iarr =
  let a := pullback_cylinder_end side W X m false in
  let b := pullback_cylinder_end side W X m true in
  let A := pullback_cylinder_end side W X n false in
  let B := pullback_cylinder_end side W X n true in
  let l := CylinderEndpointProjection.evaluated_equation side W I_ X m n eq (Iend false) in
  let r := CylinderEndpointProjection.evaluated_equation side W I_ X m n eq (Iend true) in
  eqT (cellT side W X A B)
    (mv (gap_at side) (cylinder_hom side W X) a b A B (unary_cylinder_eval side W X m) l r)
    (unary_cylinder_eval side W X n).
Proof.
  unfold cylinder_equation_evaluation_type. cbv zeta.
  change CylinderEndpointProjection.evaluate with CylinderPostcomposition.eval.
  rewrite !CanonicalCylinderPostcomposition.interval_eval_shape, !CanonicalCylinderPostcomposition.interval_cel_shape.
  reflexivity.
Qed.

Section Projection.
Context (side : side) (W E X m p a b w eq l r h0 h1 : tm).
Local Definition m_post := CylinderEndpointProjection.binary_post side W E X m p.
Local Definition a_post := thenm W E X a p.
Local Definition b_post := thenm W E X b p.
Local Definition n := unary_cylinder_part side W X a_post b_post w 0.
Local Definition n_l := unary_cylinder_part side W X a_post b_post w 1.
Local Definition n_r := unary_cylinder_part side W X a_post b_post w 2.
Local Definition n_same := unary_cylinder_part side W X a_post b_post w 3.
Local Definition end_of Y f k := pullback_cylinder_end side W Y f k.
Local Definition eval_of Y f := unary_cylinder_eval side W Y f.
Local Definition u0 := end_of E m false.
Local Definition v0 := end_of E m true.
Local Definition u1 := end_of X m_post false.
Local Definition v1 := end_of X m_post true.
Local Definition u2 := thenm W E X u0 p.
Local Definition v2 := thenm W E X v0 p.
Local Definition u3 := end_of X n false.
Local Definition v3 := end_of X n true.
Local Definition post_l := cylinder_post_endpoint side W I_ E X m p (Iend false).
Local Definition post_r := cylinder_post_endpoint side W I_ E X m p (Iend true).
Local Definition post_eq := cylinder_post_arrow side W I_ E X m p (Iend false) (Iend true) Iarr.
Local Definition binary_l := CylinderEndpointProjection.evaluated_equation side W I_ X m_post n eq (Iend false).
Local Definition binary_r := CylinderEndpointProjection.evaluated_equation side W I_ X m_post n eq (Iend true).
Local Definition binary_eq := cylinder_equation_evaluation side W I_ X m_post n eq (Iend false) (Iend true) Iarr.
Local Definition l_image := term (postc (Cel (Hm W E u0 a) l) X p).
Local Definition r_image := term (postc (Cel (Hm W E v0 b) r) X p).
Local Definition l_prescribed :=
  cylinder_endpoint_projection side W E X m p n eq false a_post n_l.
Local Definition r_prescribed :=
  cylinder_endpoint_projection side W E X m p n eq true b_post n_r.
Local Definition left_path Y l0 r0 := cylinder_endpoint_chain W X u1 Y a_post l0 r0.
Local Definition right_path Y l0 r0 := cylinder_endpoint_chain W X v1 Y b_post l0 r0.
Local Definition move := mv (gap_at side) (cylinder_hom side W X) u1 v1 a_post b_post (eval_of X m_post).
Local Definition e_left := left_path u2 post_l l_image.
Local Definition e_right := right_path v2 post_r r_image.
Local Definition b_left := left_path u3 binary_l n_l.
Local Definition b_right := right_path v3 binary_r n_r.
Local Definition e_arrow := move e_left e_right.
Local Definition b_arrow := move b_left b_right.
Local Definition ell := unary_cylinder_move side W E m a b l r.
Local Definition projected := post_lift_cell Cocart side W E X a b ell p.

Local Definition to_projected :=
  cylinder_evaluation_postcomposition side W E X p u0 v0 a b (eval_of E m) ell l r (reflT (cellT side W E a b) ell)
    u1 v1 (eval_of X m_post) post_l post_r post_eq.
Local Definition to_base :=
  cylinder_evaluation_comparison side W X u1 v1 u3 v3 a_post b_post (eval_of X m_post) (eval_of X n) w
    binary_l binary_r n_l n_r binary_eq n_same.
Local Definition to_binary :=
  cylinder_move_congruence side W X u1 v1 a_post b_post e_left e_right b_left b_right
    (eval_of X m_post) (eval_of X m_post)
    (cylinder_endpoint_pasting W X u1 u2 u3 a_post post_l binary_l n_l l_image h0)
    (cylinder_endpoint_pasting W X v1 v2 v3 b_post post_r binary_r n_r r_image h1)
    (reflT (cellT side W X u1 v1) (eval_of X m_post)).
Local Definition arrow_span := LaxCommaProjectionTransport.chain Cocart side W X a_post b_post.

Definition cylinder_projected_arrow_type := eqT (cellT side W X a_post b_post) projected w.
Definition cylinder_projected_arrow :=
  arrow_span e_arrow projected w to_projected
    (directed_arrow_equality_chain Cocart side W X a_post b_post e_arrow b_arrow w to_binary to_base).

Local Lemma endpoints Sigma Gamma slot f g z0 z1 :
  derivable Sigma (j_ty Gamma (eqT (cellT slot W X f g) z0 z1)) ->
  derivable Sigma (j_tm Gamma z0 (cellT slot W X f g)) /\
  derivable Sigma (j_tm Gamma z1 (cellT slot W X f g)).
Proof. destruct slot; intro formed; now apply typed_cell_endpoints in formed. Qed.

Theorem cylinder_projected_arrow_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma m (maps (cylinder_inputs side W) E)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma w (cellT side W X a_post b_post)) ->
  derivable Sigma (j_tm Gamma eq (eqT (maps (cylinder_inputs side W) X) m_post n)) ->
  derivable Sigma (j_tm Gamma l (eqm W E u0 a)) -> derivable Sigma (j_tm Gamma r (eqm W E v0 b)) ->
  derivable Sigma (j_tm Gamma h0 (eqq W X u2 a_post l_image l_prescribed)) ->
  derivable Sigma (j_tm Gamma h1 (eqq W X v2 b_post r_image r_prescribed)) ->
  derivable Sigma (j_tm Gamma cylinder_projected_arrow cylinder_projected_arrow_type).
Proof.
  intros registry W_type E_type X_type a_type b_type m_type p_type w_type eq_type l_type r_type h0_type h1_type.
  destruct (free_arrow_typed Sigma Gamma (term_context _ _ _ _ W_type)) as (I_type & end_type & Iarr_type).
  pose proof (CanonicalCylinderPostcomposition.interval_post_typed Sigma Gamma side W E X m p
    registry W_type I_type E_type X_type m_type p_type) as m_post_type.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as a_post_type.
  pose proof (thenm_typed Sigma Gamma W E X b p W_type E_type X_type b_type p_type) as b_post_type.
  destruct (unary_canonical_cylinder_typed Sigma Gamma side W X a_post b_post w
    registry W_type X_type a_post_type b_post_type w_type) as (n_type & n_l_type & n_r_type & n_same_type).
  rewrite unary_cylinder_to_move in n_same_type.
  pose proof (unary_cylinder_eval_typed Sigma Gamma side W E m registry m_type) as m_eval.
  pose proof (unary_cylinder_eval_typed Sigma Gamma side W X m_post registry m_post_type) as post_eval.
  pose proof (unary_cylinder_eval_typed Sigma Gamma side W X n registry n_type) as n_eval.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W E m false registry m_type) as u0_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W E m true registry m_type) as v0_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W X m_post false registry m_post_type) as u1_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W X m_post true registry m_post_type) as v1_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W X n false registry n_type) as u3_type.
  pose proof (CylinderEndpointProjection.endpoint_typed Sigma Gamma side W X n true registry n_type) as v3_type.
  pose proof (thenm_typed Sigma Gamma W E X u0 p W_type E_type X_type u0_type p_type) as u2_type.
  pose proof (thenm_typed Sigma Gamma W E X v0 p W_type E_type X_type v0_type p_type) as v2_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X u0 a l p
    registry W_type E_type X_type u0_type a_type l_type p_type) as l_image_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X v0 b r p
    registry W_type E_type X_type v0_type b_type r_type p_type) as r_image_type.
  pose proof (directed_pullback_cylinder_typed Sigma Gamma side W E m a b l r registry m_type a_type b_type l_type r_type) as ell_type.
  pose proof (directed_arrow_refl_typed Sigma Gamma Cocart side W E a b ell registry ell_type) as refl_ell.
  assert (input_shapes : CylinderEndpointProjection.shape side W I_ = cylinder_inputs side W).
  { symmetry. exact (CanonicalCylinderPostcomposition.cylinder_input_shape side W). }
  pose proof m_type as m_shape.
  rewrite CanonicalCylinderPostcomposition.cylinder_input_shape in m_shape.
  pose proof (cylinder_post_endpoint_typed Sigma Gamma side W I_ E X m p (Iend false)
    W_type I_type E_type X_type m_shape p_type (end_type false)) as post_l_type.
  pose proof (cylinder_post_endpoint_typed Sigma Gamma side W I_ E X m p (Iend true)
    W_type I_type E_type X_type m_shape p_type (end_type true)) as post_r_type.
  pose proof (cylinder_post_arrow_typed Sigma Gamma side W I_ E X m p (Iend false) (Iend true) Iarr
    W_type I_type E_type X_type m_shape p_type (end_type false) (end_type true) Iarr_type) as post_eq_type.
  rewrite CanonicalCylinderPostcomposition.post_endpoint_type_shape in post_l_type, post_r_type.
  rewrite CanonicalCylinderPostcomposition.post_arrow_type_shape in post_eq_type.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W I_ X m_post n eq (Iend false)
    W_type I_type X_type) as binary_l_typed.
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W I_ X m_post n eq (Iend true)
    W_type I_type X_type) as binary_r_typed.
  pose proof (cylinder_equation_evaluation_typed Sigma Gamma side W I_ X m_post n eq (Iend false) (Iend true) Iarr
    W_type I_type X_type) as binary_typed.
  rewrite input_shapes in binary_l_typed, binary_r_typed, binary_typed.
  specialize (binary_l_typed m_post_type n_type eq_type (end_type false)).
  specialize (binary_r_typed m_post_type n_type eq_type (end_type true)).
  specialize (binary_typed m_post_type n_type eq_type (end_type false) (end_type true) Iarr_type).
  rewrite interval_equation_type_shape in binary_typed.
  unfold CylinderEndpointProjection.evaluated_equation_type in binary_l_typed, binary_r_typed.
  change CylinderEndpointProjection.evaluate with CylinderPostcomposition.eval in binary_l_typed, binary_r_typed.
  rewrite !CanonicalCylinderPostcomposition.interval_eval_shape in binary_l_typed, binary_r_typed.
  pose proof (cylinder_evaluation_postcomposition_typed side W E X p u0 v0 a b (eval_of E m) ell
    l r _ u1 v1 (eval_of X m_post) post_l post_r post_eq Sigma Gamma
    registry W_type E_type X_type p_type u0_type v0_type a_type b_type m_eval ell_type l_type r_type refl_ell
    u1_type v1_type post_eval post_l_type post_r_type post_eq_type) as projected_eq.
  pose proof (cylinder_evaluation_comparison_typed side W X u1 v1 u3 v3 a_post b_post (eval_of X m_post) (eval_of X n) w
    binary_l binary_r n_l n_r binary_eq n_same Sigma Gamma registry W_type X_type u1_type v1_type u3_type v3_type
    a_post_type b_post_type post_eval n_eval w_type binary_l_typed binary_r_typed n_l_type n_r_type binary_typed n_same_type) as base_eq.
  pose proof (cylinder_endpoint_pasting_typed Sigma Gamma W X u1 u2 u3 a_post post_l binary_l n_l l_image h0
    W_type X_type u1_type u2_type u3_type a_post_type post_l_type binary_l_typed n_l_type l_image_type h0_type) as left_eq.
  pose proof (cylinder_endpoint_pasting_typed Sigma Gamma W X v1 v2 v3 b_post post_r binary_r n_r r_image h1
    W_type X_type v1_type v2_type v3_type b_post_type post_r_type binary_r_typed n_r_type r_image_type h1_type) as right_eq.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X u1 u2 a_post post_l l_image
    W_type X_type u1_type u2_type a_post_type post_l_type l_image_type) as e_left_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X v1 v2 b_post post_r r_image
    W_type X_type v1_type v2_type b_post_type post_r_type r_image_type) as e_right_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X u1 u3 a_post binary_l n_l
    W_type X_type u1_type u3_type a_post_type binary_l_typed n_l_type) as b_left_type.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X v1 v3 b_post binary_r n_r
    W_type X_type v1_type v3_type b_post_type binary_r_typed n_r_type) as b_right_type.
  pose proof (directed_arrow_refl_typed Sigma Gamma Cocart side W X u1 v1 (eval_of X m_post) registry post_eval) as refl_eval.
  pose proof (cylinder_move_congruence_typed Sigma Gamma side W X u1 v1 a_post b_post e_left e_right b_left b_right
    (eval_of X m_post) (eval_of X m_post) _ _ _ W_type X_type u1_type v1_type a_post_type b_post_type
    e_left_type e_right_type b_left_type b_right_type post_eval post_eval left_eq right_eq refl_eval) as paths_eq.
  destruct (endpoints Sigma Gamma side a_post b_post _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry paths_eq)))
    as [e_arrow_type b_arrow_type].
  pose proof (post_lift_cell_typed Sigma Gamma Cocart side W E X a b ell p registry
    W_type E_type X_type a_type b_type ell_type p_type) as projected_type.
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma Cocart side W X a_post b_post e_arrow b_arrow w _ _
    registry W_type X_type a_post_type b_post_type e_arrow_type b_arrow_type w_type paths_eq base_eq) as eq_base.
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma Cocart side W X a_post b_post e_arrow projected w _ _
    W_type X_type a_post_type b_post_type e_arrow_type projected_type w_type projected_eq eq_base).
Qed.
End Projection.
