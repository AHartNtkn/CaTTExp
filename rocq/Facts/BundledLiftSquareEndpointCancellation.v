(* Removing endpoint casts from the restricted bundled square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledCylinderPullback BundledPostBetaEndpoint BundledPostBetaEndpointCancellation BundledPullbackSquareEndpoint
  BundledPullbackSquareEndpointNormalization CanonicalCylinderEndpointCancellation CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping
  CylinderEndpointProjection CylinderEvaluationPostcomposition CylinderPostcomposition DirectedPullbackCylinder
  LiftCylinderCompatibilityEndpoint Presupposition PullbackLiftCylinderAgreement PullbackLiftCylinderLegs PullbackLiftEndpointCompatibilityReadout ResultTypeFormation RunSound SubstitutionJudgment
  TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Local Definition post_beta_word W X a A e x ass rho delta :=
  chain W X A e x (chain W X A a e (reverse W X a A ass) rho) (reverse W X x e delta).
Local Definition compat_word W X x e c d f y d_l d_r m_beta n_beta chosen :=
  PullbackLiftEndpointCompatibilityReadout.chosen_word W X x y c d
    (chain W X x e c d_l m_beta) (chain W X y f d d_r n_beta) chosen.
Local Definition square_word W X a A e x y f B b ass_l rho_l d_l ass_r rho_r d_r compat :=
  chain W X A y B
    (chain W X A x y (post_beta_word W X a A e x ass_l rho_l d_l) compat)
    (reverse W X B y (post_beta_word W X b B f y ass_r rho_r d_r)).
Local Definition normalized_restriction_type W X a A e c d f B b ass_l rho_l m_beta chosen n_beta rho_r ass_r square :=
  eqq W X a b (three (mH W X) a A B b ass_l square ass_r)
    (three (mH W X) a c d b (chain W X a e c rho_l m_beta) chosen (chain W X b f d rho_r n_beta)).
Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 5) (v 4);
   eqm (v 0) (v 1) (v 4) (v 6); eqm (v 0) (v 1) (v 6) (v 7); eqm (v 0) (v 1) (v 9) (v 7);
   eqm (v 0) (v 1) (v 8) (v 9); eqm (v 0) (v 1) (v 11) (v 9); eqm (v 0) (v 1) (v 11) (v 10);
   eqm (v 0) (v 1) (v 5) (v 8); eqm (v 0) (v 1) (v 3) (v 10);
   eqq (v 0) (v 1) (v 5) (v 8) (v 21)
     (compat_word (v 0) (v 1) (v 5) (v 4) (v 6) (v 7) (v 9) (v 8) (v 14) (v 18) (v 15) (v 17) (v 16));
   eqq (v 0) (v 1) (v 3) (v 10) (v 22)
     (square_word (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 10) (v 11)
        (v 12) (v 13) (v 14) (v 20) (v 19) (v 18) (v 21))].
Local Definition cancellation W X a A e x c d y f B b ass_l rho_l d_l beta_l chosen beta_r d_r rho_r ass_r compat square compat_eq square_eq :=
  gencoh parameters
    (normalized_restriction_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 6) (v 7) (v 9) (v 10) (v 11)
      (v 12) (v 13) (v 15) (v 16) (v 17) (v 19) (v 20) (v 22))
    [W; X; a; A; e; x; c; d; y; f; B; b; ass_l; rho_l; d_l; beta_l; chosen; beta_r; d_r; rho_r; ass_r; compat; square; compat_eq; square_eq].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma cancellation_typed Sigma Gamma W X a A e x c d y f B b ass_l rho_l d_l beta_l chosen beta_r d_r rho_r ass_r compat square compat_eq square_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma e (mapT W X)) -> derivable Sigma (j_tm Gamma x (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma d (mapT W X)) ->
  derivable Sigma (j_tm Gamma y (mapT W X)) -> derivable Sigma (j_tm Gamma f (mapT W X)) ->
  derivable Sigma (j_tm Gamma B (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma ass_l (eqm W X a A)) -> derivable Sigma (j_tm Gamma rho_l (eqm W X a e)) ->
  derivable Sigma (j_tm Gamma d_l (eqm W X x e)) -> derivable Sigma (j_tm Gamma beta_l (eqm W X e c)) ->
  derivable Sigma (j_tm Gamma chosen (eqm W X c d)) -> derivable Sigma (j_tm Gamma beta_r (eqm W X f d)) ->
  derivable Sigma (j_tm Gamma d_r (eqm W X y f)) -> derivable Sigma (j_tm Gamma rho_r (eqm W X b f)) ->
  derivable Sigma (j_tm Gamma ass_r (eqm W X b B)) ->
  derivable Sigma (j_tm Gamma compat (eqm W X x y)) -> derivable Sigma (j_tm Gamma square (eqm W X A B)) ->
  derivable Sigma (j_tm Gamma compat_eq (eqq W X x y compat (compat_word W X x e c d f y d_l d_r beta_l beta_r chosen))) ->
  derivable Sigma (j_tm Gamma square_eq (eqq W X A B square (square_word W X a A e x y f B b ass_l rho_l d_l ass_r rho_r d_r compat))) ->
  derivable Sigma (j_tm Gamma (cancellation W X a A e x c d y f B b ass_l rho_l d_l beta_l chosen beta_r d_r rho_r ass_r compat square compat_eq square_eq)
    (normalized_restriction_type W X a A e c d f B b ass_l rho_l beta_l chosen beta_r rho_r ass_r square)).
Proof.
  intros W_type X_type a_type A_type e_type x_type c_type d_type y_type f_type B_type b_type ass_l_type rho_l_type d_l_type
    beta_l_type chosen_type beta_r_type d_r_type rho_r_type ass_r_type compat_type square_type compat_eq_type square_eq_type.
  set (D := tel_ctx parameters).
  set (C := normalized_restriction_type (v 24) (v 23) (v 22) (v 21) (v 20) (v 18) (v 17) (v 15) (v 14) (v 13)
    (v 12) (v 11) (v 9) (v 8) (v 7) (v 5) (v 4) (v 2)).
  set (args := [square_eq; compat_eq; square; compat; ass_r; rho_r; d_r; beta_r; chosen; beta_l; d_l; rho_l; ass_l;
    b; B; f; y; d; c; x; e; A; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma); apply derivable_registry_extension.
    now apply (run_sound [] 95 [] _ empty_context); vm_compute. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 90); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Local Lemma post_beta_word_arguments_typed Sigma Gamma W X a A e x ass rho delta :
  derivable Sigma (j_tm Gamma (post_beta_word W X a A e x ass rho delta) (eqm W X A x)) ->
  derivable Sigma (j_tm Gamma ass (eqm W X a A)) /\
  derivable Sigma (j_tm Gamma rho (eqm W X a e)).
Proof.
  intro checked.
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X A e x
    (chain W X A a e (reverse W X a A ass) rho) (reverse W X x e delta) checked) as [left _].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X A a e (reverse W X a A ass) rho left)
    as [inverse rho_type].
  split; [exact (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X a A ass inverse)|exact rho_type].
Qed.

Local Lemma cancellation_from_squares_typed Sigma Gamma W X a A e x c d y f B b ass_l rho_l d_l beta_l chosen beta_r
    d_r rho_r ass_r compat square compat_eq square_eq :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma compat_eq (eqq W X x y compat (compat_word W X x e c d f y d_l d_r beta_l beta_r chosen))) ->
  derivable Sigma (j_tm Gamma square_eq (eqq W X A B square (square_word W X a A e x y f B b ass_l rho_l d_l ass_r rho_r d_r compat))) ->
  derivable Sigma (j_tm Gamma (cancellation W X a A e x c d y f B b ass_l rho_l d_l beta_l chosen beta_r d_r rho_r ass_r compat square compat_eq square_eq)
    (normalized_restriction_type W X a A e c d f B b ass_l rho_l beta_l chosen beta_r rho_r ass_r square)).
Proof.
  intros registry W_type X_type compat_eq_type square_eq_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry compat_eq_type)))
    as [compat_type compat_word_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry square_eq_type)))
    as [square_type square_word_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X x d y
    (chain W X x c d (chain W X x e c d_l beta_l) chosen) (reverse W X y d (chain W X y f d d_r beta_r)) compat_word_type)
    as [compat_prefix inverse_right].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X x c d (chain W X x e c d_l beta_l) chosen compat_prefix)
    as [compat_left chosen_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X x e c d_l beta_l compat_left)
    as [d_l_type beta_l_type].
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X y d (chain W X y f d d_r beta_r) inverse_right)
    as compat_right.
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X y f d d_r beta_r compat_right)
    as [d_r_type beta_r_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X A y B
    (chain W X A x y (post_beta_word W X a A e x ass_l rho_l d_l) compat)
    (reverse W X B y (post_beta_word W X b B f y ass_r rho_r d_r)) square_word_type) as [prefix inverse_beta].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X A x y
    (post_beta_word W X a A e x ass_l rho_l d_l) compat prefix) as [left_beta _].
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X B y
    (post_beta_word W X b B f y ass_r rho_r d_r) inverse_beta) as right_beta.
  destruct (post_beta_word_arguments_typed Sigma Gamma W X a A e x ass_l rho_l d_l left_beta) as [ass_l_type rho_l_type].
  destruct (post_beta_word_arguments_typed Sigma Gamma W X b B f y ass_r rho_r d_r right_beta) as [ass_r_type rho_r_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry ass_l_type))) as [a_type A_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry ass_r_type))) as [b_type B_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry chosen_type))) as [c_type d_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_l_type))) as [x_type e_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_r_type))) as [y_type f_type].
  exact (cancellation_typed Sigma Gamma W X a A e x c d y f B b ass_l rho_l d_l beta_l chosen beta_r d_r rho_r ass_r compat square compat_eq square_eq
    W_type X_type a_type A_type e_type x_type c_type d_type y_type f_type B_type b_type ass_l_type rho_l_type d_l_type beta_l_type chosen_type
    beta_r_type d_r_type rho_r_type ass_r_type compat_type square_type compat_eq_type square_eq_type).
Qed.

Module ArrowSquare.
Module P := BundledPostBetaEndpoint.
Module B := BundledPostBetaEndpointCancellation.BundledBeta.
Module N := BundledPullbackSquareEndpointNormalization.Square.
Module R := PullbackLiftEndpointCompatibilityReadout.ArrowReadout.
Module L := PullbackLiftCylinderAgreement.
Module G := LiftCylinderCompatibilityEndpoint.

Section Lift.
Context (variance : sign) (side : side) (W E S X p t a b z w h : tm) (which : bool).
Local Definition g_E := R.g_E W E S X p t a.
Local Definition t_E := R.t_E W E S X p t b.
Local Definition g_S := R.g_S W E S X p t a.
Local Definition t_S := R.t_S W E S X p t b.
Local Definition m := G.m variance side W E g_E t_E z.
Local Definition n := G.n variance side W S g_S t_S w.
Local Definition agreement := R.compat variance side W E S X p t a b z w h.
Local Definition left := B.G side W E X m p which.
Local Definition left_assoc := B.H side W E X m p which.
Local Definition left_image := R.left_origin variance side W E S X p t a b z which.
Local Definition left_cast := B.d_c side W E X m p which.
Local Definition left_eval := R.left_stop variance W E S X p t a b which.
Local Definition left_eval_beta := G.l_beta variance side W E X g_E
  t_E z p which.
Local Definition left_post := B.C side W E X m p which.
Local Definition left_rho := B.postevaluated side W E X m p which.
Local Definition left_assoc_path := B.associa side W E X m p which.
Local Definition right := B.G side W S X n t which.
Local Definition right_assoc := B.H side W S X n t which.
Local Definition right_image := R.right_origin variance side W E S X p t a b w which.
Local Definition right_cast := B.d_c side W S X n t which.
Local Definition right_eval := R.right_stop variance W E S X p t a b which.
Local Definition right_eval_beta := G.r_beta variance side W S X g_S
  t_S w t which.
Local Definition right_post := B.C side W S X n t which.
Local Definition right_rho := B.postevaluated side W S X n t which.
Local Definition right_assoc_path := B.associa side W S X n t which.
Local Definition chosen := R.readout variance W E S X p t a b which.
Local Definition compat := CylinderEndpointProjection.evaluated_equation side W I_ X
  (CylinderEndpointProjection.binary_post side W E X m p) (CylinderEndpointProjection.binary_post side W S X n t)
  agreement (Iend which).
Local Definition square := N.square_end W E S X p t m n agreement side which.
Local Definition compat_eq := R.pullback_arrow_endpoint_compatibility_readout variance side W E S X p t a b z w h which.
Local Definition square_eq := N.bundled_pullback_square_endpoint_normalization W E S X p t m n agreement side which.

Definition bundled_arrow_square_endpoint_cancellation :=
  cancellation W X left left_assoc left_post left_image left_eval right_eval right_image right_post right_assoc right
    left_assoc_path left_rho left_cast left_eval_beta chosen right_eval_beta right_cast right_rho right_assoc_path compat square compat_eq square_eq.
Definition bundled_arrow_square_endpoint_cancellation_type :=
  normalized_restriction_type W X left left_assoc left_post left_eval right_eval right_post right_assoc right
    left_assoc_path left_rho left_eval_beta chosen right_eval_beta right_rho right_assoc_path square.

Local Lemma interval_map_eval_shape T f c Y :
  CylinderEndpointProjection.evaluate side W I_ Y (CylinderPostcomposition.post side W I_ T Y f c) (Iend which) =
  pullback_cylinder_end side W Y (CylinderEndpointProjection.binary_post side W T Y f c) which.
Proof.
  change CylinderEndpointProjection.evaluate with CylinderPostcomposition.eval.
  now rewrite CanonicalCylinderPostcomposition.interval_eval_shape, CanonicalCylinderPostcomposition.interval_post_shape.
Qed.

Local Lemma left_image_shape : B.c side W E X m p which = left_image.
Proof.
  exact (interval_map_eval_shape E m p X).
Qed.

Local Lemma right_image_shape : B.c side W S X n t which = right_image.
Proof.
  exact (interval_map_eval_shape S n t X).
Qed.

Local Lemma compat_shape : N.compat_end W E S X p t m n agreement side which = compat.
Proof.
  unfold N.compat_end, N.ap, N.pt, N.left_post, N.right_post, P.right, P.post, compat.
  rewrite !CanonicalCylinderPostcomposition.interval_post_shape.
  reflexivity.
Qed.

Local Lemma square_normalization_type_shape :
  N.bundled_pullback_square_endpoint_normalization_type W E S X p t m n agreement side which =
  eqq W X left_assoc right_assoc square
    (square_word W X left left_assoc left_post left_image right_image right_post right_assoc right left_assoc_path left_rho left_cast
      right_assoc_path right_rho right_cast compat).
Proof.
  unfold N.bundled_pullback_square_endpoint_normalization_type, BundledPullbackSquareEndpointNormalization.normalization_type,
    N.normal_left, N.normal_right, N.post_beta_word, N.at_left_post, N.at_right_post, square_word, post_beta_word.
  rewrite left_image_shape, right_image_shape, compat_shape.
  unfold N.at_left, N.at_right, left_assoc, right_assoc, left, right, left_post, right_post, left_assoc_path, right_assoc_path,
    left_rho, right_rho, left_cast, right_cast.
  reflexivity.
Qed.

Local Lemma left_post_shape :
  G.l_X variance side W E X g_E t_E
    z p which = left_post.
Proof.
  unfold G.l_X, G.ev, left_post, B.C, B.M, B.ev, B.I, B.at_end.
  rewrite CanonicalCylinderPostcomposition.interval_eval_shape.
  reflexivity.
Qed.

Local Lemma right_post_shape :
  G.r_X variance side W S X g_S t_S
    w t which = right_post.
Proof.
  unfold G.r_X, G.ev, right_post, B.C, B.M, B.ev, B.I, B.at_end.
  rewrite CanonicalCylinderPostcomposition.interval_eval_shape.
  reflexivity.
Qed.

Local Lemma readout_actual_shape : R.actual variance side W E S X p t a b z w h which = compat.
Proof.
  unfold R.actual, G.compat_at, G.m_post, G.n_post, G.compat, compat, agreement, m, n.
  reflexivity.
Qed.

Local Lemma compatibility_readout_type_shape :
  R.pullback_arrow_endpoint_compatibility_readout_type variance side W E S X p t a b z w h which =
  eqq W X left_image right_image compat
    (compat_word W X left_image left_post left_eval right_eval right_post right_image left_cast right_cast left_eval_beta right_eval_beta chosen).
Proof.
  unfold R.pullback_arrow_endpoint_compatibility_readout_type, R.pullback_arrow_endpoint_compatibility_readout_word,
    R.left_branch, R.right_branch.
  change (R.g_E W E S X p t a) with g_E.
  change (R.t_E W E S X p t b) with t_E.
  change (R.g_S W E S X p t a) with g_S.
  change (R.t_S W E S X p t b) with t_S.
  rewrite readout_actual_shape, left_post_shape, right_post_shape.

  unfold compat_word, left_image, right_image, left_eval, right_eval, chosen, chain,
    left_cast, right_cast, left_eval_beta, right_eval_beta,
    B.d_c, B.I, B.at_end, G.l_postcast, G.r_postcast.
  reflexivity.
Qed.

Local Opaque cancellation cylinder_endpoint_chain thenm eqq.
Theorem bundled_arrow_square_endpoint_cancellation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma m (maps (P.inputs side W) E)) -> derivable Sigma (j_tm Gamma n (maps (P.inputs side W) S)) ->
  derivable Sigma (j_tm Gamma agreement (PullbackLiftCylinderAgreement.agrees variance side W E S X g_E t_E g_S t_S z w p t)) ->
  derivable Sigma (j_tm Gamma (N.R.square W E S X p t m n agreement side)
    (eqm (N.R.tensor W side) X (N.R.left W E X p m side) (N.R.right W S X t n side))) ->
  derivable Sigma (j_tm Gamma bundled_arrow_square_endpoint_cancellation bundled_arrow_square_endpoint_cancellation_type).
Proof.
  intros registry W_type E_type S_type X_type p_type t_type m_type n_type agreement_type square_type.
  assert (binary_type : derivable Sigma (j_tm Gamma agreement (eqT (maps (P.inputs side W) X)
    (P.right side W E X m p) (P.right side W S X n t)))).
  { unfold P.right, P.post, P.inputs, PullbackLiftCylinderAgreement.agrees in *.
    rewrite !CanonicalCylinderPostcomposition.interval_post_shape.
    unfold m, n.
    destruct side; exact agreement_type. }
  pose proof (N.bundled_pullback_square_endpoint_normalization_typed W E S X p t m n agreement side which Sigma Gamma
    registry W_type E_type S_type X_type m_type n_type p_type t_type binary_type square_type) as h_square.
  pose proof (R.pullback_arrow_endpoint_compatibility_readout_typed variance side W E S X p t a b z w h which Sigma Gamma
    registry W_type X_type agreement_type) as h_compat.
  rewrite square_normalization_type_shape in h_square.
  rewrite compatibility_readout_type_shape in h_compat.
  exact (cancellation_from_squares_typed Sigma Gamma W X left left_assoc left_post left_image left_eval right_eval right_image right_post
    right_assoc right left_assoc_path left_rho left_cast left_eval_beta chosen right_eval_beta right_cast right_rho right_assoc_path compat
    square compat_eq square_eq registry W_type X_type h_compat h_square).
Qed.
End Lift.
End ArrowSquare.
