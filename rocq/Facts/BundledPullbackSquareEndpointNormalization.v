(* The ordinary bundled square restricts to the binary compatibility between the computed projection paths. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation BundledCylinderPullback BundledPostBetaEndpoint
  BundledPostBetaEndpointCancellation BundledPullbackEndpointEta BundledPullbackPlanarEndpointEta BundledPullbackSquareEndpoint CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping
  CylinderEndpointBinaryChain CylinderEndpointProjection CylinderEvaluationPostcomposition CylinderPostcomposition DirectedPullbackCylinder OrderedTensorEtaEndpoint OrderedTensorPlanarEndpointEta PlanarEtaPathCancellation
  Presupposition PullbackLiftCylinderLegs ResultTypeFormation RunSound SubstitutionJudgment TensorUnit TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.

Local Definition prepend W X a b c post leg := chain W X a b c (reverse W X b a post) leg.
Local Definition square_word W X a b d e post composite right :=
  chain W X a d e (prepend W X a b d post composite) (reverse W X e d right).
Local Definition normalization_type W X a c d e left right compatible square :=
  eqq W X a e square (chain W X a d e (chain W X a c d left compatible) (reverse W X e d right)).
Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 3) (v 5); eqm (v 0) (v 1) (v 6) (v 5); eqm (v 0) (v 1) (v 2) (v 4);
   eqm (v 0) (v 1) (v 6) (v 5); eqm (v 0) (v 1) (v 2) (v 6);
   eqq (v 0) (v 1) (v 3) (v 5) (v 10) (chain (v 0) (v 1) (v 3) (v 4) (v 5) (v 8) (v 9));
   eqq (v 0) (v 1) (v 2) (v 4) (prepend (v 0) (v 1) (v 2) (v 3) (v 4) (v 7) (v 8)) (v 12);
   eqq (v 0) (v 1) (v 6) (v 5) (v 11) (v 13);
   eqq (v 0) (v 1) (v 2) (v 6) (v 14) (square_word (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 10) (v 11))].
Local Definition normalization W X a b c d e post l compat comp right normal_l normal_r square comp_eq l_eq r_eq square_eq :=
  gencoh parameters (normalization_type (v 0) (v 1) (v 2) (v 4) (v 5) (v 6) (v 12) (v 13) (v 9) (v 14))
    [W; X; a; b; c; d; e; post; l; compat; comp; right; normal_l; normal_r; square; comp_eq; l_eq; r_eq; square_eq].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma normalization_typed Sigma Gamma W X a b c d e post l compat comp right normal_l normal_r square comp_eq l_eq r_eq square_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma c (mapT W X)) -> derivable Sigma (j_tm Gamma d (mapT W X)) -> derivable Sigma (j_tm Gamma e (mapT W X)) ->
  derivable Sigma (j_tm Gamma post (eqm W X b a)) -> derivable Sigma (j_tm Gamma l (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma compat (eqm W X c d)) -> derivable Sigma (j_tm Gamma comp (eqm W X b d)) ->
  derivable Sigma (j_tm Gamma right (eqm W X e d)) -> derivable Sigma (j_tm Gamma normal_l (eqm W X a c)) ->
  derivable Sigma (j_tm Gamma normal_r (eqm W X e d)) -> derivable Sigma (j_tm Gamma square (eqm W X a e)) ->
  derivable Sigma (j_tm Gamma comp_eq (eqq W X b d comp (chain W X b c d l compat))) ->
  derivable Sigma (j_tm Gamma l_eq (eqq W X a c (prepend W X a b c post l) normal_l)) ->
  derivable Sigma (j_tm Gamma r_eq (eqq W X e d right normal_r)) ->
  derivable Sigma (j_tm Gamma square_eq (eqq W X a e square (square_word W X a b d e post comp right))) ->
  derivable Sigma (j_tm Gamma (normalization W X a b c d e post l compat comp right normal_l normal_r square comp_eq l_eq r_eq square_eq)
    (normalization_type W X a c d e normal_l normal_r compat square)).
Proof.
  intros W_type X_type a_type b_type c_type d_type e_type post_type l_type compat_type comp_type right_type
    normal_l_type normal_r_type square_type comp_eq_type l_eq_type r_eq_type square_eq_type.
  set (D := tel_ctx parameters).
  set (C := normalization_type (v 18) (v 17) (v 16) (v 14) (v 13) (v 12) (v 6) (v 5) (v 9) (v 4)).
  set (args := [square_eq; r_eq; l_eq; comp_eq; square; normal_r; normal_l; right; comp; compat; l; post; e; d; c; b; a; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma); apply derivable_registry_extension.
    now apply (run_sound [] 70 [] _ empty_context); vm_compute. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 63); vm_compute; reflexivity|].
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Module Square.
Module P := BundledPostBetaEndpoint.
Module B := BundledPostBetaEndpointCancellation.BundledBeta.
Module R := BundledPullbackSquareEndpoint.

Definition post_beta_word side W E X m p which :=
  let G := B.G side W E X m p which in let H := B.H side W E X m p which in
  let C := B.C side W E X m p which in let c := B.c side W E X m p which in
  chain W X H C c
    (chain W X H G C (reverse W X G H (B.associa side W E X m p which)) (B.postevaluated side W E X m p which))
    (reverse W X c C (B.d_c side W E X m p which)).

Section Cone.
Context (W E S X p t m n compat : tm) (side : side) (which : bool).
Local Definition inputs := P.inputs side W.
Local Definition A := P.A side W.
Local Definition B0 := P.B side W.
Local Definition V := R.tensor W side.
Local Definition left_planar := P.left side W E X m p.
Local Definition left_post := P.right side W E X m p.
Local Definition right_post := P.right side W S X n t.
Local Definition left_beta := bundled_binary_post_beta A B0 E X m p.
Local Definition left_comp := CylinderEndpointBinaryChain.binary_chain side W I_ X left_planar left_post right_post left_beta compat.
Local Definition pt := Iend which.
Local Definition ev := fun f => CylinderEndpointProjection.evaluate side W I_ X f pt.
Local Definition ap := fun f r h => CylinderEndpointProjection.evaluated_equation side W I_ X f r h pt.
Local Definition at_left := B.H side W E X m p which.
Local Definition at_planar := B.b side W E X m p which.
Local Definition at_left_post := B.c side W E X m p which.
Local Definition at_right_post := B.c side W S X n t which.
Local Definition at_right := B.H side W S X n t which.
Local Definition left_cast := B.d_b side W E X m p which.
Local Definition l := B.beta side W E X m p which.
Local Definition compat_end := ap left_post right_post compat.
Local Definition comp_end := ap left_planar right_post left_comp.
Local Definition right_path := prepend W X at_right (B.b side W S X n t which) at_right_post
  (B.d_b side W S X n t which) (B.beta side W S X n t which).
Local Definition normal_left := post_beta_word side W E X m p which.
Local Definition normal_right := post_beta_word side W S X n t which.
Local Definition square_end := R.square_end W E S X p t m n compat side which.
Local Definition comp_eq := cylinder_endpoint_binary_chain side W I_ X left_planar left_post right_post left_beta compat pt.
Local Definition left_eq := B.bundled_post_beta_endpoint_cancellation side W E X m p which.
Local Definition right_eq := B.bundled_post_beta_endpoint_cancellation side W S X n t which.
Local Definition square_eq := bundled_pullback_square_endpoint W E S X p t m n compat side which.

Definition bundled_pullback_square_endpoint_normalization :=
  normalization W X at_left at_planar at_left_post at_right_post at_right left_cast l compat_end comp_end right_path
    normal_left normal_right square_end comp_eq left_eq right_eq square_eq.
Definition bundled_pullback_square_endpoint_normalization_type :=
  normalization_type W X at_left at_left_post at_right_post at_right normal_left normal_right compat_end square_end.

Local Opaque normalization thenm wh eqq cylinder_endpoint_chain bundled_binary_post_beta bundled_binary_pullback_square.
Theorem bundled_pullback_square_endpoint_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (maps inputs E)) -> derivable Sigma (j_tm Gamma n (maps inputs S)) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma compat (eqT (maps inputs X) left_post right_post)) ->
  derivable Sigma (j_tm Gamma (R.square W E S X p t m n compat side)
    (eqm V X (R.left W E X p m side) (R.right W S X t n side))) ->
  derivable Sigma (j_tm Gamma bundled_pullback_square_endpoint_normalization bundled_pullback_square_endpoint_normalization_type).
Proof.
  intros registry W_type E_type S_type X_type m_type n_type p_type t_type compat_type square_type.
  destruct (free_arrow_typed Sigma Gamma (term_context _ _ _ _ W_type)) as (I_type & endpoints & _).
  assert (shape : [A; B0] = inputs).
  { unfold A, B0, P.A, P.B, inputs, P.inputs, PullbackLiftCylinderLegs.side_inputs, CylinderEndpointProjection.shape.
    now destruct side. }
  assert (A_type : derivable Sigma (j_tm Gamma A star)).
  { unfold A, P.A, PullbackLiftCylinderLegs.side_inputs. destruct side; assumption. }
  assert (B_type : derivable Sigma (j_tm Gamma B0 star)).
  { unfold B0, P.B, PullbackLiftCylinderLegs.side_inputs. destruct side; assumption. }
  assert (m_binary : derivable Sigma (j_tm Gamma m (maps [A; B0] E))) by now rewrite shape.
  pose proof (bundled_binary_post_beta_typed Sigma Gamma A B0 E X m p
    registry A_type B_type E_type X_type m_binary p_type) as left_beta_type.
  assert (post_shape : forall T U f r, CylinderPostcomposition.post side W I_ T U f r = binary_comp A B0 T U f r).
  { unfold A, B0, P.A, P.B, PullbackLiftCylinderLegs.side_inputs. now destruct side. }
  assert (l_checked : derivable Sigma (j_tm Gamma left_beta (eqT (maps [A; B0] X) left_planar left_post))).
  { unfold left_planar, left_post, P.left, P.right, P.post. now rewrite !post_shape. }
  rewrite shape in l_checked.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry l_checked))) as [planar_type mpost_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry compat_type))) as [_ npost_type].
  pose proof (cylinder_endpoint_binary_chain_typed side W I_ X left_planar left_post right_post left_beta compat pt Sigma Gamma
    registry W_type I_type X_type planar_type mpost_type npost_type l_checked compat_type (endpoints which)) as chain_type.
  pose proof (B.bundled_post_beta_endpoint_cancellation_typed side W E X m p which Sigma Gamma
    registry W_type E_type X_type m_type p_type) as left_eq_type.
  pose proof (B.bundled_post_beta_endpoint_cancellation_typed side W S X n t which Sigma Gamma
    registry W_type S_type X_type n_type t_type) as right_eq_type.
  assert (target_shape : right_post = R.target W S X t n side).
  { unfold right_post, P.right, P.post, R.target, BundledPullbackPlanarEndpointEta.target, BundledPullbackEndpointEta.n_X.
    apply CanonicalCylinderPostcomposition.interval_post_shape. }
  assert (source_shape : inputs = R.inputs W side).
  { unfold inputs, P.inputs, R.inputs, CylinderEndpointProjection.shape, cylinder_inputs, cylinder_before, cylinder_after.
    now destruct side. }
  pose proof npost_type as normalized_npost.
  change (derivable Sigma (j_tm Gamma right_post (maps inputs X))) in normalized_npost.
  rewrite target_shape, source_shape in normalized_npost.
  pose proof (bundled_pullback_square_endpoint_typed W E S X p t m n compat side which Sigma Gamma
    registry W_type X_type normalized_npost square_type) as square_eq_type.
  assert (left_planar_shape : ev left_planar = at_planar).
  { unfold ev, left_planar, at_planar, B.b, B.ev, B.I, B.at_end, B.left, pt.
    exact eq_refl. }
  assert (left_post_shape : ev left_post = at_left_post).
  { unfold ev, left_post, at_left_post, B.c, B.ev, B.I, B.at_end, B.right, pt.
    exact eq_refl. }
  assert (right_post_shape : ev right_post = at_right_post).
  { unfold ev, right_post, at_right_post, B.c, B.ev, B.I, B.at_end, B.right, pt.
    exact eq_refl. }
  assert (left_beta_shape : ap left_planar left_post left_beta = l).
  { unfold ap, left_planar, left_post, left_beta, l, B.beta, B.ap, B.I, B.at_end, B.left, B.right, B.A0, B.B0, pt. reflexivity. }
  change (derivable Sigma (j_tm Gamma comp_eq (eqq W X (ev left_planar) (ev right_post) comp_end
    (chain W X (ev left_planar) (ev left_post) (ev right_post) (ap left_planar left_post left_beta) compat_end)))) in chain_type.
  rewrite left_planar_shape, left_post_shape, right_post_shape, left_beta_shape in chain_type.
  change (derivable Sigma (j_tm Gamma left_eq
    (eqq W X at_left at_left_post (prepend W X at_left at_planar at_left_post left_cast l) normal_left))) in left_eq_type.
  change (derivable Sigma (j_tm Gamma right_eq (eqq W X at_right at_right_post right_path normal_right))) in right_eq_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry chain_type))) as [comp_type chain_path].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X at_planar at_left_post at_right_post l compat_end
    chain_path) as [l_type compatible_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry left_eq_type))) as [left_path normal_left_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X at_left at_planar at_left_post
    (reverse W X at_planar at_left left_cast) l left_path) as [inverse_type _].
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X at_planar at_left left_cast inverse_type)
    as cast_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry right_eq_type)))
    as [right_path_type normal_right_type].
  assert (square_eq_shape : bundled_pullback_square_endpoint_type W E S X p t m n compat side which =
    eqq W X at_left at_right square_end (square_word W X at_left at_planar at_right_post at_right left_cast comp_end right_path)).
  { unfold at_left, at_right, at_planar, at_right_post, square_end, left_cast, comp_end, right_path,
      ap, left_planar, left_post, right_post, left_comp, left_beta, A, B0, pt.
    cbv beta iota zeta delta
      [at_left at_right at_planar at_right_post square_end left_cast comp_end right_path ap
       left_planar left_post right_post left_comp left_beta A B0 pt
       bundled_pullback_square_endpoint_type R.left_end R.right_end R.target_end R.left_path R.right_path
       R.left_beta R.right_beta R.chain R.reverse
       R.gen_end R.tensor R.inputs R.left R.right R.target
       B.H B.d_b B.b B.c B.beta B.V B.ev B.g B.f B.left B.right B.at_end B.ap B.A0 B.B0 B.I
       P.left P.right P.post P.generator P.f P.V P.A P.B
       BundledPullbackPlanarEndpointEta.target BundledPullbackEndpointEta.ss BundledPullbackEndpointEta.V
       BundledPullbackEndpointEta.generator BundledPullbackEndpointEta.left BundledPullbackEndpointEta.right
       BundledPullbackEndpointEta.left_planar BundledPullbackEndpointEta.right_planar BundledPullbackEndpointEta.n_X
       BundledPullbackEndpointEta.m_X BundledPullbackEndpointEta.A BundledPullbackEndpointEta.B
       PullbackLiftCylinderLegs.side_inputs
       OrderedTensorPlanarEndpointEta.planar_endpoint_beta PlanarEtaPathCancellation.planar_path
       OrderedTensorPlanarEndpointEta.at_planar OrderedTensorPlanarEndpointEta.at_map OrderedTensorPlanarEndpointEta.planar
       OrderedTensorPlanarEndpointEta.post_endpoint OrderedTensorPlanarEndpointEta.V OrderedTensorPlanarEndpointEta.generator
       OrderedTensorPlanarEndpointEta.eval OrderedTensorPlanarEndpointEta.ap OrderedTensorPlanarEndpointEta.ss
       OrderedTensorEtaEndpoint.planar OrderedTensorEtaEndpoint.gen_end OrderedTensorEtaEndpoint.tensor
       OrderedTensorEtaEndpoint.generator OrderedTensorEtaEndpoint.sources
       cylinder_inputs cylinder_before cylinder_after
       CylinderPostcomposition.post CylinderPostcomposition.shape CylinderEndpointProjection.binary_post CylinderEndpointBinaryChain.binary_chain
       CylinderPostcomposition.eval CylinderPostcomposition.cyl CylinderEndpointProjection.evaluate CylinderEndpointProjection.shape
       binary_comp map_cel app PlanarEtaPathCancellation.chain PlanarEtaPathCancellation.reverse
       square_word prepend chain reverse fst snd].
    destruct side;
    reflexivity. }
  rewrite square_eq_shape in square_eq_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry square_eq_type))) as [end_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry cast_type))) as [b_type a_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry compatible_type))) as [c_type d_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry right_path_type))) as [e_type _].
  exact (normalization_typed Sigma Gamma W X at_left at_planar at_left_post at_right_post at_right left_cast l compat_end comp_end right_path
    normal_left normal_right square_end comp_eq left_eq right_eq square_eq W_type X_type a_type b_type c_type d_type e_type
    cast_type l_type compatible_type comp_type right_path_type normal_left_type normal_right_type end_type
    chain_type left_eq_type right_eq_type square_eq_type).
Qed.
End Cone.
End Square.
