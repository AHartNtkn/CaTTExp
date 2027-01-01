From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping ChiPostReturnLoops ChiRestrictionEquation
  ChiRestrictionTermSubstitution ChiRightReturnFields ChiRightUnrestriction ChiTransportPostPrefixInverse
  ChiOutgoingTransportReturn ChiRightPrefixReturn ChiTriangleTransportCancellation.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationUnaryWhiskering GenericTemplateInstantiation
  Presupposition UnaryArrowTransport NamedTermSubstitution CylinderEvaluationPostcomposition ContractionReflexivityTyping Substitution PasteSubstitution PullbackConeBaseNaturality ProductProjectionTyping PullbackEndpointProjectionPasting PullbackConeCenterComputation
  SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment UnaryMapEquations.

(* The inverse prefix and outgoing-composition boundary in the right χ return. *)
Import ListNotations.

Local Lemma posted_type_substitution f W E A a l d X p :
  sub_ty f (ChiPostReturnLoops.posted_type W E A a l d X p) =
  ChiPostReturnLoops.posted_type (sub f W) (sub f E) (sub f A) (sub f a)
    (sub f l) (sub f d) (sub f X) (sub f p).
Proof.
  unfold ChiPostReturnLoops.posted_type. cbv zeta.
  rewrite subst_eqq, subst_reflT, SelfPullSubstitution.subst_mapT.
  unfold cylinder_endpoint_chain at 1 2.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  unfold PullbackEndpointProjectionPasting.post_path.
  rewrite !PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm.
  unfold ChiPostReturnLoops.back, cylinder_endpoint_chain.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  now rewrite reverse_map_equality_substitution.
Qed.

Local Lemma posted_loop_substitution f W E A a l d e X p :
  sub f (ChiPostReturnLoops.posted_loop W E A a l d e X p) =
  ChiPostReturnLoops.posted_loop (sub f W) (sub f E) (sub f A) (sub f a)
    (sub f l) (sub f d) (sub f e) (sub f X) (sub f p).
Proof. unfold ChiPostReturnLoops.posted_loop. rewrite subst_gencoh. reflexivity. Qed.

Section Return.
Context (variance : sign) (side : side) (W E X p T u u' ell V h t : tm).

Local Abbreviation path := PullbackEndpointProjectionPasting.post_path.

Local Definition s := thenm W V T t h.
Local Definition flat q := thenm W T E s q.
Local Definition nested q := thenm W V E t (thenm V T E h q).
Local Definition associate q := assoc3 W V T E t h q.
Local Definition reverse q := ChiRightReturnFields.back W T E s q (nested q) (associate q).
Local Definition preserved_identity q := path W T E q s s (reflT (mapT W T) s).
Local Definition identity_comparison q := PullbackConeCenterComputation.post_refl W T E q s.
Local Definition source_cancel q := ChiRightReturnFields.source_loop W T E s q (nested q) (associate q).
Local Definition source_compare q := source_comparison W T E s q (nested q) (associate q).

Local Definition posted_cancel q := ChiRightReturnFields.posted_loop W T E s q (nested q) (associate q) X p.
Local Definition compare_post_cancel q := posted_comparison W T E s q (nested q) (associate q) X p.

Local Definition original := ChiRightUnrestriction.original_prefix variance side W T E u u' ell s.
Local Definition restricted := ChiRightUnrestriction.restricted_prefix variance side W V T E t h u u' ell.
Local Definition forward_prefix := ChiRestrictionEquation.chi_precompose_comparison variance side W V T E t h u u' ell.


Definition inverse_compatibility :=
  post_prefix_inverse variance side W E (flat u) (nested u) (associate u) (preserved_identity u) (identity_comparison u)
    (flat u') (nested u') (associate u') (preserved_identity u') (identity_comparison u') X p
    restricted original forward_prefix (source_cancel u) (source_compare u) (source_cancel u') (source_compare u')
    (posted_cancel u) (compare_post_cancel u) (posted_cancel u') (compare_post_cancel u').

Local Opaque pre_lift_cell.
Local Strategy 1000 [thenm postc glue assoc3 PullbackLiftTotalArrow.move_lift_leg].

Theorem inverse_compatibility_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma inverse_compatibility
    (post_prefix_inverse_type variance side W E (flat u) (nested u) (associate u) (preserved_identity u)
      (flat u') (nested u') (associate u') (preserved_identity u') X p restricted original forward_prefix
      (source_cancel u) (source_cancel u') (posted_cancel u) (posted_cancel u'))).
Proof.
  intros registry W_type E_type X_type T_type V_type p_type u_type u'_type h_type t_type ell_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  assert (flat_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (flat q) (mapT W E))).
  { intros q q_type. exact (thenm_typed Sigma Gamma W T E s q W_type T_type E_type s_type q_type). }
  assert (nested_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (nested q) (mapT W E))).
  { intros q q_type.
    pose proof (thenm_typed Sigma Gamma V T E h q V_type T_type E_type h_type q_type) as inner.
    exact (thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type inner). }
  assert (assoc_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (associate q) (eqm W E (flat q) (nested q)))).
  { intros q q_type. exact (assoc3_typed Sigma Gamma W V T E t h q W_type V_type T_type E_type t_type h_type q_type). }
  assert (preserved_identity_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (preserved_identity q) (eqm W E (flat q) (flat q)))).
  { intros q q_type.
    pose proof (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type) as refl_s.
    exact (sphere_post_equation_typed Sigma Gamma W T E s s _ q registry
      W_type T_type E_type s_type s_type refl_s q_type). }
  assert (identity_comparison_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (identity_comparison q)
        (eqq W E (flat q) (flat q) (preserved_identity q) (reflT (mapT W E) (flat q))))).
  { intros q q_type. exact (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W T E q s
      W_type T_type E_type q_type s_type). }
  assert (source_cancel_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (source_cancel q) (source_type W E (flat q) (nested q) (associate q) (preserved_identity q)))).
  { intros q q_type. exact (ChiRightReturnFields.source_loop_typed Sigma Gamma W T E s q (nested q) (associate q)
      W_type T_type E_type s_type q_type (nested_type q q_type) (assoc_type q q_type)). }
  assert (source_compare_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (source_compare q) (source_comparison_type W T E s q (nested q) (associate q)))).
  { intros q q_type. exact (source_comparison_typed Sigma Gamma W T E s q (nested q) (associate q)
      W_type T_type E_type s_type q_type (nested_type q q_type) (assoc_type q q_type)). }
  assert (posted_cancel_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (posted_cancel q) (posted_type W E (flat q) (nested q) (associate q) (preserved_identity q) X p))).
  { intros q q_type. exact (ChiRightReturnFields.posted_loop_typed Sigma Gamma W T E s q (nested q) (associate q) X p
      W_type T_type E_type X_type s_type q_type p_type (nested_type q q_type) (assoc_type q q_type)). }
  assert (compare_post_cancel_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (compare_post_cancel q) (posted_comparison_type W T E s q (nested q) (associate q) X p))).
  { intros q q_type. exact (posted_comparison_typed Sigma Gamma W T E s q (nested q) (associate q) X p
      W_type T_type E_type X_type s_type q_type p_type (nested_type q q_type) (assoc_type q q_type)). }
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E s u u' ell
    registry W_type T_type E_type s_type u_type u'_type ell_type) as original_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as inner_u.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as inner_u'.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as inner_ell.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t _ _ _
    registry W_type V_type E_type t_type inner_u inner_u' inner_ell) as restricted_type.
  change (derivable Sigma (j_tm Gamma original (arrv variance side W E (flat u) (flat u')))) in original_type.
  change (derivable Sigma (j_tm Gamma restricted (arrv variance side W E (nested u) (nested u')))) in restricted_type.
  pose proof (ChiRightPrefixTransportTyping.right_precompose_prefix_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as forward_prefix_type.
  change (derivable Sigma (j_tm Gamma forward_prefix
    (moved_prefix_equality variance side W E (nested u) (nested u') (flat u) (flat u') (associate u) (associate u')
      restricted original))) in forward_prefix_type.
  unfold inverse_compatibility. apply post_prefix_inverse_typed.
  repeat (apply arguments_ext_iff; split; [|shelve]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
  Unshelve.
  1-4: cbn [tel_ctx ChiPostPrefixInverseFormation.parameters tel_ctx_from ChiPostReturnLoops.path_parameters app];
    lazymatch goal with |- derivable _ (j_tm _ _ ((lower_ty ?n ?A)[^ ?args])) =>
      let f := constr:(fun i => at_ args (n - 1 - i)) in
      unfold lower_ty; rewrite ren_ty_as_sub, (sub_ty_comp A _ _ f) by reflexivity
    end;
    rewrite ?subst_eqT, posted_type_substitution, ?posted_loop_substitution;
    cbn [sub tr_tm at_ nth Nat.sub].
  1: exact (compare_post_cancel_type u' u'_type).
  1: exact (posted_cancel_type u' u'_type).
  1: exact (compare_post_cancel_type u u_type).
  1: exact (posted_cancel_type u u_type).
  1: exact (source_compare_type u' u'_type).
  1: exact (source_cancel_type u' u'_type).
  1: exact (source_compare_type u u_type).
  1: exact (source_cancel_type u u_type).
  1: destruct variance, side; exact forward_prefix_type.
  1: destruct variance, side; exact original_type.
  1: destruct variance, side; exact restricted_type.
  1: exact (p_type).
  1: exact (X_type).
  1: exact (identity_comparison_type u' u'_type).
  1: exact (preserved_identity_type u' u'_type).
  1: exact (assoc_type u' u'_type).
  1: exact (nested_type u' u'_type).
  1: exact (flat_type u' u'_type).
  1: exact (identity_comparison_type u u_type).
  1: exact (preserved_identity_type u u_type).
  1: exact (assoc_type u u_type).
  1: exact (nested_type u u_type).
  1: exact (flat_type u u_type).
  1: exact (E_type).
  exact W_type.
Qed.

Context (z k : tm).

Local Abbreviation post := post_lift_cell.
Local Definition on q := thenm W E X q p.
Local Definition forward_path q := path W E X p (flat q) (nested q) (associate q).
Local Definition backward_path q := path W E X p (nested q) (flat q) (reverse q).
Local Definition backward_compare q := posted_reverse W T E s q (nested q) (associate q) X p.
Local Definition compare_base_cancel q := posted_cancellation W T E s q (nested q) (associate q) X p.
Local Definition unit := path W E X p z z (reflT (mapT W E) z).
Local Definition unit_compare := PullbackConeCenterComputation.post_refl W E X p z.
Local Definition cancel_unit := ChiRightReturnFields.posted_unit W E X p z.
Local Definition compare_cancel_unit := posted_unit_comparison W E X p z.

Local Definition backward_prefix := inverse_right_prefix variance side W V T E t h u u' ell.
Local Definition before := post variance side W E X (nested u) (nested u') restricted p.
Local Definition after := post variance side W E X (flat u) (flat u') original p.
Local Definition posted_forward := ChiRestrictionEquation.prefix_comparison variance side W E X p
  (nested u) (nested u') (flat u) (flat u') (associate u) (associate u') restricted original forward_prefix.
Local Definition posted_backward := ChiRestrictionEquation.prefix_comparison variance side W E X p
  (flat u) (flat u') (nested u) (nested u') (reverse u) (reverse u') original restricted backward_prefix.

Definition right_returned_composition_type :=
  outgoing_return_type variance side W X (on (flat u)) (on (nested u)) (forward_path u) (backward_path u)
    (on (flat u')) (on (nested u')) (forward_path u') (backward_path u') (on z) unit before after posted_forward k
    (posted_cancel u) (posted_cancel u') cancel_unit posted_backward.

Definition right_returned_composition :=
  outgoing_return variance side W X (on (flat u)) (on (nested u)) (forward_path u) (backward_path u) (backward_compare u)
    (on (flat u')) (on (nested u')) (forward_path u') (backward_path u') (backward_compare u') (on z) unit unit_compare
    before after posted_forward k (posted_cancel u) (compare_base_cancel u) (posted_cancel u') (compare_base_cancel u')
    cancel_unit compare_cancel_unit posted_backward inverse_compatibility.

Local Opaque pre_lift_cell post_lift_cell thenm assoc3 postc
  PullbackLiftTotalArrow.move_lift_leg reverse_transport_readout ChiRestrictionEquation.prefix_comparison.
Theorem right_returned_composition_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma z (mapT W E)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on (nested u')) (on z))) ->
  derivable Sigma (j_tm Gamma right_returned_composition right_returned_composition_type).
Proof.
  intros registry W_type E_type X_type T_type V_type p_type u_type u'_type h_type t_type ell_type z_type k_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  assert (flat_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (flat q) (mapT W E))).
  { intros q q_type. exact (thenm_typed Sigma Gamma W T E s q W_type T_type E_type s_type q_type). }
  assert (nested_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (nested q) (mapT W E))).
  { intros q q_type.
    pose proof (thenm_typed Sigma Gamma V T E h q V_type T_type E_type h_type q_type) as inner.
    exact (thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type inner). }
  assert (assoc_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (associate q) (eqm W E (flat q) (nested q)))).
  { intros q q_type. exact (assoc3_typed Sigma Gamma W V T E t h q W_type V_type T_type E_type t_type h_type q_type). }
  assert (source_cancel_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (source_cancel q) (source_type W E (flat q) (nested q) (associate q) (preserved_identity q)))).
  { intros q q_type. exact (ChiRightReturnFields.source_loop_typed Sigma Gamma W T E s q (nested q) (associate q)
      W_type T_type E_type s_type q_type (nested_type q q_type) (assoc_type q q_type)). }
  assert (posted_cancel_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (posted_cancel q) (posted_type W E (flat q) (nested q) (associate q) (preserved_identity q) X p))).
  { intros q q_type. exact (ChiRightReturnFields.posted_loop_typed Sigma Gamma W T E s q (nested q) (associate q) X p
      W_type T_type E_type X_type s_type q_type p_type (nested_type q q_type) (assoc_type q q_type)). }
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E s u u' ell
    registry W_type T_type E_type s_type u_type u'_type ell_type) as original_type.
  pose proof (thenm_typed Sigma Gamma V T E h u V_type T_type E_type h_type u_type) as inner_u.
  pose proof (thenm_typed Sigma Gamma V T E h u' V_type T_type E_type h_type u'_type) as inner_u'.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as inner_ell.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t _ _ _
    registry W_type V_type E_type t_type inner_u inner_u' inner_ell) as restricted_type.
  change (derivable Sigma (j_tm Gamma original (arrv variance side W E (flat u) (flat u')))) in original_type.
  change (derivable Sigma (j_tm Gamma restricted (arrv variance side W E (nested u) (nested u')))) in restricted_type.
  pose proof (ChiRightPrefixTransportTyping.right_precompose_prefix_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as forward_prefix_type.
  change (derivable Sigma (j_tm Gamma forward_prefix
    (moved_prefix_equality variance side W E (nested u) (nested u') (flat u) (flat u') (associate u) (associate u')
      restricted original))) in forward_prefix_type.
  pose proof (inverse_compatibility_typed Sigma Gamma
    registry W_type E_type X_type T_type V_type p_type u_type u'_type h_type t_type ell_type) as inverse_compatibility_type.
  assert (image_type : forall q, derivable Sigma (j_tm Gamma q (mapT W E)) ->
      derivable Sigma (j_tm Gamma (on q) (mapT W X))).
  { intros q q_type. exact (thenm_typed Sigma Gamma W E X q p W_type E_type X_type q_type p_type). }
  assert (reverse_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (reverse q) (eqm W E (nested q) (flat q)))).
  { intros q q_type.
    exact (ChiRightReturnFields.back_typed Sigma Gamma W T E s q (nested q) (associate q)
      registry W_type T_type E_type s_type q_type (nested_type q q_type) (assoc_type q q_type)). }
  assert (forward_path_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (forward_path q) (eqm W X (on (flat q)) (on (nested q))))).
  { intros q q_type.
    exact (sphere_post_equation_typed Sigma Gamma W E X (flat q) (nested q) (associate q) p
      registry W_type E_type X_type (flat_type q q_type) (nested_type q q_type) (assoc_type q q_type) p_type). }
  assert (backward_path_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (backward_path q) (eqm W X (on (nested q)) (on (flat q))))).
  { intros q q_type.
    exact (sphere_post_equation_typed Sigma Gamma W E X (nested q) (flat q) (reverse q) p
      registry W_type E_type X_type (nested_type q q_type) (flat_type q q_type) (reverse_type q q_type) p_type). }
  assert (backward_compare_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (backward_compare q)
        (posted_reverse_type W T E s q (nested q) (associate q) X p))).
  { intros q q_type. exact (posted_reverse_typed Sigma Gamma W T E s q (nested q) (associate q) X p
      W_type T_type E_type X_type s_type q_type p_type (nested_type q q_type) (assoc_type q q_type)). }
  assert (compare_base_cancel_type : forall q, derivable Sigma (j_tm Gamma q (mapT T E)) ->
      derivable Sigma (j_tm Gamma (compare_base_cancel q)
        (posted_cancellation_type W T E s q (nested q) (associate q) X p))).
  { intros q q_type. exact (posted_cancellation_typed Sigma Gamma W T E s q (nested q) (associate q) X p
      W_type T_type E_type X_type s_type q_type p_type (nested_type q q_type) (assoc_type q q_type)). }
  pose proof (unary_map_refl_typed Sigma Gamma W E z W_type E_type z_type) as z_refl.
  pose proof (sphere_post_equation_typed Sigma Gamma W E X z z _ p
    registry W_type E_type X_type z_type z_type z_refl p_type) as unit_type.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E X p z W_type E_type X_type p_type z_type)
    as unit_compare_type.
  pose proof (ChiRightReturnFields.posted_unit_typed Sigma Gamma W E X p z W_type E_type X_type p_type z_type)
    as cancel_unit_type.
  pose proof (posted_unit_comparison_typed Sigma Gamma W E X p z W_type E_type X_type p_type z_type)
    as compare_cancel_unit_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X (nested u) (nested u') restricted p
    registry W_type E_type X_type (nested_type u u_type) (nested_type u' u'_type) restricted_type p_type) as before_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E X (flat u) (flat u') original p
    registry W_type E_type X_type (flat_type u u_type) (flat_type u' u'_type) original_type p_type) as after_type.
  pose proof (right_prefix_face_typed Sigma Gamma variance side W E X p (nested u) (nested u') (flat u) (flat u')
    (associate u) (associate u') restricted original forward_prefix registry W_type E_type X_type p_type
    (nested_type u u_type) (nested_type u' u'_type) (flat_type u u_type) (flat_type u' u'_type)
    (assoc_type u u_type) (assoc_type u' u'_type) restricted_type original_type forward_prefix_type) as posted_forward_type.
  pose proof (reverse_transport_readout_typed variance side W E (flat u) (flat u') (nested u) (nested u')
    (reverse u) (reverse u') (associate u) (associate u') restricted original forward_prefix
    (source_cancel u) (source_cancel u') Sigma Gamma registry W_type E_type (flat_type u u_type) (flat_type u' u'_type)
    (nested_type u u_type) (nested_type u' u'_type) (reverse_type u u_type) (reverse_type u' u'_type)
    (assoc_type u u_type) (assoc_type u' u'_type) restricted_type forward_prefix_type
    (source_cancel_type u u_type) (source_cancel_type u' u'_type)) as backward_prefix_type.
  pose proof (right_prefix_face_typed Sigma Gamma variance side W E X p (flat u) (flat u') (nested u) (nested u')
    (reverse u) (reverse u') original restricted backward_prefix registry W_type E_type X_type p_type
    (flat_type u u_type) (flat_type u' u'_type) (nested_type u u_type) (nested_type u' u'_type)
    (reverse_type u u_type) (reverse_type u' u'_type) original_type restricted_type backward_prefix_type) as posted_backward_type.
  with_strategy opaque [ChiRestrictionEquation.prefix_comparison PullbackLiftTotalArrow.move_lift_leg post_lift_cell postc thenm]
  change (derivable Sigma (j_tm Gamma posted_forward
    (moved_prefix_equality variance side W X (on (nested u)) (on (nested u')) (on (flat u)) (on (flat u'))
      (forward_path u) (forward_path u') before after))) in posted_forward_type.
  with_strategy opaque [ChiRestrictionEquation.prefix_comparison PullbackLiftTotalArrow.move_lift_leg post_lift_cell postc thenm]
  change (derivable Sigma (j_tm Gamma posted_backward
    (moved_prefix_equality variance side W X (on (flat u)) (on (flat u')) (on (nested u)) (on (nested u'))
      (backward_path u) (backward_path u') after before))) in posted_backward_type.
  with_strategy opaque [reverse_transport_readout PullbackLiftTotalArrow.move_lift_leg
    ChiRestrictionEquation.prefix_comparison post_lift_cell postc thenm assoc3]
  change (derivable Sigma (j_tm Gamma inverse_compatibility
    (eqT (moved_prefix_equality variance side W X (on (flat u)) (on (flat u')) (on (nested u)) (on (nested u'))
      (backward_path u) (backward_path u') after before) posted_backward
      (reverse_transport_readout variance side W X (on (flat u)) (on (flat u')) (on (nested u)) (on (nested u'))
        (backward_path u) (backward_path u') (forward_path u) (forward_path u') before after posted_forward
        (posted_cancel u) (posted_cancel u'))))) in inverse_compatibility_type.
  change (derivable Sigma (j_tm Gamma before (arrv variance side W X (on (nested u)) (on (nested u'))))) in before_type.
  change (derivable Sigma (j_tm Gamma after (arrv variance side W X (on (flat u)) (on (flat u'))))) in after_type.
  unfold right_returned_composition, right_returned_composition_type.
  with_strategy opaque [reverse_transport_readout PullbackLiftTotalArrow.move_lift_leg
    ChiRestrictionEquation.prefix_comparison post_lift_cell postc thenm assoc3]
  exact (outgoing_return_from_entries Sigma Gamma variance side W X (on (flat u)) (on (nested u))
    (forward_path u) (backward_path u) (backward_compare u)
    (on (flat u')) (on (nested u')) (forward_path u') (backward_path u') (backward_compare u') (on z) unit unit_compare
    before after posted_forward k (posted_cancel u) (compare_base_cancel u) (posted_cancel u') (compare_base_cancel u')
    cancel_unit compare_cancel_unit posted_backward inverse_compatibility
    W_type X_type (image_type _ (flat_type u u_type)) (image_type _ (nested_type u u_type))
    (image_type _ (flat_type u' u'_type)) (image_type _ (nested_type u' u'_type)) (image_type z z_type)
    (forward_path_type u u_type) (backward_path_type u u_type)
    (forward_path_type u' u'_type) (backward_path_type u' u'_type)
    (backward_compare_type u u_type) (backward_compare_type u' u'_type) unit_type unit_compare_type
    before_type after_type k_type posted_forward_type posted_backward_type
    (posted_cancel_type u u_type) (compare_base_cancel_type u u_type)
    (posted_cancel_type u' u'_type) (compare_base_cancel_type u' u'_type)
    cancel_unit_type compare_cancel_unit_type inverse_compatibility_type).
Qed.
End Return.
