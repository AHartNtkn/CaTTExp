From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* Posting the inverse prefix of the right χ return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationUnaryWhiskering GenericTemplateInstantiation Presupposition ProductProjectionTyping PullbackEndpointProjectionPasting
  PullbackConeCenterComputation SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment UnaryMapEquations.
From CaTTExp.Derived Require Import ChiPostReturnLoops
  ChiRestrictionEquation ChiRestrictionTermSubstitution ChiRightReturnFields ChiRightUnrestriction
  ChiTransportPostPrefixInverse.
Import ListNotations.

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
  1: with_strategy opaque [thenm postc] exact (compare_post_cancel_type u' u'_type).
  1: with_strategy opaque [thenm postc] exact (posted_cancel_type u' u'_type).
  1: with_strategy opaque [thenm postc] exact (compare_post_cancel_type u u_type).
  1: with_strategy opaque [thenm postc] exact (posted_cancel_type u u_type).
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
End Return.
