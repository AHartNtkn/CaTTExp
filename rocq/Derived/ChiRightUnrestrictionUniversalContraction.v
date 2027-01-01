From CaTTExp.Derived Require Import ChiRightEquationTransport ChiRightIdentityActualCone
  ChiRightPrefixTransportTyping ChiConeStructures ChiForwardNaturality ChiOutgoingTransportReturn
  ChiRightIdentityPairBoundary ChiRightIdentityPrefixBoundarySyntax ChiRightIdentityPrefixBoundary
  ChiRightIdentityPrefixFaces ChiRightOutgoingFinish ChiRightNormalizedPairAccumulation
  ChiRightPrecomposePairReadout ChiRightPrecomposeDirected ChiRightPrecomposeNormalization
  ChiRightPrecomposeNormalizationInstance ChiRightConeNormalizationStep ChiRightConeLiftEquality
  ChiRightConeRebase ChiDirectedEquationRebase ChiRightIdentityConeNormalization ChiRightIdentityGeometry
  ChiRightRestrictionPoint LastMapNaturality ChiRightIdentityJoin ChiRightIdentityLeftBoundary
  ChiRightIdentityOutgoing ChiRightMoveConePaste ChiRightNormalizationFinish ChiRightNormalizationReadout
  ChiRightTotalEquationExplicit ChiRightTotalRebaseUnit ChiRightUnrestriction ChiRestrictionEquation
  ChiTransportedEquationReflexivity ChiRightConeTyping ChiRestrictionCoordinates ChiRightCanonicalCoordinate
  ChiRightFirstArrowReadout ChiRightRestriction ChiRightUnrestrictionCarriedEquation
  ChiRightUnrestrictionMorphismContraction ChiRightUnrestrictionMorphismPointAssembly
  ChiRightUnrestrictionOfMap ChiRightUnrestrictionPullbackUnit ChiRightUnrestrictionSection
  ChiRightUnrestrictionIdentityAtCone ChiRightUnrestrictionMorphismPoint
  ChiRightUnrestrictionWhiskeredEquation ChiRightConePrecomposition ChiRightConePrecompositionInput
  ChiRightRestrictionNaturality ChiSourceChange.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DisplaySignatureFields CylinderEvaluationPostcomposition
  CanonicalCylinderPostcomposition ContractionReflexivityTyping FibrationUnaryWhiskering
  DirectedArrowEquality LaxCommaProjectionTransport LiftArrowTransformEquations Presupposition
  ProductProjectionTyping ResultTypeFormation SelfPullSupportingCoherences SignatureProjectionTyping
  SubstitutionJudgment SphereBridgeTyping UnaryMapEquations PullbackEndpointProjectionPasting
  PullbackLiftTotalArrow UnaryArrowTransport UnaryWhiskeringEquations.

(* Assemble the top equality of the identity precomposition from its outgoing boundary. *)
Import ListNotations.
Module Actual := ChiRightIdentityActualCone.
Module N := ChiRightIdentityConeNormalization.
Module U := ChiRightUnrestriction.
Module C := ChiRightConeRebase.
Module Q := ChiRestrictionEquation.
Module O := ChiRightIdentityOutgoing.
Module E := ChiRightTotalEquationExplicit.
Module F := ChiRightNormalizationFinish.
Local Abbreviation v := var.

Module P := ChiRightIdentityPrefixBoundarySyntax.
Module D := ChiRightIdentityPairBoundary.
Module B := ChiRightNormalizedPairAccumulation.
Local Lemma equation_comparison_endpoints Sigma Gamma D a b l r :
  derivable Sigma (j_ty Gamma (eqT (eqT D a b) l r)) ->
  derivable Sigma (j_tm Gamma l (eqT D a b)) /\
  derivable Sigma (j_tm Gamma r (eqT D a b)).
Proof.
  intros formed.
  unfold eqT at 1 in formed.
  unfold eq_ in formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [left right].
  rewrite DisplaySignatureFields.comparison_type_normalized in left, right.
  exact (conj left right).
Qed.

(* Keep the common whiskering and transport operations folded during conversion. *)
Local Strategy 1000 [thenm postc glue PullbackLiftTotalArrow.move_lift_leg
  directed_arrow_equality_chain post_lift_cell pre_lift_cell lift_transport_arrow_equation].

Section Top.
Context (variance : sign) (side : side) (E0 X p T u u' ell V h W t z m k r : tm).
Local Abbreviation I := (id_ob W).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation s0 := (thenm W W T I s).
Local Abbreviation z0 := (thenm W W E0 I z).
Local Abbreviation beta := (unit_l W E0 z).
Local Abbreviation a c := (thenm W T E0 s c).
Local Abbreviation d c := (thenm W T E0 s0 c).
Local Abbreviation f c := (thenm W V E0 t (thenm V T E0 h c)).
Local Abbreviation on c := (thenm W E0 X c p).
Local Abbreviation image a b m := (post_lift_cell variance side W E0 X a b m p).
Local Abbreviation seq := (C.prefix_compose variance side W X).
Local Abbreviation post a b h := (PullbackEndpointProjectionPasting.post_path W E0 X p a b h).
Local Abbreviation fixed a := (reflT (mapT W E0) a).
Local Abbreviation alpha c := (ChiRightIdentityJoin.alpha W T E0 s c).
Local Abbreviation back c := (ChiRightIdentityJoin.back W T E0 s c).
Local Abbreviation unit c := (ChiRightIdentityJoin.unit W T E0 s c).
Local Abbreviation source c := (reverse_map_equality W E0 (a c) (f c) (assoc3 W V T E0 t h c)).
Local Abbreviation joined c := (identity_join W T E0 s c).
Local Abbreviation actual := (Actual.actual_fields variance side E0 X p T u u' ell V h W t z m k r).
Local Abbreviation returned := (Actual.returned_fields variance side E0 X p T u u' ell V h W t z m k r).
Local Abbreviation m0 := (nth 2 actual (v 0)).
Local Abbreviation k0 := (nth 1 actual (v 0)).
Local Abbreviation m1 := (nth 2 returned (v 0)).
Local Abbreviation k1 := (nth 1 returned (v 0)).
Local Abbreviation r1 := (nth 0 returned (v 0)).
Local Abbreviation m2 := (right_total_first_moved variance side W E0 (f u) z0 z beta m0).
Local Abbreviation k2 := (right_total_second_moved variance side W E0 X p (f u') z0 z beta k0).
Local Abbreviation k2_post := (E.k_moved_with_post variance side W E0 X p (f u') z0 z beta k0).
Local Definition k_correct := E.k_comparison variance side W E0 X p (f u') z0 z beta k0.
Local Abbreviation m_lower := (incoming_identity_field variance side W E0 (a u) z (a u) (d u) (f u)
  (alpha u) (back u) (source u) (unit u) (joined u) m).
Local Abbreviation k_lower := (identity_outgoing_comparison variance side W E0 X (a u') z (a u') (d u') (f u') p
  (alpha u') (back u') (source u') (unit u') (joined u') k).
Local Abbreviation prefix := (U.restricted_prefix variance side W V T E0 t h u u' ell).
Local Abbreviation orig_prefix := (U.original_prefix variance side W T E0 u u' ell s).
Local Abbreviation base_prefix := (image (f u) (f u') prefix).
Local Definition orig_m := image (a u) z m.
Local Definition orig_k := seq (on (a u)) (on (a u')) (on z) (image (a u) (a u') orig_prefix) k.
Local Abbreviation data := (N.identity_cone_normalization variance side E0 X p T u u' ell V h W t z m k r).
Local Abbreviation x := (normalized_source data).
Local Abbreviation y := (normalized_target data).
Local Abbreviation middle := (normalized_middle data).
Local Abbreviation first := (normalized_source_path data).
Local Abbreviation last := (normalized_target_path data).
Local Abbreviation start := (N.identity_cone_normalization_comparison variance side E0 X p T u u' ell V h W t z m k r).
Local Abbreviation raw := (N.r_total variance side E0 X p T u u' ell V h W t z m k r).
Local Abbreviation xa := (image (f u) z m2).
Local Abbreviation xf := (image (f u) z m1).
Local Abbreviation ya := (seq (on (f u)) (on (f u')) (on z) base_prefix k2_post).
Local Abbreviation yb := (seq (on (f u)) (on (f u')) (on z) base_prefix k2).
Local Abbreviation yf := (seq (on (f u)) (on (f u')) (on z) base_prefix k1).
Local Definition outer_total_m := post_lift_arrow_equation variance side W E0 X p (f u) z m2 m2
  (reflT (arrv variance side W E0 (f u) z) m2).
Local Definition outer_total_k := C.change_outgoing variance side W X (on (f u)) (on (f u')) (on z)
  base_prefix k2_post k2 k_correct.
Local Definition outer_lower_m := post_lift_arrow_equation variance side W E0 X p (f u) z m2 m1 m_lower.
Local Definition outer_lower_k := C.change_outgoing variance side W X (on (f u)) (on (f u')) (on z)
  base_prefix k2 k1 k_lower.
Local Definition action_term x := O.actor variance side W E0 X (a u) z (a u) (d u) (f u) p
  (alpha u) (back u) (source u) (unit u) (joined u) x.
Local Abbreviation action_m := (action_term orig_m).
Local Abbreviation action_k := (action_term orig_k).
Local Definition point c :=
  cylinder_endpoint_chain W E0 (f c) (a c) (a c) (source c) (unit c).
Local Definition point_pref := U.prefix_readout variance side W V T E0 t h u u' ell s (reflT (mapT W T) s).
Local Definition direct_move := PullbackLiftTotalArrow.move_lift_leg variance side W X (on (a u)) (on z) (on (f u)) (on z)
  (post (f u) (a u) (point u)) (post z z (fixed z)).
Local Abbreviation xd := (direct_move orig_m).
Local Abbreviation yd := (direct_move orig_k).
Local Definition r_point := lift_transport_arrow_equation variance side W X (on (a u)) (on z) (on (f u)) (on z)
  (post (f u) (a u) (point u)) (post z z (fixed z)) orig_m orig_k r.
Local Definition point_prefix_moved :=
  PullbackLiftTotalArrow.move_lift_leg variance side W X (on (a u)) (on (a u')) (on (f u)) (on (f u'))
    (post (f u) (a u) (point u)) (post (f u') (a u') (point u')) (image (a u) (a u') orig_prefix).
Local Definition separated := seq (on (f u)) (on (f u')) (on z) point_prefix_moved k1.
Local Definition point_incoming :=
  lift_moved_arrow_postcomposition variance side W E0 X (a u) z (f u) z (point u) (fixed z) m p.
Local Definition point_pair :=
  Q.chi_transport_composite variance side W X (on (a u)) (on (a u')) (on z) (on (f u)) (on (f u')) (on z)
    (post (f u) (a u) (point u)) (post (f u') (a u') (point u')) (post z z (fixed z))
    (image (a u) (a u') orig_prefix) k.
Local Definition point_prefix :=
  Q.chi_compose_comparison variance side W X (on (f u)) (on (f u')) (on z) point_prefix_moved base_prefix k1
    (Q.prefix_comparison variance side W E0 X p (a u) (a u') (f u) (f u') (point u) (point u')
      orig_prefix prefix point_pref).
Local Abbreviation cat := (directed_arrow_equality_chain variance side W X (on (f u)) (on z)).
Local Abbreviation S := (arrv variance side W X (on (f u)) (on z)).
Local Definition point_outgoing := cat yd separated yf point_pair point_prefix.
Local Definition incoming_normalized :=
  incoming_identity_boundary variance side W E0 X (a u) z (a u) (d u) (f u) p
    (alpha u) (back u) (source u) (unit u) (joined u) m.
Local Definition outgoing_normalized :=
  F.normalization_right_paste variance side W X (on (f u)) (on z) y ya yb yf last outer_total_k outer_lower_k.
Definition identity_top_outgoing_type :=
  eqT (eqT S y yf) outgoing_normalized (cat y yd yf action_k point_outgoing).
Local Definition core_check :=
  identity_geometry_equation variance side W E0 X (a u) z (a u) (d u) (f u) p
    (alpha u) (back u) (source u) (unit u) (joined u) orig_m orig_k r.
Local Definition grouped_point :=
  right_move_cone_paste variance side W X (on (f u)) (on z) xf xd yd separated yf point_incoming r_point point_pair point_prefix.
Definition identity_top_from_outgoing checked :=
  let solved := solve_outgoing_boundary variance side W X (on (f u)) (on z) y yf yd
    outgoing_normalized point_outgoing action_k checked in
  F.normalization_finish variance side W X (on (f u)) (on z) x xa xa xf xd y ya yb yf yd first last
    outer_total_m outer_total_k outer_lower_m outer_lower_k action_m action_k point_incoming point_outgoing
    middle raw r_point start core_check incoming_normalized solved.


Local Abbreviation actual_top := (Actual.identity_precomposition_top variance side E0 X p T u u' ell V h W t z m k r).
Local Abbreviation point_rebased := (F.pointwise variance side W X (on (f u)) (on z) xf xd yf yd point_incoming point_outgoing r_point).
Definition identity_top_comparison checked :=
  normalization_point_finish variance side W X (on (f u)) (on z) xf yf
    actual_top point_rebased r1 (identity_top_from_outgoing checked) grouped_point.


Local Abbreviation a0 c := (thenm W W E0 I (a c)).
Local Definition into c :=
  cylinder_endpoint_chain W E0 (f c) (a c) (d c) (source c) (back c).
Local Definition flat c := assoc3 W W E0 X I (a c) p.
Local Definition flat_z := assoc3 W W E0 X I z p.
Local Definition before_join c := post (d c) (a0 c) (alpha c).
Local Definition after_join c := post (f c) (d c) (into c).
Local Definition fixed_z0 := post z0 z0 (fixed z0).
Local Definition fixed_z := post z z (fixed z).
Local Definition fixed_f c := post (f c) (f c) (fixed (f c)).
Local Definition back_z := post z z0 (reverse_map_equality W E0 z0 z beta).
Local Definition point_post c := post (f c) (a c) (point c).
Local Definition source_join c := incoming_identity_source W E0 (a c) (a c) (d c) (f c)
  (alpha c) (back c) (source c) (unit c) (joined c) X p.
Local Definition target_join := incoming_identity_target W E0 X z p.
Local Definition pair_action :=
  identity_transport_pair variance side W X (on (a u)) (on (a u')) (on z)
    (on (a0 u)) (on (a0 u')) (on z0) (on (d u)) (on (d u')) (on z0)
    (on (f u)) (on (f u')) (on z0) (on (f u)) (on (f u')) (on z)
    (flat u) (flat u') flat_z (before_join u) (before_join u') fixed_z0
    (after_join u) (after_join u') fixed_z0 (fixed_f u) (fixed_f u') back_z
    (point_post u) (point_post u') fixed_z (source_join u) (source_join u') target_join
    (image (a u) (a u') orig_prefix) k.
Local Definition pair_action_type :=
  identity_transport_pair_type variance side W X (on (a u)) (on (a u')) (on z)
    (on (a0 u)) (on (a0 u')) (on z0) (on (d u)) (on (d u')) (on z0)
    (on (f u)) (on (f u')) (on z0) (on (f u)) (on (f u')) (on z)
    (flat u) (flat u') flat_z (before_join u) (before_join u') fixed_z0
    (after_join u) (after_join u') fixed_z0 (fixed_f u) (fixed_f u') back_z
    (point_post u) (point_post u') fixed_z (source_join u) (source_join u') target_join
    (image (a u) (a u') orig_prefix) k.
Local Definition pure_pair_path :=
  D.paste5 variance side W X (on (a u)) (on (a u')) (on z)
    (on (a0 u)) (on (a0 u')) (on z0) (on (d u)) (on (d u')) (on z0)
    (on (f u)) (on (f u')) (on z0) (on (f u)) (on (f u')) (on z)
    (flat u) (flat u') flat_z (before_join u) (before_join u') fixed_z0
    (after_join u) (after_join u') fixed_z0 (fixed_f u) (fixed_f u') back_z
    (image (a u) (a u') orig_prefix) k.
Local Definition prefix_normal := P.normalized variance side W V T E0 X t h u u' ell p.
Local Definition prefix_point := P.direct variance side W V T E0 X t h u u' ell p.
Local Definition prefix_actor := P.actor variance side W V T E0 X t h u u' ell p.
Local Definition prefix_path := P.p2 variance side W V T E0 X t h u u' ell p.
Local Definition prefix_check := identity_prefix_boundary variance side W V T E0 X t h u u' ell p.
Local Definition direct_prefix_path := P.change_direct variance side W V T E0 X t h u u' ell p.
Local Definition outgoing_actor := O.actor variance side W E0 X (a u') z (a u') (d u') (f u') p
  (alpha u') (back u') (source u') (unit u') (joined u') k.
Definition identity_top_accumulation_type :=
  ChiRightOutgoingFinish.raw_check_type variance side W X (on (f u)) (on (f u')) (on z)
    prefix_normal base_prefix k2_post y prefix_path pure_pair_path last.
Local Abbreviation xmove := (PullbackLiftTotalArrow.move_lift_leg variance side W X).
Local Abbreviation pre_X a b h := (pre_lift_cell variance side W W X I a b h).
Local Definition raw_a c := thenm W W X I (on (a c)).
Local Definition raw_z := thenm W W X I (on z).
Local Definition pre_prefix := pre_X (on (a u)) (on (a u')) (image (a u) (a u') orig_prefix).
Local Definition pre_outgoing := pre_X (on (a u')) (on z) k.
Local Definition pre_pair := pre_X (on (a u)) (on z) orig_k.
Local Definition after_flatten :=
  xmove (raw_a u) raw_z (on (a0 u)) (on z0) (flat u) flat_z pre_pair.
Local Definition flatten_pair :=
  precompose_directed_pair variance side W W X I (on (a u)) (on (a u')) (on z) (image (a u) (a u') orig_prefix) k.
Local Definition pref_flat := xmove (raw_a u) (raw_a u') (on (a0 u)) (on (a0 u')) (flat u) (flat u') pre_prefix.
Local Definition k_flat := xmove (raw_a u') raw_z (on (a0 u')) (on z0) (flat u') flat_z pre_outgoing.
Local Definition native_pre_prefix := P.first variance side W V T E0 X t h u u' ell p.
Local Definition native_step_prefix := P.second variance side W V T E0 X t h u u' ell p.
Local Definition before_prefix := P.inter variance side W V T E0 X t h u u' ell p.
Local Definition prefix_init :=
  directed_arrow_equality_reverse variance side W X (on (a0 u)) (on (a0 u')) native_pre_prefix pref_flat before_prefix.
Local Definition first_move_pair :=
  lift_transport_arrow_equation variance side W X (raw_a u) raw_z (on (a0 u)) (on z0)
    (flat u) flat_z pre_pair (seq (raw_a u) (raw_a u') raw_z pre_prefix pre_outgoing) flatten_pair.
Local Definition first_separate :=
  Q.chi_transport_composite variance side W X (raw_a u) (raw_a u') raw_z (on (a0 u)) (on (a0 u')) (on z0)
    (flat u) (flat u') flat_z pre_prefix pre_outgoing.
Local Definition after_flatten_pair :=
  xmove (raw_a u) raw_z (on (a0 u)) (on z0) (flat u) flat_z (seq (raw_a u) (raw_a u') raw_z pre_prefix pre_outgoing).
Local Definition flattened_actor :=
  directed_arrow_equality_chain variance side W X (on (a0 u)) (on z0) after_flatten after_flatten_pair
    (seq (on (a0 u)) (on (a0 u')) (on z0) pref_flat k_flat) first_move_pair first_separate.
Local Definition flattened_right :=
  precompose_normalized_right variance side W X (raw_a u) (raw_a u') raw_z (on (a0 u)) (on (a0 u')) (on z0)
    (flat u) (flat u') flat_z pre_pair pre_prefix pre_outgoing native_pre_prefix flatten_pair before_prefix.
Local Definition checked_flatten :=
  precompose_pair_readout variance side W X (on (a0 u)) (on (a0 u')) (on z0) after_flatten after_flatten_pair
    pref_flat native_pre_prefix k_flat first_move_pair first_separate before_prefix.
Local Definition prefix_stage1 := P.change0 variance side W V T E0 X t h u u' ell p.
Local Definition prefix_stage2 := P.change1 variance side W V T E0 X t h u u' ell p.
Local Definition prefix_stage3 := P.change2 variance side W V T E0 X t h u u' ell p.
Local Definition checked_stage1 := pair_accumulation variance side W X (on (a0 u)) (on (a0 u')) (on z0)
  (on (d u)) (on (d u')) (on z0) (before_join u) (before_join u') fixed_z0
  pref_flat native_pre_prefix native_step_prefix k_flat after_flatten flattened_actor prefix_init flattened_right
  prefix_stage1 checked_flatten.
Local Definition actor_stage1 := B.accumulated_actor variance side W X
  (on (a0 u)) (on (a0 u')) (on z0) (on (d u)) (on (d u')) (on z0)
  (before_join u) (before_join u') fixed_z0 pref_flat k_flat after_flatten flattened_actor.
Local Definition pure_prefix1 :=
  xmove (on (a0 u)) (on (a0 u')) (on (d u)) (on (d u')) (before_join u) (before_join u') pref_flat.
Local Definition outgoing1 :=
  xmove (on (a0 u')) (on z0) (on (d u')) (on z0) (before_join u') fixed_z0 k_flat.
Local Definition stage1_source :=
  xmove (on (a0 u)) (on z0) (on (d u)) (on z0) (before_join u) fixed_z0 after_flatten.
Local Definition stage1_path := B.raw variance side W X
  (on (a0 u)) (on (a0 u')) (on z0) (on (d u)) (on (d u')) (on z0)
  (before_join u) (before_join u') fixed_z0 native_pre_prefix native_step_prefix k_flat
  after_flatten flattened_right prefix_stage1.
Local Definition stage1_prefix := B.accumulated_prefix variance side W X
  (on (a0 u)) (on (a0 u')) (on (d u)) (on (d u')) (before_join u) (before_join u')
  pref_flat native_pre_prefix native_step_prefix prefix_init prefix_stage1.
Local Definition checked_stage2 := pair_accumulation variance side W X (on (d u)) (on (d u')) (on z0)
  (on (f u)) (on (f u')) (on z0) (after_join u) (after_join u') fixed_z0 pure_prefix1 native_step_prefix base_prefix
  outgoing1 stage1_source actor_stage1 stage1_prefix
  stage1_path prefix_stage2 checked_stage1.
Local Definition actor_stage2 := B.accumulated_actor variance side W X
  (on (d u)) (on (d u')) (on z0) (on (f u)) (on (f u')) (on z0)
  (after_join u) (after_join u') fixed_z0 pure_prefix1 outgoing1 stage1_source actor_stage1.
Local Definition pure_prefix2 :=
  xmove (on (d u)) (on (d u')) (on (f u)) (on (f u')) (after_join u) (after_join u') pure_prefix1.
Local Definition outgoing2 :=
  xmove (on (d u')) (on z0) (on (f u')) (on z0) (after_join u') fixed_z0 outgoing1.
Local Definition stage2_source :=
  xmove (on (d u)) (on z0) (on (f u)) (on z0) (after_join u) fixed_z0 stage1_source.
Local Definition stage2_path := B.raw variance side W X
  (on (d u)) (on (d u')) (on z0) (on (f u)) (on (f u')) (on z0)
  (after_join u) (after_join u') fixed_z0 native_step_prefix base_prefix outgoing1
  stage1_source stage1_path prefix_stage2.
Local Definition stage2_prefix := B.accumulated_prefix variance side W X
  (on (d u)) (on (d u')) (on (f u)) (on (f u')) (after_join u) (after_join u')
  pure_prefix1 native_step_prefix base_prefix stage1_prefix prefix_stage2.
Definition identity_top_accumulation := pair_accumulation variance side W X (on (f u)) (on (f u')) (on z0)
  (on (f u)) (on (f u')) (on z) (fixed_f u) (fixed_f u') back_z pure_prefix2 base_prefix base_prefix
  outgoing2 stage2_source actor_stage2 stage2_prefix
  stage2_path prefix_stage3 checked_stage2.

Definition identity_top_accumulation_native_type :=
  pair_accumulation_type variance side W X (on (f u)) (on (f u')) (on z0)
    (on (f u)) (on (f u')) (on z) (fixed_f u) (fixed_f u') back_z pure_prefix2 base_prefix base_prefix
    outgoing2 stage2_source actor_stage2 stage2_prefix
    stage2_path prefix_stage3.

Theorem identity_top_accumulation_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E0 star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E0 X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E0)) -> derivable Sigma (j_tm Gamma u' (mapT T E0)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E0 u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E0 X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma identity_top_accumulation identity_top_accumulation_native_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields.
  destruct (read_right_cone Sigma Gamma variance side E0 X p T u u' ell W s z m k r fields)
    as (left & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E0 T u W s z m left) as (W_type & s_type & z_type & _).
  destruct (P.identity_prefix_geometry_typed W V T E0 t h Sigma Gamma
    registry W_type V_type T_type E_type t_type h_type)
    as (id_type & _ & _ & _ & _ & _ & a_type & _ & d_type & f_type & alpha_type & _ & _ & _ & into_type & _ & _).
  pose proof (fun x H => thenm_typed Sigma Gamma W W E0 I x W_type W_type E_type id_type H) as pre_E.
  pose proof (fun x H => thenm_typed Sigma Gamma W W X I x W_type W_type X_type id_type H) as pre_XT.
  pose proof (fun c H => thenm_typed Sigma Gamma W E0 X c p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E0 x W_type E_type H) as refl_type.
  pose proof (fun x y e H K J => sphere_post_equation_typed Sigma Gamma W E0 X x y e p registry
    W_type E_type X_type H K J p_type) as post_type.
  pose proof (fun c H => assoc3_typed Sigma Gamma W W E0 X I c p W_type W_type E_type X_type id_type H p_type) as flat_type.
  pose proof (left_unit_typed Sigma Gamma W E0 z W_type E_type z_type) as z_q.
  pose proof (reverse_map_equality_typed Sigma Gamma W E0 z0 z beta W_type E_type (pre_E z z_type) z_type z_q) as bz.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E0 s u u' ell registry W_type T_type E_type
    s_type u_type u'_type ell_type) as orig_prefix_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E0 X (a u) (a u') orig_prefix p registry
    W_type E_type X_type (a_type u u_type) (a_type u' u'_type) orig_prefix_type p_type) as image_prefix_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W W X I (on (a u)) (on (a u'))
    (image (a u) (a u') orig_prefix) registry W_type W_type X_type id_type
    (on_type _ (a_type u u_type)) (on_type _ (a_type u' u'_type)) image_prefix_type) as pref_pre_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W W X I (on (a u')) (on z) k registry
    W_type W_type X_type id_type (on_type _ (a_type u' u'_type)) (on_type _ z_type) k_type) as k_pre_type.
  pose proof (precompose_directed_pair_typed Sigma Gamma variance side W W X I (on (a u)) (on (a u')) (on z) _ k
    W_type W_type X_type id_type (on_type _ (a_type u u_type)) (on_type _ (a_type u' u'_type)) (on_type _ z_type)
    image_prefix_type k_type) as flatten_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X (raw_a u) raw_z (on (a0 u)) (on z0)
    (flat u) flat_z _ _ _ registry W_type X_type (pre_XT _ (on_type _ (a_type u u_type))) (pre_XT _ (on_type _ z_type))
    (on_type _ (pre_E _ (a_type u u_type))) (on_type _ (pre_E _ z_type))
    (flat_type _ (a_type u u_type)) (flat_type _ z_type) flatten_type) as first_move_type.
  pose proof (ChiRightPrefixTransportTyping.transport_composite_typed Sigma Gamma variance side W X
    (raw_a u) (raw_a u') raw_z (on (a0 u)) (on (a0 u')) (on z0) (flat u) (flat u') flat_z pre_prefix pre_outgoing
    W_type X_type (pre_XT _ (on_type _ (a_type u u_type))) (pre_XT _ (on_type _ (a_type u' u'_type)))
    (pre_XT _ (on_type _ z_type)) (on_type _ (pre_E _ (a_type u u_type))) (on_type _ (pre_E _ (a_type u' u'_type)))
    (on_type _ (pre_E _ z_type)) (flat_type _ (a_type u u_type)) (flat_type _ (a_type u' u'_type))
    (flat_type _ z_type) pref_pre_type k_pre_type) as first_split_type.
  pose proof (lift_arrow_whiskering_interchange_typed Sigma Gamma variance side W W E0 X I (a u) (a u') orig_prefix p
    W_type W_type E_type X_type id_type (a_type u u_type) (a_type u' u'_type) orig_prefix_type p_type) as before_type.
  assert (before_exact : derivable Sigma (j_tm Gamma before_prefix
    (eqT (arrv variance side W X (on (a0 u)) (on (a0 u'))) native_pre_prefix pref_flat))).
  { unfold lift_arrow_whiskering_interchange_type in before_type.
    unfold before_prefix, P.inter, native_pre_prefix, P.first, pref_flat, pre_prefix.
    destruct variance, side; lazymatch goal with |- ?G => exact (before_type <: G) end. }
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (a0 u)) (on (a0 u'))
    _ _ _ registry before_exact) as (pref_native_type & pref_flat_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (a0 u)) (on z0)
    _ _ _ registry first_move_type) as (after_flatten_type & after_pair_type).
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X (raw_a u') raw_z (on (a0 u')) (on z0)
    (flat u') flat_z pre_outgoing W_type X_type (pre_XT _ (on_type _ (a_type u' u'_type))) (pre_XT _ (on_type _ z_type))
    (on_type _ (pre_E _ (a_type u' u'_type))) (on_type _ (pre_E _ z_type)) (flat_type _ (a_type u' u'_type))
    (flat_type _ z_type) k_pre_type) as k_flat_type.
  pose proof (precompose_pair_readout_typed Sigma Gamma variance side W X (on (a0 u)) (on (a0 u')) (on z0)
    after_flatten after_flatten_pair pref_flat native_pre_prefix k_flat first_move_pair first_separate before_prefix
    W_type X_type (on_type _ (pre_E _ (a_type u u_type))) (on_type _ (pre_E _ (a_type u' u'_type))) (on_type _ (pre_E _ z_type))
    after_flatten_type after_pair_type pref_flat_type pref_native_type k_flat_type first_move_type first_split_type before_exact)
    as checked0.
  destruct (identity_prefix_faces_typed Sigma Gamma variance side W V T E0 X t h u u' ell p
    registry W_type V_type T_type E_type X_type t_type h_type u_type u'_type ell_type p_type)
    as (pf1 & pf2 & pf3 & _).
  pose proof (pair_accumulation_from_paths_typed Sigma Gamma variance side W X (on (a0 u)) (on (a0 u')) (on z0)
    (on (d u)) (on (d u')) (on z0) (before_join u) (before_join u') fixed_z0
    pref_flat native_pre_prefix native_step_prefix k_flat after_flatten flattened_actor prefix_init flattened_right
    prefix_stage1 checked_flatten registry W_type X_type
    (on_type _ (pre_E _ (a_type u u_type))) (on_type _ (pre_E _ (a_type u' u'_type))) (on_type _ (pre_E _ z_type))
    (on_type _ (d_type u u_type)) (on_type _ (d_type u' u'_type)) (on_type _ (pre_E _ z_type))
    (post_type _ _ _ (d_type u u_type) (pre_E _ (a_type u u_type)) (alpha_type u u_type))
    (post_type _ _ _ (d_type u' u'_type) (pre_E _ (a_type u' u'_type)) (alpha_type u' u'_type))
    (post_type z0 z0 _ (pre_E _ z_type) (pre_E _ z_type) (refl_type _ (pre_E _ z_type)))) as stage1_rule.
  lazymatch type of stage1_rule with ?Pface -> ?Pcheck -> _ =>
    assert (face1 : Pface); [|assert (check1 : Pcheck)]
  end.
  { exact pf1. }
  { exact checked0. }
  pose proof (stage1_rule face1 check1) as checked1.
  pose proof (pair_accumulation_from_paths_typed Sigma Gamma variance side W X (on (d u)) (on (d u')) (on z0)
    (on (f u)) (on (f u')) (on z0) (after_join u) (after_join u') fixed_z0 pure_prefix1 native_step_prefix base_prefix
    outgoing1 stage1_source actor_stage1 stage1_prefix
    stage1_path prefix_stage2 checked_stage1 registry W_type X_type
    (on_type _ (d_type u u_type)) (on_type _ (d_type u' u'_type)) (on_type _ (pre_E _ z_type))
    (on_type _ (f_type u u_type)) (on_type _ (f_type u' u'_type)) (on_type _ (pre_E _ z_type))
    (post_type _ _ _ (f_type u u_type) (d_type u u_type) (into_type u u_type))
    (post_type _ _ _ (f_type u' u'_type) (d_type u' u'_type) (into_type u' u'_type))
    (post_type z0 z0 _ (pre_E _ z_type) (pre_E _ z_type) (refl_type _ (pre_E _ z_type)))) as stage2_rule.
  lazymatch type of stage2_rule with ?Pface -> ?Pcheck -> _ =>
    assert (face2 : Pface); [|assert (check2 : Pcheck)]
  end.
  { exact pf2. }
  { exact checked1. }
  pose proof (stage2_rule face2 check2) as checked2.
  pose proof (pair_accumulation_from_paths_typed Sigma Gamma variance side W X (on (f u)) (on (f u')) (on z0)
    (on (f u)) (on (f u')) (on z) (fixed_f u) (fixed_f u') back_z pure_prefix2 base_prefix base_prefix
    outgoing2 stage2_source actor_stage2 stage2_prefix
    stage2_path prefix_stage3 checked_stage2 registry W_type X_type
    (on_type _ (f_type u u_type)) (on_type _ (f_type u' u'_type)) (on_type _ (pre_E _ z_type))
    (on_type _ (f_type u u_type)) (on_type _ (f_type u' u'_type)) (on_type _ z_type)
    (post_type _ _ _ (f_type u u_type) (f_type u u_type) (refl_type _ (f_type u u_type)))
    (post_type _ _ _ (f_type u' u'_type) (f_type u' u'_type) (refl_type _ (f_type u' u'_type)))
    (post_type z z0 _ z_type (pre_E _ z_type) bz)) as stage3_rule.
  lazymatch type of stage3_rule with ?Pface -> _ => assert (face3 : Pface) end.
  { exact pf3. }
  pose proof (stage3_rule face3 checked2) as accumulated.
  unfold identity_top_accumulation, identity_top_accumulation_native_type.
  lazymatch goal with |- ?G => exact (accumulated <: G) end.
Qed.

Local Definition direct_pair := seq (on (f u)) (on (f u')) (on z) prefix_point k1.
Local Definition normalized_pair := seq (on (f u)) (on (f u')) (on z) prefix_normal k2_post.
Local Definition direct_prefix_suffix := Q.chi_compose_comparison variance side W X (on (f u)) (on (f u')) (on z)
  prefix_point base_prefix k1 direct_prefix_path.
Local Definition pure_actor_pair :=
  ChiRightOutgoingFinish.actor_suffix variance side W X (on (f u)) (on (f u')) (on z)
    prefix_normal prefix_point k2_post k1 prefix_actor outgoing_actor.
Local Definition outgoing_close checked :=
  outgoing_finish variance side W X (on (f u)) (on (f u')) (on z)
    prefix_normal prefix_point base_prefix k2_post k2 k1 y
    prefix_path prefix_actor direct_prefix_path pure_pair_path last k_correct outgoing_actor prefix_check checked.
Local Definition outgoing_fold :=
  append_outgoing_boundary variance side W X (on (f u)) (on z) y yd direct_pair yf
    (cat y normalized_pair direct_pair pure_pair_path pure_actor_pair)
    action_k point_pair direct_prefix_suffix pair_action.
Local Lemma pair_action_at_identity_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E0 star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E0 X)) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma u (mapT T E0)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E0)) -> derivable Sigma (j_tm Gamma ell (arrv variance side T E0 u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma z (mapT W E0)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on (a u')) (on z))) ->
  derivable Sigma (j_tm Gamma pair_action pair_action_type).
Proof.
  intros registry W_type E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type z_type k_type.
  destruct (P.identity_prefix_geometry_typed W V T E0 t h Sigma Gamma
    registry W_type V_type T_type E_type t_type h_type)
    as (id_type & s_type & s0_type & back_coord & unit_coord & pulled_type &
      a_type & a0_type & d_type & f_type & alpha_type & source_type & back_type & unit_type &
      into_type & point_type & joined_type).
  pose proof (fun x H => thenm_typed Sigma Gamma W W E0 I x W_type W_type E_type id_type H) as pre_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E0 X x p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E0 x W_type E_type H) as refl_type.
  pose proof (fun x y e H K J => sphere_post_equation_typed Sigma Gamma W E0 X x y e p registry
    W_type E_type X_type H K J p_type) as post_type.
  pose proof (pre_type z z_type) as z0_type.
  pose proof (left_unit_typed Sigma Gamma W E0 z W_type E_type z_type) as beta_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E0 z0 z beta W_type E_type z0_type z_type beta_type) as z_back_type.
  pose proof (fun c H => incoming_identity_source_typed Sigma Gamma W E0 X (a c) (a c) (d c) (f c) p
    (alpha c) (back c) (source c) (unit c) (joined c) W_type E_type X_type (a_type c H) (a_type c H)
    (d_type c H) (f_type c H) p_type (alpha_type c H) (back_type c H) (source_type c H)
    (unit_type c H) (joined_type c H)) as source_ready.
  pose proof (incoming_identity_target_typed Sigma Gamma W E0 X z p W_type E_type X_type z_type p_type) as target_ready.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E0 s u u' ell registry W_type T_type E_type
    s_type u_type u'_type ell_type) as orig_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E0 X (a u) (a u') orig_prefix p registry
    W_type E_type X_type (a_type u u_type) (a_type u' u'_type) orig_type p_type) as image_type.
  unfold pair_action, pair_action_type.
  apply identity_transport_pair_typed.
  - exact W_type.
  - exact X_type.
  - exact (on_type _ (a_type u u_type)).
  - exact (on_type _ (a_type u' u'_type)).
  - exact (on_type _ z_type).
  - exact (on_type _ (pre_type _ (a_type u u_type))).
  - exact (on_type _ (pre_type _ (a_type u' u'_type))).
  - exact (on_type _ z0_type).
  - exact (on_type _ (d_type u u_type)).
  - exact (on_type _ (d_type u' u'_type)).
  - exact (on_type _ z0_type).
  - exact (on_type _ (f_type u u_type)).
  - exact (on_type _ (f_type u' u'_type)).
  - exact (on_type _ z0_type).
  - exact (on_type _ (f_type u u_type)).
  - exact (on_type _ (f_type u' u'_type)).
  - exact (on_type _ z_type).
  - exact (assoc3_typed Sigma Gamma W W E0 X I (a u) p W_type W_type E_type X_type id_type (a_type u u_type) p_type).
  - exact (assoc3_typed Sigma Gamma W W E0 X I (a u') p W_type W_type E_type X_type id_type (a_type u' u'_type) p_type).
  - exact (assoc3_typed Sigma Gamma W W E0 X I z p W_type W_type E_type X_type id_type z_type p_type).
  - exact (post_type _ _ _ (d_type u u_type) (pre_type _ (a_type u u_type)) (alpha_type u u_type)).
  - exact (post_type _ _ _ (d_type u' u'_type) (pre_type _ (a_type u' u'_type)) (alpha_type u' u'_type)).
  - exact (post_type z0 z0 _ z0_type z0_type (refl_type z0 z0_type)).
  - exact (post_type _ _ _ (f_type u u_type) (d_type u u_type) (into_type u u_type)).
  - exact (post_type _ _ _ (f_type u' u'_type) (d_type u' u'_type) (into_type u' u'_type)).
  - exact (post_type z0 z0 _ z0_type z0_type (refl_type z0 z0_type)).
  - exact (post_type _ _ _ (f_type u u_type) (f_type u u_type) (refl_type _ (f_type u u_type))).
  - exact (post_type _ _ _ (f_type u' u'_type) (f_type u' u'_type) (refl_type _ (f_type u' u'_type))).
  - exact (post_type z z0 _ z_type z0_type z_back_type).
  - exact (post_type _ _ _ (f_type u u_type) (a_type u u_type) (point_type u u_type)).
  - exact (post_type _ _ _ (f_type u' u'_type) (a_type u' u'_type) (point_type u' u'_type)).
  - exact (post_type z z _ z_type z_type (refl_type z z_type)).
  - lazymatch goal with |- ?G => exact (source_ready u u_type <: G) end.
  - lazymatch goal with |- ?G => exact (source_ready u' u'_type <: G) end.
  - lazymatch goal with |- ?G => exact (target_ready <: G) end.
  - exact image_type.
  - exact k_type.
Qed.

Definition identity_top_outgoing_comparison checked :=
  ChiTransportedEquationReflexivity.equation_chain variance side W X (on (f u)) (on z)
    y yf outgoing_normalized
    (cat y direct_pair yf (cat y normalized_pair direct_pair pure_pair_path pure_actor_pair) direct_prefix_suffix)
    (cat y yd yf action_k point_outgoing) (outgoing_close checked) outgoing_fold.

Local Lemma accumulation_native_shape : identity_top_accumulation_native_type = identity_top_accumulation_type.
Proof.
  unfold identity_top_accumulation_native_type, identity_top_accumulation_type,
    B.pair_accumulation_type, B.raw, B.grouped, ChiRightOutgoingFinish.raw_check_type.
  reflexivity.
Qed.

Local Lemma whole_top_shape :
  F.whole variance side W X (on (f u)) (on z) xa xa xf ya yb yf
    outer_total_m outer_total_k outer_lower_m outer_lower_k raw = actual_top.
Proof. reflexivity. Qed.


Theorem identity_top_outgoing_comparison_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E0 star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E0 X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E0)) -> derivable Sigma (j_tm Gamma u' (mapT T E0)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E0 u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E0 X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma (identity_top_outgoing_comparison identity_top_accumulation) identity_top_outgoing_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields.
  destruct (read_right_cone Sigma Gamma variance side E0 X p T u u' ell W s z m k r fields) as (left & k_type & _).
  destruct (read_left_cone Sigma Gamma variance side E0 T u W s z m left) as (W_type & _ & z_type & _).
  pose proof (fun c H => thenm_typed Sigma Gamma W V E0 t (thenm V T E0 h c) W_type V_type E_type t_type
    (thenm_typed Sigma Gamma V T E0 h c V_type T_type E_type h_type H)) as f_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E0 X x p W_type E_type X_type H p_type) as on_type.
  pose proof (identity_top_accumulation_typed Sigma Gamma registry E_type X_type p_type T_type
    u_type u'_type ell_type V_type h_type t_type fields) as raw_check.
  rewrite accumulation_native_shape in raw_check.
  pose proof (identity_prefix_boundary_typed Sigma Gamma variance side W V T E0 X t h u u' ell p
    W_type V_type T_type E_type X_type t_type h_type u_type u'_type ell_type p_type) as prefix_compare.
  pose proof (pair_action_at_identity_typed Sigma Gamma registry W_type E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type t_type z_type k_type) as pair_compare.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry raw_check)) as raw_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry prefix_compare)) as prefix_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry pair_compare)) as pair_formed.
  assert (raw_right_type : derivable Sigma (j_tm Gamma last (eqT S y ya))).
  { exact (Logic.proj1 (equation_comparison_endpoints _ _ _ _ _ _ _ raw_formed)). }
  assert (prefaces :
    derivable Sigma (j_tm Gamma prefix_path (eqT (arrv variance side W X (on (f u)) (on (f u'))) prefix_normal base_prefix)) /\
    derivable Sigma (j_tm Gamma
      (directed_arrow_equality_chain variance side W X (on (f u)) (on (f u')) prefix_normal prefix_point base_prefix
        prefix_actor direct_prefix_path)
      (eqT (arrv variance side W X (on (f u)) (on (f u'))) prefix_normal base_prefix))).
  { cbv beta delta [identity_prefix_boundary_type prefix_path prefix_normal prefix_point prefix_actor direct_prefix_path
      P.f P.on P.result P.image U.restricted_prefix U.restricted U.restricted_arrow] in prefix_formed |- *.
    exact (equation_comparison_endpoints _ _ _ _ _ _ _ prefix_formed). }
  destruct prefaces as [prefix_path_type prefix_chain_type].
  destruct (directed_chain_inputs Sigma Gamma variance side W X (on (f u)) (on (f u'))
    prefix_normal prefix_point base_prefix prefix_actor direct_prefix_path prefix_chain_type) as (prefix_actor_type & direct_prefix_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (f u)) (on (f u'))
    _ _ _ registry prefix_actor_type) as (prefix_normal_type & prefix_point_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (f u)) (on (f u'))
    _ _ _ registry direct_prefix_type) as (_ & base_prefix_type).
  destruct (P.identity_prefix_geometry_typed W V T E0 t h Sigma Gamma
    registry W_type V_type T_type E_type t_type h_type)
    as (id_type & _ & _ & _ & _ & _ & a_type & _ & d_type & _ & alpha_type & source_type & back_type & unit_type &
      _ & _ & joined_type).
  destruct (Actual.identity_precomposition_actual_data_typed variance side E0 X p T u u' ell V h W t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields)
    as (_ & _ & fields0).
  destruct (read_right_cone Sigma Gamma variance side E0 X p V
    (thenm V T E0 h u) (thenm V T E0 h u') (pre_lift_cell variance side V T E0 h u u' ell)
    W t z0 m0 k0 (nth 0 actual (v 0)) fields0) as (_ & k0_type & _).
  pose proof (thenm_typed Sigma Gamma W W E0 I z W_type W_type E_type id_type z_type) as z0_type.
  pose proof (left_unit_typed Sigma Gamma W E0 z W_type E_type z_type) as beta_type.
  pose proof (right_total_outgoing_comparison_typed variance side W E0 X p (f u') z0 z beta k0 Sigma Gamma
    registry W_type E_type X_type p_type (f_type u' u'_type) z0_type z_type beta_type k0_type) as k_correct_type.
  pose proof (identity_geometry_action_typed variance side W E0 X (a u') z (a u') (d u') (f u') p
    (alpha u') (back u') (source u') (unit u') (joined u') k Sigma Gamma registry
    W_type E_type X_type (a_type u' u'_type) z_type (a_type u' u'_type) (d_type u' u'_type)
    (f_type u' u'_type) p_type (alpha_type u' u'_type) (back_type u' u'_type)
    (source_type u' u'_type) (unit_type u' u'_type) (joined_type u' u'_type) k_type) as actor_type.
  assert (outgoing_actor_type : derivable Sigma (j_tm Gamma outgoing_actor
    (eqT (arrv variance side W X (on (f u')) (on z)) k2_post k1))).
  {
    unfold outgoing_actor; unfold O.raw, O.desired in actor_type.
    unfold actual, returned, Actual.actual_fields, Actual.returned_fields, Actual.explicit_precomposed_return, Actual.pointwise_return,
      right_unrestriction_at_cone, right_unrestriction_at_prefix in actor_type |- *.
    cbn [nth] in actor_type |- *.
    exact actor_type.
  }
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (f u')) (on z)
    _ _ _ registry k_correct_type) as (k2_post_type & k2_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (f u')) (on z)
    _ _ _ registry outgoing_actor_type) as (_ & k1_type).
  assert (pair_faces :
    derivable Sigma (j_tm Gamma
      (cat y normalized_pair direct_pair pure_pair_path pure_actor_pair) (eqT S y direct_pair)) /\
    derivable Sigma (j_tm Gamma
      (cat y yd direct_pair action_k point_pair) (eqT S y direct_pair))).
  {
    pose proof (equation_comparison_endpoints _ _ _ _ _ _ _ pair_formed) as pair_paths.
    exact pair_paths.
  }
  destruct pair_faces as [pair_down_type pair_across_type].
  destruct (directed_chain_inputs Sigma Gamma variance side W X (on (f u)) (on z) y normalized_pair direct_pair
    pure_pair_path pure_actor_pair pair_down_type) as (pure_pair_type & _).
  destruct (directed_chain_inputs Sigma Gamma variance side W X (on (f u)) (on z) y yd direct_pair
    action_k point_pair pair_across_type) as (action_k_type & point_pair_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (f u)) (on z)
    _ _ _ registry action_k_type) as (y_type & yd_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (f u)) (on z)
    _ _ _ registry point_pair_type) as (_ & direct_pair_type).
  pose proof (ChiRightPrefixTransportTyping.compose_comparison_typed Sigma Gamma variance side W X (on (f u)) (on (f u')) (on z)
    prefix_point base_prefix k1 direct_prefix_path W_type X_type (on_type _ (f_type u u_type)) (on_type _ (f_type u' u'_type))
    (on_type _ z_type) prefix_point_type base_prefix_type k1_type direct_prefix_type) as direct_suffix_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (f u)) (on z)
    _ _ _ registry direct_suffix_type) as (_ & yf_type).
  pose proof (outgoing_finish_typed Sigma Gamma variance side W X (on (f u)) (on (f u')) (on z)
    prefix_normal prefix_point base_prefix k2_post k2 k1 y prefix_path prefix_actor direct_prefix_path pure_pair_path last
    k_correct outgoing_actor prefix_check identity_top_accumulation W_type X_type (on_type _ (f_type u u_type))
    (on_type _ (f_type u' u'_type)) (on_type _ z_type) prefix_normal_type prefix_point_type base_prefix_type
    k2_post_type k2_type k1_type y_type prefix_path_type prefix_actor_type direct_prefix_type pure_pair_type raw_right_type
    k_correct_type outgoing_actor_type) as finish_rule.
  lazymatch type of finish_rule with ?Pprefix -> ?Praw -> _ =>
    assert (prefix_ready : Pprefix); [|assert (raw_ready : Praw)]
  end.
  {
    cbv beta delta [ChiRightOutgoingFinish.prefix_check_type identity_prefix_boundary_type
      prefix_check prefix_path prefix_normal prefix_point prefix_actor direct_prefix_path
      P.f P.on P.result P.image U.restricted_prefix U.restricted U.restricted_arrow] in prefix_compare |- *.
    exact prefix_compare.
  }
  { exact raw_check. }
  pose proof (finish_rule prefix_ready raw_ready) as finish_type.
  pose proof (append_outgoing_boundary_typed Sigma Gamma variance side W X (on (f u)) (on z) y yd direct_pair yf
    _ action_k point_pair direct_prefix_suffix pair_action W_type X_type (on_type _ (f_type u u_type)) (on_type _ z_type)
    y_type yd_type direct_pair_type yf_type pair_down_type action_k_type point_pair_type direct_suffix_type) as fold_rule.
  lazymatch type of fold_rule with ?Ppair -> _ => assert (pair_ready : Ppair) end.
  { exact pair_compare. }
  pose proof (fold_rule pair_ready) as fold_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry finish_type)) as finish_formed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry fold_type)) as fold_formed.
  assert (types :
    derivable Sigma (j_tm Gamma outgoing_normalized (eqT S y yf)) /\
    derivable Sigma (j_tm Gamma
      (cat y direct_pair yf (cat y normalized_pair direct_pair pure_pair_path pure_actor_pair) direct_prefix_suffix) (eqT S y yf)) /\
    derivable Sigma (j_tm Gamma (cat y yd yf action_k point_outgoing) (eqT S y yf))).
  { split.
    -
      pose proof (equation_comparison_endpoints _ _ _ _ _ _ _ finish_formed) as paths.
      exact (Logic.proj1 paths).
    -
      exact (equation_comparison_endpoints _ _ _ _ _ _ _ fold_formed). }
  destruct types as (start_type & mid_type & end_type).
  pose proof (ChiTransportedEquationReflexivity.equation_chain_typed Sigma Gamma variance side W X (on (f u)) (on z)
    y yf _ _ _ (outgoing_close identity_top_accumulation) outgoing_fold W_type X_type
    (on_type _ (f_type u u_type)) (on_type _ z_type) y_type yf_type start_type mid_type end_type) as chain_rule.
  lazymatch type of chain_rule with ?Pfinish -> ?Pfold -> _ =>
    assert (finish_ready : Pfinish); [|assert (fold_ready : Pfold)]
  end.
  { exact finish_type. }
  { exact fold_type. }
  unfold identity_top_outgoing_comparison, identity_top_outgoing_type.
  exact (chain_rule finish_ready fold_ready).
Qed.

Local Lemma normalized_total_lower_shapes :
  cone_first data = m2 /\ cone_second data = k2_post.
Proof. split; reflexivity. Qed.

Local Lemma point_paste_shape :
  ChiRightMoveConePaste.moved_paste variance side W X (on (f u)) (on z)
    xf xd yd separated yf point_incoming r_point point_pair point_prefix = r1.
Proof. reflexivity. Qed.

Local Lemma point_comparison_type_shape :
  right_cone_comparison_type variance side E0 X p V
    (thenm V T E0 h u) (thenm V T E0 h u') (pre_lift_cell variance side V T E0 h u u' ell)
    W t z m1 k1 = eqT S xf yf.
Proof.
  rewrite ChiRightEquationTransport.right_comparison_shape.
  cbv beta delta [ChiRightEquationTransport.old_equation_type ChiRightEquationTransport.old_prefix
    C.right_cone_equation C.on C.image C.composite U.restricted_prefix U.restricted U.restricted_arrow].
  reflexivity.
Qed.

Theorem identity_top_comparison_typed Sigma Gamma checked :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E0 star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E0 X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E0)) -> derivable Sigma (j_tm Gamma u' (mapT T E0)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E0 u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E0 X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma checked identity_top_outgoing_type) ->
  derivable Sigma (j_tm Gamma actual_top
    (Actual.pointwise_top_type variance side E0 X p T u u' ell V h W t z m k r)) ->
  derivable Sigma (j_tm Gamma r1
    (Actual.pointwise_top_type variance side E0 X p T u u' ell V h W t z m k r)) ->
  derivable Sigma (j_tm Gamma (identity_top_comparison checked)
    (Actual.identity_precomposition_top_type variance side E0 X p T u u' ell V h W t z m k r)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields outgoing_type actual_top_type r1_type.
  destruct (read_right_cone Sigma Gamma variance side E0 X p T u u' ell W s z m k r fields)
    as (left & _ & r_type).
  destruct (read_left_cone Sigma Gamma variance side E0 T u W s z m left) as (W_type & s_type & z_type & m_type).
  destruct (P.identity_prefix_geometry_typed W V T E0 t h Sigma Gamma
    registry W_type V_type T_type E_type t_type h_type)
    as (_ & _ & _ & _ & _ & _ & a_at & _ & d_at & f_at & alpha_at & source_at & back_at & unit_at & _ & _ & joined_at).
  pose proof (a_at u u_type) as a_type.
  pose proof (d_at u u_type) as d_type.
  pose proof (f_at u u_type) as f_type.
  pose proof (alpha_at u u_type) as alpha_type.
  pose proof (source_at u u_type) as source_type.
  pose proof (back_at u u_type) as back_type.
  pose proof (unit_at u u_type) as unit_type.
  pose proof (joined_at u u_type) as joined_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W E0 X c p W_type E_type X_type H p_type) as on_type.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (a u)) (on z)
    orig_m orig_k r registry r_type) as (orig_m_type & orig_k_type).
  pose proof (identity_geometry_action_rules_typed variance side W E0 X (a u) z (a u) (d u) (f u) p
    (alpha u) (back u) (source u) (unit u) (joined u) orig_m Sigma Gamma registry
    W_type E_type X_type a_type z_type a_type d_type f_type p_type alpha_type back_type source_type unit_type joined_type
    orig_m_type) as core_rules.
  pose proof (Logic.proj2 core_rules orig_k r orig_k_type r_type) as core_type.
  pose proof (incoming_identity_boundary_typed Sigma Gamma variance side W E0 X (a u) z (a u) (d u) (f u) p
    (alpha u) (back u) (source u) (unit u) (joined u) m
    W_type E_type X_type a_type z_type a_type d_type f_type p_type alpha_type back_type source_type unit_type joined_type
    m_type) as incoming_type.
  pose proof (identity_cone_normalization_typed variance side E0 X p T u u' ell V h W t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields) as start_type.
  unfold Actual.pointwise_top_type in actual_top_type, r1_type.
  rewrite point_comparison_type_shape in actual_top_type, r1_type.
  pose proof (right_move_cone_paste_from_typing Sigma Gamma variance side W X (on (f u)) (on z)
    xf xd yd separated yf point_incoming r_point point_pair point_prefix) as group_rule.
  assert (group_type : derivable Sigma (j_tm Gamma grouped_point (eqT (eqT S xf yf) r1 point_rebased))).
  {
    unfold grouped_point, point_rebased, F.pointwise.
    unfold right_move_cone_paste_type, ChiRightMoveConePaste.grouped_paste in group_rule.
    rewrite <- point_paste_shape in r1_type |- *.
    exact (group_rule r1_type).
  }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry group_type)) as group_formed.
  assert (point_type : derivable Sigma (j_tm Gamma point_rebased (eqT S xf yf))).
  { exact (Logic.proj2 (equation_comparison_endpoints _ _ _ _ _ _ _ group_formed)). }
  assert (main_type : derivable Sigma (j_tm Gamma (identity_top_from_outgoing checked) (eqT (eqT S xf yf) actual_top point_rebased))).
  {
    unfold identity_top_from_outgoing.
    pose proof (normalization_finish_from_pastes_typed Sigma Gamma variance side W X (on (f u)) (on z)
      x xa xa xf xd y ya yb yf yd first last outer_total_m outer_total_k outer_lower_m outer_lower_k
      action_m action_k point_incoming point_outgoing middle raw r_point start core_check incoming_normalized checked
      registry W_type X_type (on_type _ f_type) (on_type _ z_type)) as finish.
    unfold F.normalization_finish_type, F.pointwise in finish.
    rewrite whole_top_shape in finish.
    eapply finish.
    - exact actual_top_type.
    - exact point_type.
    - unfold N.identity_cone_normalization_type, cone_normalization_type in start_type.
      destruct normalized_total_lower_shapes as [first_shape second_shape].
      rewrite first_shape, second_shape in start_type.
      unfold F.start_type, ChiRightEquationNormalizationStep.previous_type, ChiRightEquationNormalizationStep.previous in *.
      exact start_type.
    - cbv beta zeta delta [F.middle_type F.middle identity_geometry_equation_type ChiRightIdentityTransportAction.identity_transport_equation_type
        ChiRightIdentityTransportAction.raw_path ChiRightIdentityTransportAction.raw ChiRightIdentityTransportAction.canonical
        r_point core_check action_term identity_geometry_equation] in core_type |- *.
      exact core_type.
    - cbv beta iota zeta delta [F.left_type F.normalization_left_paste incoming_identity_boundary_type
        ChiRightIdentityLeftBoundary.lhs ChiRightIdentityLeftBoundary.old ChiRightIdentityLeftBoundary.new
        ChiRightIdentityLeftBoundary.right_face ChiRightIdentityLeftBoundary.post_arrow ChiRightIdentityLeftBoundary.post_path
        ChiRightIdentityLeftBoundary.l ChiRightIdentityLeftBoundary.third ChiRightIdentityLeftBoundary.second
        ChiRightIdentityLeftBoundary.first ChiRightIdentityLeftBoundary.middle
        ChiRightIdentityLeftBoundary.flat_move ChiRightIdentityLeftBoundary.before ChiRightIdentityLeftBoundary.inter
        ChiRightIdentityLeftBoundary.move_X ChiRightIdentityLeftBoundary.post_eq_boundary ChiRightIdentityLeftBoundary.lift_path
        ChiRightIdentityLeftBoundary.face0 ChiRightIdentityLeftBoundary.face1 ChiRightIdentityLeftBoundary.face2
        ChiRightIdentityLeftBoundary.normalized0 ChiRightIdentityLeftBoundary.normalized1 ChiRightIdentityLeftBoundary.raw_X
        ChiRightIdentityLeftBoundary.step ChiRightIdentityLeftBoundary.source_eq ChiRightIdentityLeftBoundary.total_eq
        ChiRightIdentityLeftBoundary.l2_boundary ChiRightIdentityLeftBoundary.r2_boundary ChiRightIdentityLeftBoundary.l3_boundary ChiRightIdentityLeftBoundary.r3_boundary
        ChiRightIdentityLeftBoundary.l4_boundary ChiRightIdentityLeftBoundary.r4_boundary ChiRightIdentityLeftBoundary.l5_boundary ChiRightIdentityLeftBoundary.r5_boundary
        ChiRightIdentityLeftBoundary.L_boundary ChiRightIdentityLeftBoundary.R_boundary
        ChiRightIdentityGeometry.m2 ChiRightIdentityGeometry.m1 ChiRightIdentityGeometry.m0
        ChiRightIdentityGeometry.result ChiRightIdentityGeometry.raw
        ChiRightEquationNormalizationStep.normalized_left ChiRightConeNormalizationStep.post_move ChiRightConeNormalizationStep.old_m
        right_total_first_moved U.m_at_t Q.restrict_m ChiRightConePrecomposition.precomposed_right_first
        ChiRightPrecomposeNormalizationInstance.inter_m outer_total_m outer_lower_m] in incoming_type |- *.
      exact incoming_type.
    - exact outgoing_type.
  }
  unfold identity_top_comparison, Actual.identity_precomposition_top_type.
  rewrite point_comparison_type_shape.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on (f u)) (on z)
    xf yf r1 registry r1_type) as (xf_type & yf_type).
  pose proof (normalization_point_finish_typed Sigma Gamma variance side W X (on (f u)) (on z) xf yf
    actual_top point_rebased r1 (identity_top_from_outgoing checked) grouped_point
    W_type X_type (on_type _ f_type) (on_type _ z_type) xf_type yf_type actual_top_type point_type
    r1_type main_type group_type) as finished.
  exact finished.
Qed.
End Top.

Section ChiRightUnrestrictionUniversalContractionProofs.
(* Read the unrestriction comparison on the canonical right-cone lift. *)
Import ListNotations.

Local Strategy 1000 [thenm postc glue].

Section Universal.
Context (variance : sign) (side : side) (E X p T u u' ell V h : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation W := (gen H 0).
Local Abbreviation t := (gen H 1).
Local Abbreviation z := (gen H 2).
Local Abbreviation m := (ChiRightUnrestriction.original_m variance side E X p T u u' ell V h).
Local Abbreviation k := (ChiRightUnrestriction.original_k variance side E X p T u u' ell V h).
Local Abbreviation r := (ChiRightUnrestriction.original_r variance side E X p T u u' ell V h).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation U := (gen R 0).
Local Abbreviation pi := (gen R 1).
Local Abbreviation rho := (chi_right_restriction variance side E X p T u u' ell V h).
Local Abbreviation obs := (thenm W U T rho pi).
Local Abbreviation natural := (chi_restriction_first_coordinate variance side E X p T u u' ell V h).
Local Abbreviation canonical := (right_first_arrow_coordinate_beta variance side E X p T u u' ell W s z m k r).
Local Abbreviation old := (right_unrestriction_pullback_section_square variance side E X p T u u' ell V h).
Local Abbreviation new := (reverse_map_equality W T obs s canonical).
Local Abbreviation unrestrict coord := (right_unrestriction_of_map variance side E X p T u u' ell V h W t rho coord).
Local Abbreviation returned := (right_restriction_return variance side E X p T u u' ell V h).
Local Abbreviation frame_eval :=
  (ChiRightUnrestrictionMorphismContraction.evaluated variance side E X p T u u' ell V h W t z m k r).
Local Definition coord_comparison :=
  reverse_coordinate_comparison W T obs s natural canonical
    (right_restriction_canonical_coordinate variance side E X p T u u' ell V h).
Local Definition change_coord :=
  right_unrestriction_of_map_coordinate_congruence variance side E X p T u u' ell V h W t rho old new coord_comparison.
Local Definition change_equation :=
  reverse_map_equality W W frame_eval (unrestrict new)
    (right_unrestriction_carried_to_explicit variance side E X p T u u' ell V h W s z m k r t new).
Local Definition identity_point q :=
  right_identity_unrestriction_point variance side E X p T u u' ell V h W t z m k r q.
Definition right_unrestriction_universal_contraction q :=
  cylinder_endpoint_chain W W (unrestrict old) (unrestrict new) returned change_coord
    (cylinder_endpoint_chain W W (unrestrict new) frame_eval returned change_equation
      (right_unrestriction_morphism_contraction variance side E X p T u u' ell V h W t z m k r (identity_point q))).

Local Lemma universal_cone_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma W star) /\
  derivable Sigma (j_tm Gamma t (mapT W V)) /\
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries R))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  pose proof (ChiRightUnrestriction.right_restriction_generators_typed variance side E X p T u u' ell V h
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V (thenm V T E h u) (thenm V T E h u')
    (pre_lift_cell variance side V T E h u u' ell) W t z (gen H 3) (gen H 4) (gen H 5) fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E V (thenm V T E h u) W t z (gen H 3) left)
    as (W_type & t_type & _).
  pose proof (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell V h
    W t z (gen H 3) (gen H 4) (gen H 5) registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type fields)
    as cone.
  change (derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries R)))) in cone.
  exact (conj W_type (conj t_type cone)).
Qed.

Theorem right_unrestriction_universal_contraction_typed Sigma Gamma q :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma q (eqm W W
    (ChiRightIdentityActualCone.explicit_precomposed_return variance side E X p T u u' ell V h W t z m k r) returned)) ->
  derivable Sigma (j_tm Gamma (right_unrestriction_universal_contraction q)
    (right_unrestriction_universal_comparison_type variance side E X p T u u' ell V h)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type q_type.
  destruct (universal_cone_typed Sigma Gamma registry E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type) as (W_type & t_type & cone).
  destruct (chi_right_structure Sigma Gamma variance side E X p T u u' ell
    registry E_type X_type p_type T_type u_type u'_type ell_type) as (signature & _).
  pose proof (right_restriction_canonical_coordinate_typed variance side E X p T u u' ell V h Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type) as canon_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry canon_path)) as canon_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ canon_formed) as (paths & natural_type & canonical_type & _).
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ paths) as (obs_type & s_type).
  pose proof (reverse_coordinate_comparison_typed Sigma Gamma W T obs s natural canonical _
    W_type T_type obs_type s_type natural_type canonical_type canon_path) as coordinate.
  pose proof (reverse_map_equality_typed Sigma Gamma W T obs s canonical W_type T_type obs_type s_type canonical_type) as new_type.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r cone)
    as (restricted_left & base_type & top_type).
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W s z m k r signature
    restricted_left base_type top_type) as rho_type.
  assert (rho_shape : rho = lft R [r;k;m;z;s;W] 0) by now rewrite ChiRightRestrictionPoint.right_restriction_at_generators.
  rewrite <- rho_shape in rho_type.
  pose proof (right_unrestriction_of_map_coordinate_congruence_typed variance side E X p T u u' ell V h W t rho
    Sigma Gamma old new coord_comparison registry E_type X_type p_type T_type u_type u'_type ell_type
    V_type W_type h_type t_type rho_type coordinate) as coordinate_path.
  pose proof (right_unrestriction_carried_to_explicit_typed variance side E X p T u u' ell V h W s z m k r t new
    Sigma Gamma registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type signature cone
    ltac:(now rewrite <- rho_shape)) as equation_path.
  assert (explicit_shape :
    ChiRightConePrecompositionInput.precomposed_right_equation_from_whiskered variance side W W E X T (id_ob W)
      p u u' ell s z m k
      (ChiRightUnrestrictionMorphismPoint.explicit variance side E X p T u u' ell W s z m k r) =
    ChiRightConePrecomposition.precomposed_right_equation variance side W W E X T (id_ob W) p u u' ell s z m k r).
  {
    replace (ChiRightUnrestrictionMorphismPoint.explicit variance side E X p T u u' ell W s z m k r)
      with (ChiRightConePrecompositionInput.original_whiskered variance side W W E X T (id_ob W) p u u' ell s z m k r).
    - exact (ChiRightConePrecompositionInput.precomposed_right_equation_from_whiskered_original
        variance side W W E X T (id_ob W) p u u' ell s z m k r).
    - unfold ChiRightUnrestrictionMorphismPoint.explicit, ChiRightConePrecompositionInput.original_whiskered,
        ChiRightConePrecompositionInput.post_m, ChiRightConePrecompositionInput.composed, ChiRightConePrecompositionInput.post_prefix,
        ChiRightConePrecompositionInput.prefix, ChiRightConePrecompositionInput.a, ChiRightConePrecompositionInput.b,
        ChiRightConePrecompositionInput.base, ChiRightConeRebase.prefix_compose, ChiRightPrecomposeDirected.seq_.
      reflexivity.
  }
  pose proof (right_identity_unrestriction_point_typed variance side E X p T u u' ell V h W t z m k r
    Sigma Gamma q registry signature cone E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type)
    as point_rule.
  assert (point_checked : derivable Sigma (j_tm Gamma (identity_point q)
    (right_identity_unrestriction_point_type variance side E X p T u u' ell V h W t z m k r))).
  {
    apply point_rule.
    unfold right_unrestriction_from_whiskered_equation.
    rewrite explicit_shape.
    unfold ChiRightUnrestrictionMorphismPointAssembly.returned, ChiRightIdentityActualCone.explicit_precomposed_return, right_restriction_return in *.
    exact q_type.
  }
  rewrite <- ChiRightUnrestrictionMorphismContraction.right_morphism_point_instance in point_checked.
  pose proof (right_unrestriction_morphism_contraction_typed variance side E X p T u u' ell V h W t z m k r Sigma Gamma
    (identity_point q) registry signature cone E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type point_checked)
    as middle.
  rewrite ChiRightUnrestrictionMorphismContraction.right_morphism_lift_instance in middle.
  lazymatch type of middle with derivable _ (j_tm _ ?term _) =>
    change (derivable Sigma (j_tm Gamma term (eqm W W frame_eval returned))) in middle
  end.
  assert (eq_path : derivable Sigma (j_tm Gamma
    (right_unrestriction_carried_to_explicit variance side E X p T u u' ell V h W s z m k r t new)
    (eqm W W frame_eval (unrestrict new)))).
  {
    unfold frame_eval, ChiRightUnrestrictionMorphismContraction.evaluated.
    rewrite rho_shape in equation_path |- *.
    unfold right_unrestriction_carried_to_explicit_type in equation_path.
    exact equation_path.
  }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry coordinate_path)) as coordinate_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry middle)) as middle_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ coordinate_type) as (old_typed & new_typed).
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ middle_type) as (frame_typed & returned_typed).
  pose proof (reverse_map_equality_typed Sigma Gamma W W frame_eval (unrestrict new) _
    W_type W_type frame_typed new_typed eq_path) as reversed.
  unfold right_unrestriction_universal_contraction, right_unrestriction_universal_comparison_type.
  exact (cylinder_endpoint_chain_typed Sigma Gamma W W (unrestrict old) (unrestrict new) returned _ _
    W_type W_type old_typed new_typed returned_typed coordinate_path
    (cylinder_endpoint_chain_typed Sigma Gamma W W (unrestrict new) frame_eval returned _ _
      W_type W_type new_typed frame_typed returned_typed reversed middle)).
Qed.
Definition right_unrestriction_universal_return :=
  right_unrestriction_universal_contraction
    (identity_precomposition_return variance side E X p T u u' ell V h W t z m k r
      (identity_top_comparison variance side E X p T u u' ell V h W t z m k r
        (identity_top_outgoing_comparison variance side E X p T u u' ell V h W t z m k r
          (identity_top_accumulation variance side E X p T u u' ell V h W t z k)))).

Theorem right_unrestriction_universal_return_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma right_unrestriction_universal_return
    (right_unrestriction_universal_comparison_type variance side E X p T u u' ell V h)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type.
  destruct (universal_cone_typed Sigma Gamma registry E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type) as (W_type & t_type & cone).
  pose proof (identity_top_outgoing_comparison_typed variance side E X p T u u' ell V h W t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type cone) as outgoing.
  destruct (identity_precomposition_return_data_typed variance side E X p T u u' ell V h W t z m k r Sigma Gamma
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type cone)
    as ((actual_top_type & r1_type) & return_typed).
  pose proof (identity_top_comparison_typed variance side E X p T u u' ell V h W t z m k r Sigma Gamma _
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type cone outgoing
    actual_top_type r1_type) as upper.
  pose proof (return_typed _ upper) as pointwise.
  exact (right_unrestriction_universal_contraction_typed Sigma Gamma _
    registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type pointwise).
Qed.
End Universal.
End ChiRightUnrestrictionUniversalContractionProofs.
