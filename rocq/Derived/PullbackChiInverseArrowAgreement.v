(* The reconstructed total arrow and the given base arrow agree at the pullback. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ChiInverseTargetEndpointAlgebra ChiInverseSourceEndpointAlgebra ChiInverseLeftArrowRegrouping DirectedFourEndpointRegrouping DirectedArrowEquality EndpointPathNormalForms PullbackChiFrame PullbackSquareAt FamilyPullbackCommaTyping FibrationPremiseTyping FibrationUnaryWhiskering
  LaxCommaProjectionTransport CanonicalCylinderEndpointCancellation Presupposition ProductProjectionTyping PullbackArrowEndpointCancellation PullbackEndpointProjectionPasting
  PullbackFormation PullbackLiftCylinderAgreement PullbackLiftTotalArrow RestrictedLiftProjection ResultTypeFormation
  ResidualFormation SignatureProjectionTyping SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightBaseCoordinate
  LeftConeArrowAtMap PullbackChiInverseArrow PullbackChiInverseBaseTriangle PullbackChiInverseLeftNormalization
  PullbackChiInverseRightNormalization PullbackChiInverseSourceAlignment PullbackChiInverseTargetAlignment
  PullbackChiRightFields PullbackChiRightProjection.
Import PrefixedLeftConeArrow ListNotations.

Local Lemma inverse_E_inputs Σ Γ variance side W E a b A B l r z :
  derivable Σ (j_tm Γ (PullbackLiftTotalArrow.move_lift_leg variance side W E a b A B l r z)
    (arrv variance side W E A B)) ->
  derivable Σ (j_tm Γ l (eqm W E A a)) /\
  derivable Σ (j_tm Γ r (eqm W E B b)) /\
  derivable Σ (j_tm Γ z (arrv variance side W E a b)).
Proof.
  destruct variance, side; intros typed;
    unfold PullbackLiftTotalArrow.move_lift_leg, move_unary_arrow, gencoh in typed;
    apply SignatureProjectionTyping.typed_coherence_arguments in typed;
    cbn [rev map app] in typed;
    apply arguments_ext_iff in typed as [prefix zt];
    apply arguments_ext_iff in prefix as [prefix second];
    apply arguments_ext_iff in prefix as [_ first];
    repeat split; assumption.
Qed.

Local Opaque thenm assoc3 postc pre wh cone_beta glue reverse_map_equality Lsg
  post_lift_cell pre_lift_cell PullbackLiftTotalArrow.move_lift_leg.

Section Agreement.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := part_of G 0.
Local Definition p := part_of G 1.
Local Definition W := PullbackChiRightProjection.W v s S X t G.
Local Definition J := PullbackChiInverseArrow.J v s S X t G.
Local Definition V := PullbackChiRightProjection.V v s S X t G.
Local Definition U := PullbackChiRightProjection.U S X t G.
Local Definition q := PullbackChiRightProjection.q S X t G.
Local Definition e := PullbackChiRightProjection.e S X t G.
Local Definition ha := PullbackChiRightProjection.ha v s S X t G.
Local Definition zU := PullbackChiRightProjection.z v s S X t G.
Local Definition S_source := thenm W U S ha q.
Local Definition S_target := thenm W U S zU q.
Local Definition k := PullbackChiRightProjection.k v s S X t G.
Local Definition source := PullbackChiInverseArrow.old_start v s S X t G.
Local Definition target := PullbackChiInverseArrow.old_target v s S X t G.
Local Definition source_amended := thenm W U E ha e.
Local Definition target_amended := thenm W U E zU e.
Local Definition source_path := PullbackChiInverseArrow.source_path v s S X t G.
Local Definition target_path := PullbackChiInverseArrow.target_path v s S X t G.
Local Definition a_sig := PullbackChiInverseArrow.J_sig v s S X t G.
Local Definition origin := pre_lift_cell v s W J E (PullbackChiInverseArrow.inv v s S X t G)
  (thenm J V E (gen a_sig 1) (PullbackChiInverseArrow.alpha v s S X t G)) (gen a_sig 2) (gen a_sig 3).
Local Definition xS := thenm W S X S_source t.
Local Definition yS := thenm W S X S_target t.
Local Definition given := post_lift_cell v s W S X S_source S_target k t.
Local Definition left_square := PullbackChiInverseRightNormalization.path_source v s S X t G.
Local Definition right_square := PullbackChiInverseRightNormalization.path_target v s S X t G.
Local Definition common_source := PullbackChiInverseRightNormalization.a4 v s S X t G.
Local Definition common_target := PullbackChiInverseRightNormalization.b4 v s S X t G.
Local Definition left_route := ChiInverseLeftArrowRegrouping.boundary W J E X
  (PullbackChiInverseLeftNormalization.inv v s S X t G) p
  (PullbackChiInverseLeftNormalization.a v s S X t G) (PullbackChiInverseLeftNormalization.A v s S X t G)
  (PullbackChiInverseLeftNormalization.P v s S X t G) common_source
  (PullbackChiInverseLeftNormalization.l v s S X t G) (PullbackChiInverseLeftNormalization.path_a v s S X t G)
  (PullbackChiInverseLeftNormalization.j v s S X t G).
Local Definition right_route := ChiInverseLeftArrowRegrouping.boundary W J E X
  (PullbackChiInverseLeftNormalization.inv v s S X t G) p
  (PullbackChiInverseLeftNormalization.b v s S X t G) (PullbackChiInverseLeftNormalization.C v s S X t G)
  (PullbackChiInverseLeftNormalization.Q v s S X t G) common_target
  (PullbackChiInverseLeftNormalization.r v s S X t G) (PullbackChiInverseLeftNormalization.path_b v s S X t G)
  (PullbackChiInverseLeftNormalization.k v s S X t G).
Local Definition left_path := DirectedFourEndpointRegrouping.regrouped_left W X
  (PullbackChiInverseRightNormalization.a1 v s S X t G) (PullbackChiInverseRightNormalization.a2 v s S X t G)
  (PullbackChiInverseRightNormalization.a3 v s S X t G) common_source
  (PullbackChiInverseRightNormalization.p2 v s S X t G) (PullbackChiInverseRightNormalization.p3 v s S X t G)
  (PullbackChiInverseRightNormalization.p4 v s S X t G).
Local Definition right_path := DirectedFourEndpointRegrouping.regrouped_right W X
  (PullbackChiInverseRightNormalization.b1 v s S X t G) (PullbackChiInverseRightNormalization.b2 v s S X t G)
  (PullbackChiInverseRightNormalization.b3 v s S X t G) common_target
  (PullbackChiInverseRightNormalization.q2 v s S X t G) (PullbackChiInverseRightNormalization.q3 v s S X t G)
  (PullbackChiInverseRightNormalization.q4 v s S X t G).
Local Definition left_norm := pullback_chi_inverse_left_normalization v s S X t G.
Local Definition right_norm := pullback_chi_inverse_right_normalization v s S X t G.
Local Definition compare := pullback_chi_inverse_base_arrow_comparison v s S X t G.
Local Definition source_align := pullback_chi_inverse_source_alignment v s S X t G.
Local Definition target_align := pullback_chi_inverse_target_alignment v s S X t G.

Local Lemma source_shape :
  pullback_chi_inverse_source_alignment_type v s S X t G =
  source_boundary_type W E X p source source_amended common_source source_path left_path left_route.
Proof.
  unfold pullback_chi_inverse_source_alignment_type, normalized_source_alignment_type,
    source_boundary_type, left_path, left_route.
  reflexivity.
Qed.
Local Lemma target_shape :
  pullback_chi_inverse_target_alignment_type v s S X t G =
  target_boundary_type W E X p target target_amended common_target target_path right_path right_route.
Proof.
  unfold pullback_chi_inverse_target_alignment_type, normalized_target_alignment_type,
    target_boundary_type, right_path, right_route.
  reflexivity.
Qed.

Local Definition D := common_source.
Local Definition F := common_target.
Local Definition shape := arrv v s W X D F.
Local Definition l0 := PullbackChiInverseLeftNormalization.left_a v s S X t G.
Local Definition r0 := PullbackChiInverseRightNormalization.right_a v s S X t G.
Local Definition h := PullbackChiRightProjection.h v s S X t G.
Local Definition u := thenm V E X (PullbackChiRightProjection.aE v s S X t G) p.
Local Definition j1 := gen a_sig 1.
Local Definition left_z := PullbackChiInverseLeftNormalization.C v s S X t G.
Local Definition right_z := PullbackChiInverseRightNormalization.b3 v s S X t G.
Local Definition inv := PullbackChiInverseArrow.inv v s S X t G.
Local Definition triangle := pullback_chi_inverse_base_triangle v s S X t G.
Local Definition left_original := prefixed_left_cone_arrow v s X V u J W inv j1 left_z l0.
Local Definition right_original := compared_left_cone_arrow v s X V u J W inv j1 left_z l0 h right_z r0 triangle.
Local Definition left_shared := pullback_chi_inverse_left_shared_arrow v s S X t G.
Local Definition right_shared := pullback_chi_inverse_right_shared_arrow v s S X t G.
Local Definition chain := directed_arrow_equality_chain v s W X D F.
Local Definition rev := directed_arrow_equality_reverse v s W X D F.
Local Definition shared :=
  chain right_shared right_original left_shared (rev right_original right_shared right_norm)
    (chain right_original left_original left_shared (rev left_original right_original compare) left_norm).
Local Definition left_cancel := cancellation_lhs v s W E X p source target D F left_route right_route origin.
Local Definition right_cancel := cancellation_rhs v s W E X p source_amended target_amended xS yS D F
  left_square right_square left_path right_path given.

Local Lemma shared_left : left_shared = left_cancel.
Proof. unfold left_shared, pullback_chi_inverse_left_shared_arrow, chi_inverse_left_arrow_after, left_cancel, cancellation_lhs. reflexivity. Qed.
Local Lemma shared_right : right_shared = right_cancel.
Proof. unfold right_shared, pullback_chi_inverse_right_shared_arrow, DirectedFourEndpointRegrouping.target, right_cancel, cancellation_rhs. reflexivity. Qed.

Definition pullback_chi_inverse_arrow_agreement :=
  pullback_arrow_endpoint_cancellation v s W E X p source target source_amended target_amended xS yS D F
    source_path target_path left_square right_square left_path right_path left_route right_route origin given
    source_align target_align shared.

Definition pullback_chi_inverse_arrow_agreement_type :=
  PullbackLiftCylinderAgreement.arrow_agrees v s W E S X source_amended target_amended S_source S_target
    (pullback_chi_inverse_E_arrow v s S X t G) k p t
    (reverse_map_equality W X (thenm W E X source_amended p) xS left_square)
    (reverse_map_equality W X (thenm W E X target_amended p) yS right_square).

Local Lemma agreement_shape :
  cancellation_type v s W E X p source target source_amended target_amended xS yS
    source_path target_path left_square right_square origin given = pullback_chi_inverse_arrow_agreement_type.
Proof. unfold cancellation_type, pullback_chi_inverse_arrow_agreement_type, PullbackLiftCylinderAgreement.arrow_agrees,
  pullback_chi_inverse_E_arrow. reflexivity. Qed.

Theorem pullback_chi_inverse_arrow_agreement_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_arrow_agreement pullback_chi_inverse_arrow_agreement_type).
Proof.
  intros checked St Xt tt family.
  pose proof (fun i => fibration_part_typed Σ Γ X v s G i family) as field.
  pose proof (field 0 ltac:(cbv; lia)) as Et.
  pose proof (field 1 ltac:(cbv; lia)) as pt.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ checked St Xt tt family)
    as (Wt & ht & zUt & _ & k_t & _).
  destruct (ordinary_family_pullback_lift_targets_typed Σ Γ v s S X t G checked Xt St tt family)
    as (Ut & _ & pulled_alpha_type & _ & _).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] V)
    (Logic.proj2 (term_presupposition _ _ _ _ checked ht))) as (_ & Vt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht pulled_alpha_type) as ha_t.
  pose proof (pull_first_projection_typed Σ Γ E S X p t checked Et St Xt pt tt) as et.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t checked Et St Xt pt tt) as [qt square].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et ha_t et) as aEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zUt et) as bEt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St ha_t qt) as aSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Ut St zUt qt) as bSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt aSt tt) as xSt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt St Xt bSt tt) as ySt.
  pose proof (post_lift_cell_typed Σ Γ v s W S X S_source S_target k t checked Wt St Xt aSt bSt k_t tt) as given_t.
  pose proof (pullback_square_at_typed Σ Γ W U E S X ha e q p t _ checked Wt Ut Et St Xt ha_t et qt pt tt square) as lsq.
  pose proof (pullback_square_at_typed Σ Γ W U E S X zU e q p t _ checked Wt Ut Et St Xt zUt et qt pt tt square) as rsq.
  destruct (pullback_chi_inverse_left_normalization_typed v s S X t G Σ Γ checked St Xt tt family) as [left_t _].
  pose proof (pullback_chi_inverse_right_normalization_typed v s S X t G Σ Γ checked St Xt tt family) as right_t.
  destruct (pullback_chi_inverse_base_triangle_typed v s S X t G Σ Γ checked St Xt tt family) as [_ comparison].
  change (derivable Σ (j_tm Γ compare (eqT shape left_original right_original))) in comparison.
  change (derivable Σ (j_tm Γ left_norm (eqT shape left_original left_shared))) in left_t.
  change (derivable Σ (j_tm Γ right_norm (eqT shape right_original right_shared))) in right_t.
  pose proof (pullback_chi_inverse_source_alignment_typed v s S X t G Σ Γ checked St Xt tt family) as lsa.
  pose proof (pullback_chi_inverse_target_alignment_typed v s S X t G Σ Γ checked St Xt tt family) as rsa.
  rewrite source_shape in lsa.
  rewrite target_shape in rsa.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lsa)) as lsa_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked rsa)) as rsa_type.
  apply typed_cell_endpoints in lsa_type as [left_route_t left_composed].
  apply typed_cell_endpoints in rsa_type as [right_route_t right_composed].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W X D (thenm W E X source_amended p) (thenm W E X source p)
    left_path (PullbackEndpointProjectionPasting.post_path W E X p source_amended source source_path) left_composed)
    as [left_path_t _].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Σ Γ W X F (thenm W E X target_amended p) (thenm W E X target p)
    right_path (PullbackEndpointProjectionPasting.post_path W E X p target_amended target target_path) right_composed)
    as [right_path_t _].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked left_path_t)) as lp_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked right_path_t)) as rp_type.
  apply typed_cell_endpoints in lp_type as [Dt _].
  apply typed_cell_endpoints in rp_type as [Ft _].
  (* Extract the exact unposted total-arrow transport already checked at E. *)
  pose proof (pullback_chi_inverse_E_arrow_typed v s S X t G Σ Γ checked St Xt tt family) as inverse_E_t.
  destruct (inverse_E_inputs Σ Γ v s W E source target source_amended target_amended source_path target_path origin inverse_E_t)
    as (source_path_t & target_path_t & origin_t).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked source_path_t)) as sf.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked target_path_t)) as tf.
  apply typed_cell_endpoints in sf as [_ source_t].
  apply typed_cell_endpoints in tf as [_ target_t].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X D F left_original left_shared _ checked left_t)
    as [lo ls].
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W X D F right_original right_shared _ checked right_t)
    as [ro rs].
  pose proof (directed_arrow_refl_typed Σ Γ v s W X D F left_original checked lo) as loid.
  pose proof (directed_arrow_refl_typed Σ Γ v s W X D F right_original checked ro) as roid.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X D F left_original right_original left_original
    _ _ Wt Xt Dt Ft lo ro lo comparison loid) as back.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ v s W X D F right_original right_shared right_original
    _ _ Wt Xt Dt Ft ro rs ro right_t roid) as right_back.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X D F right_original left_original left_shared
    _ _ checked Wt Xt Dt Ft back left_t) as middle.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X D F right_shared right_original left_shared
    _ _ checked Wt Xt Dt Ft right_back middle) as shared_t.
  change (derivable Σ (j_tm Γ shared (eqT shape right_shared left_shared))) in shared_t.
  rewrite shared_right, shared_left in shared_t.
  rewrite <- agreement_shape.
  exact (pullback_arrow_endpoint_cancellation_typed v s W E X p source target source_amended target_amended xS yS D F
    source_path target_path left_square right_square left_path right_path left_route right_route origin given
    source_align target_align shared Σ Γ checked Wt Et Xt pt source_t target_t aEt bEt xSt ySt Dt Ft
    source_path_t target_path_t lsq rsq left_path_t right_path_t left_route_t right_route_t origin_t given_t lsa rsa shared_t).
Qed.
End Agreement.
