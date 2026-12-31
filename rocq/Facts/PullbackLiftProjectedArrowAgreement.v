(* The two projected arrows over the original base agree via the pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality DirectedEndpointTransportLaws FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  FibrationUnaryWhiskering LiftArrowTransformEquations Presupposition ProductProjectionTyping PullbackArrowSquareTransport
  PullbackSquarePastingLaws PrependMapPathComparison PullbackFormation PullbackLiftBaseEquation PullbackLiftBaseNormalization PullbackLiftTargetPathComparison
  PullbackLiftTargetProjectionCompatibility PullbackLiftTotalArrow PullbackLiftTotalNormalization
  PullbackSquareProjectionCompatibility ResultTypeFormation SphereBridgeTyping UnaryArrowTransport UnaryMapEquations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta reverse_map_equality.

Section Agreement.
Context (variance : sign) (side : side) (E S X p t a o ell old_equation : tm).
Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition T := gen R 0.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition phi := gen Q 3.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition g_E := thenm W B E g e.
Local Definition g_S := thenm W B S g q.
Local Definition t_E := thenm W B E target e.
Local Definition t_S := thenm W B S target q.
Local Definition src_E := thenm W E X g_E p.
Local Definition src_S := thenm W S X g_S t.
Local Definition dst_E := thenm W E X t_E p.
Local Definition dst_S := thenm W S X t_S t.
Local Definition f_X := thenm W S X f t.
Local Definition source_square := pullback_lift_source_square variance side E S X p t.
Local Definition target_square := pullback_lift_target_square_path variance side E S X p t a o.
Local Definition target_path := pullback_lift_target_path variance side E S X p t a o.
Local Definition base_path := pullback_lift_base_post_beta variance side E S X p t a o.
Local Definition source_inv := reverse_map_equality W X src_E src_S source_square.
Local Definition target_inv := reverse_map_equality W X dst_E dst_S target_square.
Local Definition projected_E :=
  post_lift_cell variance side W E X g_E t_E (pullback_lift_total_arrow variance side E S X p t a o ell) p.
Local Definition projected_S :=
  post_lift_cell variance side W S X g_S t_S (pullback_lift_base_arrow variance side E S X p t a o) t.
Local Definition adjusted :=
  pullback_comma_cell variance side W B E S X g e q p t (gen P 3) f phi.
Local Definition input := post_lift_cell variance side W S X g_S f phi t.
Local Definition move := PullbackLiftTotalArrow.move_lift_leg variance side W X.
Local Definition ra := reflT (mapT W X) src_E.
Local Definition normalized_E := move src_E f_X src_E dst_E ra target_path adjusted.
Local Definition moved_input := move src_S f_X src_E f_X source_square (reflT (mapT W X) f_X) input.
Local Definition half_moved := move src_E f_X src_E dst_E ra target_path moved_input.
Local Definition fully_moved := move src_S f_X src_E dst_E source_square target_path input.
Local Definition normalized_S := move src_S f_X src_S dst_S (reflT (mapT W X) src_S) base_path input.
Local Definition align m := move src_E dst_E src_S dst_S source_inv target_inv m.
Local Definition chord z w u h k := directed_arrow_equality_chain variance side W X src_S dst_S z w u h k.

Local Definition E_eq := pullback_lift_total_normalization variance side E S X p t a o ell old_equation.
Local Definition S_eq := pullback_lift_base_normalization variance side E S X p t a o.
Local Definition adjusted_eq := pullback_lift_adjusted_normalization variance side E S X p t.
Local Definition normalized_eq := lift_transport_arrow_equation variance side W X src_E f_X src_E dst_E ra target_path
  adjusted moved_input adjusted_eq.
Local Definition combined_eq := single_end_transports variance side W X src_S f_X src_E dst_E source_square target_path input.
Local Definition target_coherence := pullback_lift_target_projection_compatibility variance side E S X p t a o.

Definition pullback_lift_projected_arrow_agreement_type :=
  eqT (arrv variance side W X src_S dst_S) (align projected_E) projected_S.

Definition pullback_lift_projected_arrow_agreement :=
  let e0 := lift_transport_arrow_equation variance side W X src_E dst_E src_S dst_S source_inv target_inv
    projected_E normalized_E E_eq in
  let e1 := lift_transport_arrow_equation variance side W X src_E dst_E src_S dst_S source_inv target_inv
    normalized_E half_moved normalized_eq in
  let e2 := lift_transport_arrow_equation variance side W X src_E dst_E src_S dst_S source_inv target_inv
    half_moved fully_moved combined_eq in
  let e3 := pullback_arrow_square_transport variance side W X src_E src_S dst_E dst_S f_X
    source_square target_square target_path base_path target_coherence input in
  let e4 := directed_arrow_equality_reverse variance side W X src_S dst_S projected_S normalized_S S_eq in
  chord (align projected_E) normalized_S projected_S
    (chord (align projected_E) (align fully_moved) normalized_S
      (chord (align projected_E) (align half_moved) (align fully_moved)
        (chord (align projected_E) (align normalized_E) (align half_moved) e0 e1) e2) e3) e4.

Local Lemma chord_typed Σ Γ z w u h k :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ src_S (mapT W X)) -> derivable Σ (j_tm Γ dst_S (mapT W X)) ->
  derivable Σ (j_tm Γ h (eqT (arrv variance side W X src_S dst_S) z w)) ->
  derivable Σ (j_tm Γ k (eqT (arrv variance side W X src_S dst_S) w u)) ->
  derivable Σ (j_tm Γ (chord z w u h k) (eqT (arrv variance side W X src_S dst_S) z u)).
Proof.
  intros registry W_type X_type src_type dst_type h_type k_type.
  assert (parts : forall variance side r s, derivable Σ (j_ty Γ (eqT (arrv variance side W X src_S dst_S) r s)) ->
    derivable Σ (j_tm Γ r (arrv variance side W X src_S dst_S)) /\
    derivable Σ (j_tm Γ s (arrv variance side W X src_S dst_S))).
  { intros [] [] r s formed; now apply typed_cell_endpoints in formed. }
  destruct (parts _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry h_type))) as [z_type w_type].
  destruct (parts _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry k_type))) as [_ u_type].
  exact (directed_arrow_equality_chain_typed Σ Γ variance side W X src_S dst_S z w u h k
    registry W_type X_type src_type dst_type z_type w_type u_type h_type k_type).
Qed.

Local Lemma total_normalization_type_shape :
  pullback_lift_total_normalization_type variance side E S X p t a o ell =
  eqT (arrv variance side W X src_E dst_E) projected_E normalized_E.
Proof.
  cbv [pullback_lift_total_normalization_type PullbackLiftTotalNormalization.projected PullbackLiftTotalNormalization.result
    PullbackLiftTotalNormalization.g_X PullbackLiftTotalNormalization.target_X PullbackLiftTotalNormalization.pE
    PullbackLiftTotalNormalization.adjusted PullbackLiftTotalNormalization.post PullbackLiftTotalNormalization.move
    projected_E normalized_E ra move].
  reflexivity.
Qed.

Local Lemma base_normalization_type_shape :
  pullback_lift_base_normalization_type variance side E S X p t a o =
  eqT (arrv variance side W X src_S dst_S) projected_S normalized_S.
Proof.
  cbv [pullback_lift_base_normalization_type PullbackLiftBaseNormalization.source_in
    PullbackLiftBaseNormalization.projected PullbackLiftBaseNormalization.result PullbackLiftBaseNormalization.base_arrow
    PullbackLiftBaseNormalization.point_S PullbackLiftBaseNormalization.pref_S PullbackLiftBaseNormalization.leg_S
    projected_S normalized_S input move].
  reflexivity.
Qed.

Local Lemma adjusted_normalization_type_shape :
  pullback_lift_adjusted_normalization_type variance side E S X p t =
  eqT (arrv variance side W X src_E f_X) adjusted moved_input.
Proof.
  rewrite pullback_lift_adjusted_normalization_shape.
  cbv [PullbackLiftBaseNormalization.adjusted PullbackLiftBaseNormalization.source_in
    PullbackLiftBaseNormalization.point_E PullbackLiftBaseNormalization.point_S PullbackLiftBaseNormalization.leg_E
    PullbackLiftBaseNormalization.leg_S PullbackLiftBaseNormalization.pref_E PullbackLiftBaseNormalization.pref_S
    adjusted moved_input input move].
  reflexivity.
Qed.

Local Lemma target_commutation_type_shape :
  pullback_lift_target_projection_compatibility_type variance side E S X p t a o =
  PullbackArrowSquareTransport.target_coherence W X dst_E dst_S f_X target_square target_path base_path.
Proof.
  cbv [pullback_lift_target_projection_compatibility_type pullback_square_projection_compatibility_type
    pasted_square_cancellation_type PullbackSquarePastingLaws.chain PullbackArrowSquareTransport.target_coherence
    PullbackArrowSquareTransport.chain PullbackSquareProjectionCompatibility.left PullbackSquareProjectionCompatibility.right
    PullbackSquareProjectionCompatibility.left_given PullbackSquareProjectionCompatibility.right_given
    PullbackSquareProjectionCompatibility.map_E PullbackSquareProjectionCompatibility.map_S PullbackSquareProjectionCompatibility.k
    PullbackSquareProjectionCompatibility.assoc_E PullbackSquareProjectionCompatibility.assoc_S
    PullbackSquareProjectionCompatibility.L PullbackSquareProjectionCompatibility.R PullbackSquareProjectionCompatibility.restricted
    PullbackSquareProjectionCompatibility.post_E PullbackSquareProjectionCompatibility.post_S
    target_square pullback_lift_target_square_path PullbackLiftBaseNormalization.square_path three
    target_path pullback_lift_target_path PrependMapPathComparison.chain pullback_lift_target_total_post_beta
    base_path pullback_lift_base_post_beta dst_E dst_S t_E t_S target B W T Q R P e q f f_X
    PullbackSquareProjectionCompatibility.beta_E PullbackSquareProjectionCompatibility.beta_S
    PullbackSquareProjectionCompatibility.args PullbackSquareProjectionCompatibility.P PullbackSquareProjectionCompatibility.U
    PullbackSquareProjectionCompatibility.u PullbackSquareProjectionCompatibility.v
    PullbackSquareProjectionCompatibility.u_X PullbackSquareProjectionCompatibility.v_X
    PullbackLiftTargetProjectionCompatibility.W PullbackLiftTargetProjectionCompatibility.g_E
    PullbackLiftTargetProjectionCompatibility.f PullbackLiftTargetProjectionCompatibility.square
    PullbackLiftTargetProjectionCompatibility.P PullbackLiftTargetProjectionCompatibility.Q
    PullbackLiftTargetProjectionCompatibility.h PullbackLiftTargetProjectionCompatibility.T
    PullbackLiftTargetProjectionCompatibility.R PullbackLiftTargetProjectionCompatibility.b
    PullbackLiftTargetProjectionCompatibility.f_X PullbackLiftTargetProjectionCompatibility.comparison
    PullbackLiftTargetPathComparison.new_X PullbackLiftTargetPathComparison.new_E PullbackLiftTargetPathComparison.old_X
    PullbackLiftTargetPathComparison.old_E PullbackLiftTargetPathComparison.target_square PullbackLiftTargetPathComparison.beta
    PullbackLiftTargetPathComparison.P PullbackLiftTargetPathComparison.Q PullbackLiftTargetPathComparison.R
    PullbackLiftTargetPathComparison.W PullbackLiftTargetPathComparison.T PullbackLiftTargetPathComparison.h
    PullbackLiftTargetPathComparison.f_X PullbackLiftTargetPathComparison.b PullbackLiftTargetPathComparison.f
    PullbackLiftBaseNormalization.point_E PullbackLiftBaseNormalization.point_S PullbackLiftBaseNormalization.leg_E
    PullbackLiftBaseNormalization.leg_S PullbackLiftBaseNormalization.pref_E PullbackLiftBaseNormalization.pref_S
    PullbackLiftBaseNormalization.e_X PullbackLiftBaseNormalization.q_X PullbackLiftBaseNormalization.target
    PullbackLiftBaseNormalization.beta PullbackLiftBaseNormalization.B PullbackLiftBaseNormalization.W
    PullbackLiftBaseNormalization.e PullbackLiftBaseNormalization.q PullbackLiftBaseNormalization.P PullbackLiftBaseNormalization.Q
    PullbackLiftBaseNormalization.f
    pullback_lift_target pullback_lift_target_to_total pullback_lift_target_over into_pull].
  reflexivity.
Qed.

Local Lemma moved_agreement_type_shape :
  pullback_arrow_square_transport_type variance side W X src_E src_S dst_E dst_S f_X
    source_square target_square target_path base_path input =
  eqT (arrv variance side W X src_S dst_S) (align fully_moved) normalized_S.
Proof. reflexivity. Qed.

Theorem pullback_lift_projected_arrow_agreement_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ o (eqm T X (thenm T E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ ell (arrv variance side T E (gen R 1) a)) ->
  derivable Σ (j_tm Γ old_equation
    (lift_ty variance side E X p T (gen R 1) (gen R 2) (gen R 3) 3 a o ell (var 0) (var 0))) ->
  derivable Σ (j_tm Γ pullback_lift_projected_arrow_agreement pullback_lift_projected_arrow_agreement_type).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type ell_type old_c.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type square_type].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & f_type & phi_type).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o registry
    E_type S_type X_type p_type t_type a_type o_type) as [target_type [beta_type _]].
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type E_type g_type e_type) as g_E_type.
  pose proof (thenm_typed Σ Γ W B S g q W_type B_type S_type g_type q_type) as g_S_type.
  pose proof (thenm_typed Σ Γ W B E target e W_type B_type E_type target_type e_type) as t_E_type.
  pose proof (thenm_typed Σ Γ W B S target q W_type B_type S_type target_type q_type) as t_S_type.
  pose proof (thenm_typed Σ Γ W E X g_E p W_type E_type X_type g_E_type p_type) as src_E_type.
  pose proof (thenm_typed Σ Γ W S X g_S t W_type S_type X_type g_S_type t_type) as src_S_type.
  pose proof (thenm_typed Σ Γ W E X t_E p W_type E_type X_type t_E_type p_type) as dst_E_type.
  pose proof (thenm_typed Σ Γ W S X t_S t W_type S_type X_type t_S_type t_type) as dst_S_type.
  pose proof (thenm_typed Σ Γ W S X f t W_type S_type X_type f_type t_type) as f_X_type.
  pose proof (post_lift_cell_typed Σ Γ variance side W S X g_S f phi t registry W_type S_type X_type
    g_S_type f_type phi_type t_type) as input_type.
  pose proof (sphere_post_equation_typed Σ Γ W S X t_S f (pullback_lift_target_over variance side E S X p t a o) t registry
    W_type S_type X_type t_S_type f_type beta_type t_type) as base_path_type.
  pose proof (PullbackLiftBaseNormalization.square_path_typed variance side E S X p t Σ Γ g registry
    W_type B_type E_type S_type X_type g_type e_type q_type p_type t_type square_type) as source_square_type.
  pose proof (PullbackLiftBaseNormalization.square_path_typed variance side E S X p t Σ Γ target registry
    W_type B_type E_type S_type X_type target_type e_type q_type p_type t_type square_type) as target_square_type.
  pose proof (reverse_map_equality_typed Σ Γ W X src_E src_S source_square W_type X_type
    src_E_type src_S_type source_square_type) as source_inv_type.
  pose proof (reverse_map_equality_typed Σ Γ W X dst_E dst_S target_square W_type X_type
    dst_E_type dst_S_type target_square_type) as target_inv_type.
  destruct (pullback_lift_target_path_comparison_typed variance side E S X p t a o Σ Γ registry E_type S_type
    X_type p_type t_type a_type o_type) as [target_path_type _].
  pose proof (unary_map_refl_typed Σ Γ W X src_E W_type X_type src_E_type) as ra_type.
  destruct (pullback_lift_base_normalization_typed variance side E S X p t a o Σ Γ registry
    E_type S_type X_type p_type t_type a_type o_type) as [adj_eq S_eq_type].
  rewrite adjusted_normalization_type_shape in adj_eq.
  pose proof (pullback_lift_total_normalization_typed variance side E S X p t a o ell old_equation Σ Γ
    registry E_type S_type X_type p_type t_type a_type o_type ell_type old_c) as E_eq_type.
  rewrite total_normalization_type_shape in E_eq_type.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X src_E dst_E src_S dst_S source_inv target_inv
    projected_E normalized_E E_eq registry W_type X_type src_E_type dst_E_type src_S_type dst_S_type
    source_inv_type target_inv_type E_eq_type) as eq0.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X src_E f_X src_E dst_E ra target_path
    adjusted moved_input adjusted_eq registry W_type X_type src_E_type f_X_type src_E_type dst_E_type
    ra_type target_path_type adj_eq) as norm_eq_type.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X src_E dst_E src_S dst_S source_inv target_inv
    normalized_E half_moved normalized_eq registry W_type X_type src_E_type dst_E_type src_S_type dst_S_type
    source_inv_type target_inv_type norm_eq_type) as eq1.
  pose proof (single_end_transports_typed Σ Γ variance side W X src_S f_X src_E dst_E source_square target_path input
    W_type X_type src_S_type f_X_type src_E_type dst_E_type source_square_type target_path_type input_type) as combined_eq_type.
  pose proof (lift_transport_arrow_equation_typed Σ Γ variance side W X src_E dst_E src_S dst_S source_inv target_inv
    half_moved fully_moved combined_eq registry W_type X_type src_E_type dst_E_type src_S_type dst_S_type
    source_inv_type target_inv_type combined_eq_type) as eq2.
  pose proof (pullback_lift_target_projection_compatibility_typed variance side E S X p t a o Σ Γ registry
    E_type S_type X_type p_type t_type a_type o_type) as target_coherence_type.
  rewrite target_commutation_type_shape in target_coherence_type.
  pose proof (pullback_arrow_square_transport_typed Σ Γ variance side W X src_E src_S dst_E dst_S f_X
    source_square target_square target_path base_path target_coherence input W_type X_type src_E_type src_S_type
    dst_E_type dst_S_type f_X_type source_square_type target_square_type target_path_type base_path_type
    target_coherence_type input_type) as eq3.
  rewrite moved_agreement_type_shape in eq3.
  rewrite base_normalization_type_shape in S_eq_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry S_eq_type)) as base_formed.
  assert (ends : forall variance side z w, derivable Σ (j_ty Γ (eqT (arrv variance side W X src_S dst_S) z w)) ->
    derivable Σ (j_tm Γ z (arrv variance side W X src_S dst_S)) /\
    derivable Σ (j_tm Γ w (arrv variance side W X src_S dst_S))).
  { intros [] [] z w formed; now apply typed_cell_endpoints in formed. }
  destruct (ends _ _ _ _ base_formed) as [projected_S_type normalized_S_type].
  pose proof (directed_arrow_refl_typed Σ Γ variance side W X src_S dst_S projected_S registry projected_S_type) as refl_S.
  pose proof (LaxCommaProjectionTransport.chain_typed Σ Γ variance side W X src_S dst_S projected_S normalized_S projected_S
    S_eq _ W_type X_type src_S_type dst_S_type projected_S_type normalized_S_type projected_S_type S_eq_type refl_S) as eq4.
  pose proof (chord_typed Σ Γ _ _ _ _ _ registry W_type X_type src_S_type dst_S_type eq0 eq1) as eq01.
  pose proof (chord_typed Σ Γ _ _ _ _ _ registry W_type X_type src_S_type dst_S_type eq01 eq2) as eq012.
  pose proof (chord_typed Σ Γ _ _ _ _ _ registry W_type X_type src_S_type dst_S_type eq012 eq3) as eq0123.
  exact (chord_typed Σ Γ _ _ _ _ _ registry W_type X_type src_S_type dst_S_type eq0123 eq4).
Qed.
End Agreement.
