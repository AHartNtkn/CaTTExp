(* Compare explicit precomposition with the canonical base-directed readout. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition FibrationUnaryWhiskering LaxCommaProjectionTransport ProductProjectionTyping
  PullbackEndpointProjectionPasting PullbackLiftTotalArrow SelfPullSupportingCoherences SourceSubstitution
  SphereBridgeTyping TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConePrecomposition ChiRightConeTyping
  ChiRightFirstArrowReadout ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiRightSecondArrowReadout
  ChiRightSecondCanonicalReadout ChiRightSecondPrecompositionPaths ChiRightSecondPrecompositionReadout ChiRightUpperLiftComponents.
Import ListNotations.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation inv := reverse_map_equality.

Section Cone.
Context (variance : sign) (side : side) (E X p T u u' ell W t z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation j := (lft R args 0).
Local Abbreviation U := (gen R 0).
Local Abbreviation s := (gen R 1).
Local Abbreviation y := (gen R 2).
Local Abbreviation k_R := (gen R 4).
Local Abbreviation proj := (thenm W U T j s).
Local Abbreviation a := (thenm W T E t u').
Local Abbreviation d := (thenm W T E proj u').
Local Abbreviation su := (thenm U T E s u').
Local Abbreviation f := (thenm W U E j su).
Local Abbreviation g := (thenm W U E j y).
Local Abbreviation on x := (thenm W E X x p).
Local Abbreviation n0 := (thenm W U X j (thenm U E X su p)).
Local Abbreviation n1 := (thenm W U X j (thenm U E X y p)).
Local Abbreviation p0 := (assoc3 W U E X j su p).
Local Abbreviation p1 := (assoc3 W U E X j y p).
Local Abbreviation assoc := (assoc3 W U T E j s u').
Local Abbreviation coord := (right_first_arrow_coordinate_beta variance side E X p T u u' ell W t z m k r).
Local Abbreviation total := (right_first_arrow_total_beta variance side E X p T u u' ell W t z m k r).
Local Abbreviation beta := (post W T E u' proj t coord).
Local Abbreviation L := (post W E X p d a beta).
Local Abbreviation Q := (post W E X p g z total).
Local Abbreviation left_leg := (ChiRightSecondPrecompositionPaths.leg W E X p f d a n0 assoc p0 beta).
Local Abbreviation right_leg := (ChiRightSecondPrecompositionPaths.target_leg W E X p g z n1 p1 total).
Local Abbreviation comparison := (right_second_canonical_readout variance side E X p T u u' ell W t z m k r).
Local Abbreviation raw := (term (right_upper_lift_arrow variance side E X p T u u' ell W t z m k r)).
Local Abbreviation posted_assoc := (post W E X p d f assoc).
Local Abbreviation posted_refl := (post W E X p g g (reflT (mapT W E) g)).

Definition right_carrier_second_precomposition_readout :=
  second_precomposition_flatten variance side W X (on a) (on z) n0 n1 (on f) (on g) (on d) (on g)
    left_leg right_leg p0 p1 posted_assoc posted_refl L Q k raw comparison
    (second_precomposition_source_comparison W E X p f d a n0 assoc p0 beta)
    (second_precomposition_target_comparison W E X p g z n1 p1 total).
Definition right_carrier_second_precomposition_readout_type :=
  eqT (arrv variance side W X (on d) (on g))
    (precomposed_right_second variance side W U E X T j p u' s y k_R)
    (move variance side W X (on a) (on z) (on d) (on g) L Q k).

Theorem right_carrier_second_precomposition_readout_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma right_carrier_second_precomposition_readout right_carrier_second_precomposition_readout_type).
Proof.
  intros registry T_type E_type X_type p_type u_type u'_type signature fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields)
    as (source & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source)
    as (W_type & t_type & z_type & m_type).
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r
    signature source k_type r_type) as j_type.
  pose proof (generated_structure_typed Sigma Gamma Last _ signature) as generated.
  change (derivable Sigma (j_args Gamma (gens R) (sg_ctx (entries R)))) in generated.
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell) as (width & _).
  assert (generators : gens R = [gen R 5;k_R;gen R 3;y;s;U]) by (unfold gens; now rewrite width).
  rewrite generators in generated.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell U s y (gen R 3) k_R (gen R 5)
    generated) as (target & k_R_type & _).
  destruct (read_left_cone Sigma Gamma variance side E T u U s y (gen R 3) target)
    as (U_type & s_type & y_type & _).
  pose proof (right_second_canonical_readout_typed variance side E X p T u u' ell W t z m k r Sigma Gamma
    registry T_type E_type X_type p_type u_type u'_type signature fields) as readout.
  destruct (right_first_arrow_normalized_typed variance side E X p T u u' ell W t z m k r Sigma Gamma
    registry T_type E_type u_type signature fields) as (coord_type & total_type & _).
  pose proof (thenm_typed Sigma Gamma W U T j s W_type U_type T_type j_type s_type) as proj_type.
  pose proof (thenm_typed Sigma Gamma W T E t u' W_type T_type E_type t_type u'_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W T E proj u' W_type T_type E_type proj_type u'_type) as d_type.
  pose proof (thenm_typed Sigma Gamma U T E s u' U_type T_type E_type s_type u'_type) as su_type.
  pose proof (thenm_typed Sigma Gamma W U E j su W_type U_type E_type j_type su_type) as f_type.
  pose proof (thenm_typed Sigma Gamma W U E j y W_type U_type E_type j_type y_type) as g_type.
  pose proof (fun x typed => thenm_typed Sigma Gamma W E X x p W_type E_type X_type typed p_type) as on_type.
  pose proof (fun x typed => thenm_typed Sigma Gamma U E X x p U_type E_type X_type typed p_type) as on_U_type.
  pose proof (fun x typed => thenm_typed Sigma Gamma W U X j (thenm U E X x p) W_type U_type X_type
    j_type (on_U_type x typed)) as nested_type.
  pose proof (assoc3_typed Sigma Gamma W U T E j s u' W_type U_type T_type E_type j_type s_type u'_type) as assoc_type.
  pose proof (fun x typed => assoc3_typed Sigma Gamma W U E X j x p W_type U_type E_type X_type j_type typed p_type) as aa.
  pose proof (sphere_post_equation_typed Sigma Gamma W T E proj t coord u' registry
    W_type T_type E_type proj_type t_type coord_type u'_type) as beta_type.
  pose proof (fun x y h xt yt ht => sphere_post_equation_typed Sigma Gamma W E X x y h p registry
    W_type E_type X_type xt yt ht p_type) as post_type.
  pose proof (post_type d a beta d_type a_type beta_type) as L_type.
  pose proof (post_type g z total g_type z_type total_type) as Q_type.
  pose proof (post_type d f assoc d_type f_type assoc_type) as reassociation_type.
  pose proof (unary_map_refl_typed Sigma Gamma W E g W_type E_type g_type) as identity_type.
  pose proof (post_type g g _ g_type g_type identity_type) as posted_identity_type.
  pose proof (second_precomposition_source_comparison_typed Sigma Gamma W E X p f d a n0 assoc p0 beta
    W_type E_type X_type p_type f_type d_type a_type (nested_type su su_type) assoc_type (aa su su_type) beta_type) as lhs.
  pose proof (second_precomposition_target_comparison_typed Sigma Gamma W E X p g z n1 p1 total
    W_type E_type X_type p_type g_type z_type (nested_type y y_type) (aa y y_type) total_type) as rhs.
  unfold right_second_canonical_readout_type in readout.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X n0 n1
    _ _ _ registry readout) as (raw_type & _).
  pose proof (reverse_map_equality_typed Sigma Gamma W E d f assoc W_type E_type d_type f_type assoc_type) as assoc_back.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W E f d a _ _ W_type E_type f_type d_type a_type
    assoc_back beta_type) as pasted_beta.
  pose proof (post_type f a _ f_type a_type pasted_beta) as posted_beta.
  pose proof (reverse_map_equality_typed Sigma Gamma W X (on f) n0 p0 W_type X_type (on_type f f_type)
    (nested_type su su_type) (aa su su_type)) as source_back.
  pose proof (reverse_map_equality_typed Sigma Gamma W X (on g) n1 p1 W_type X_type (on_type g g_type)
    (nested_type y y_type) (aa y y_type)) as target_back.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X n0 (on f) (on a) _ _ W_type X_type
    (nested_type su su_type) (on_type f f_type) (on_type a a_type) source_back posted_beta) as source_typed.
  pose proof (cylinder_endpoint_chain_typed Sigma Gamma W X n1 (on g) (on z) _ _ W_type X_type
    (nested_type y y_type) (on_type g g_type) (on_type z z_type) target_back Q_type) as target_typed.
  assert (raw_shape : raw = pre_lift_cell variance side W U X j (thenm U E X su p) (thenm U E X y p) k_R).
  { change (term (pre W j (Cel (view ((ChiRightUpperLiftComponents.k_type variance side E X p T u')[^
      [gen R 3;y;s;U]])) k_R)) =
      pre_lift_cell variance side W U X j (thenm U E X su p) (thenm U E X y p) k_R).
    unfold ChiRightUpperLiftComponents.k_type.
    rewrite right_cone_base_type_substitution, !SourceSubstitution.subst_args_cancel_wk.
    now destruct variance, side. }
  unfold right_carrier_second_precomposition_readout_type, precomposed_right_second,
    ChiRightConePrecomposition.pulled_k, ChiRightConePrecomposition.nested_k,
    ChiRightConePrecomposition.base, ChiRightConePrecomposition.b.
  rewrite <- raw_shape.
  exact (second_precomposition_flatten_typed Sigma Gamma variance side W X (on a) (on z) n0 n1
    (on f) (on g) (on d) (on g) left_leg right_leg p0 p1 posted_assoc posted_refl L Q k raw comparison _ _
    W_type X_type (on_type a a_type) (on_type z z_type) (nested_type su su_type) (nested_type y y_type)
    (on_type f f_type) (on_type g g_type) (on_type d d_type) (on_type g g_type)
    source_typed target_typed (aa su su_type) (aa y y_type) reassociation_type posted_identity_type
    L_type Q_type k_type raw_type readout lhs rhs).
Qed.
End Cone.
