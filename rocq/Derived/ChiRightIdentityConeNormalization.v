From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Normalize the top equation through identity precomposition and unrestriction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition ContractionReflexivityTyping SelfPullSupportingCoherences FibrationUnaryWhiskering
  JudgmentPresentations LiftCarrierFormation ProductProjectionTyping PullbackEndpointProjectionPasting
  PullbackLiftTotalArrow SphereBridgeTyping UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeRebase ChiRightConeNormalizationStep ChiRightConePrecomposition
  ChiRightConeTyping ChiRightEquationNormalizationStep ChiRightRestrictionPoint ChiRightPrecomposeNormalizationInstance ChiRestrictionEquation ChiRightTotalEquationExplicit
  ChiRightUnrestriction LastMapNaturality.
Import ListNotations.
Module U := ChiRightUnrestriction.
Module Q := ChiRestrictionEquation.

Section Identity.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t z m k r : tm).
Local Abbreviation id := (id_ob W).
Local Abbreviation s := (thenm W V T t h).
Local Abbreviation s0 := (thenm W W T id s).
Local Abbreviation z0 := (thenm W W E id z).
Local Abbreviation beta := (unit_l W E z).
Local Abbreviation outer := (reverse_map_equality W T s0 s (unit_l W T s)).
Local Abbreviation fixed x := (reflT (mapT W E) x).
Local Definition d c := thenm W T E s0 c.
Local Definition f c := thenm W V E t (thenm V T E h c).
Local Definition l c := U.transport W V T E t h s0 outer c.
Local Definition z_back := reverse_map_equality W E z0 z beta.
Local Abbreviation prefix_pre := (U.original_prefix variance side W T E u u' ell s0).
Local Abbreviation prefix := (U.restricted_prefix variance side W V T E t h u u' ell).
Local Abbreviation align := (U.prefix_readout variance side W V T E t h u u' ell s0 outer).
Local Definition after_precompose :=
  precompose_cone_normalization_data variance side W W E X T id p u u' ell s z m k r.
Local Abbreviation m_pre := (cone_first after_precompose).
Local Abbreviation k_pre := (cone_second after_precompose).
Local Abbreviation r_pre := (cone_top after_precompose).
Local Abbreviation action := (PullbackLiftTotalArrow.move_lift_leg variance side W E).
Local Abbreviation on a := (thenm W E X a p).
Local Abbreviation image a b x := (post_lift_cell variance side W E X a b x p).
Local Abbreviation compose := (ChiRightConeRebase.prefix_compose variance side W X).
Local Abbreviation post A a h := (PullbackEndpointProjectionPasting.post_path W E X p A a h).
Local Definition after_unrestrict :=
  normalized_cone_step_data variance side W E X p (d u) (d u') z0 (f u) (f u') z0
    (l u) (l u') (fixed z0) prefix_pre prefix align m_pre k_pre r_pre
    (normalized_source after_precompose) (normalized_target after_precompose) (normalized_middle after_precompose)
    (normalized_source_path after_precompose) (normalized_target_path after_precompose).
Local Definition after_unrestrict_comparison :=
  normalized_cone_step variance side W E X p (d u) (d u') z0 (f u) (f u') z0
    (l u) (l u') (fixed z0) prefix_pre prefix align m_pre k_pre r_pre
    (normalized_source after_precompose) (normalized_target after_precompose) (normalized_middle after_precompose)
    (normalized_source_path after_precompose) (normalized_target_path after_precompose)
    (precompose_cone_normalization variance side W W E X T id p u u' ell s z m k r).
Local Abbreviation m0 := (cone_first after_unrestrict).
Local Abbreviation k0 := (cone_second after_unrestrict).
Local Definition r0 := cone_top after_unrestrict.
Definition identity_cone_normalization :=
  normalized_cone_step_data variance side W E X p (f u) (f u') z0 (f u) (f u') z
    (fixed (f u)) (fixed (f u')) z_back prefix prefix
    (ChiRightTotalEquationExplicit.moved_prefix_same variance side W E (f u) (f u') prefix) m0 k0 r0
    (normalized_source after_unrestrict) (normalized_target after_unrestrict) (normalized_middle after_unrestrict)
    (normalized_source_path after_unrestrict) (normalized_target_path after_unrestrict).
Definition identity_cone_normalization_comparison :=
  normalized_cone_step variance side W E X p (f u) (f u') z0 (f u) (f u') z
    (fixed (f u)) (fixed (f u')) z_back prefix prefix
    (ChiRightTotalEquationExplicit.moved_prefix_same variance side W E (f u) (f u') prefix) m0 k0 r0
    (normalized_source after_unrestrict) (normalized_target after_unrestrict) (normalized_middle after_unrestrict)
    (normalized_source_path after_unrestrict) (normalized_target_path after_unrestrict)
    after_unrestrict_comparison.
Local Abbreviation m2 := (cone_first identity_cone_normalization).
Local Abbreviation k2_post := (cone_second identity_cone_normalization).
Local Definition r_total := cone_top identity_cone_normalization.
Definition identity_cone_normalization_type :=
  cone_normalization_type variance side W X (on (f u)) (on z) (image (f u) z m2)
    (compose (on (f u)) (on (f u')) (on z) (image (f u) (f u') prefix) k2_post) r_total
    identity_cone_normalization.

Local Lemma unrestriction_normalization_data_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma after_unrestrict_comparison
    (cone_normalization_type variance side W X (on (f u)) (on z0) (image (f u) z0 m0)
      (compose (on (f u)) (on (f u')) (on z0) (image (f u) (f u') prefix) k0) r0 after_unrestrict)) /\
  derivable Sigma (j_tm Gamma (f u) (mapT W E)) /\
  derivable Sigma (j_tm Gamma (f u') (mapT W E)) /\
  derivable Sigma (j_tm Gamma z0 (mapT W E)) /\
  derivable Sigma (j_tm Gamma prefix (arrv variance side W E (f u) (f u'))) /\
  derivable Sigma (j_tm Gamma m0 (arrv variance side W E (f u) z0)) /\
  derivable Sigma (j_tm Gamma k0 (arrv variance side W X (on (f u')) (on z0))).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields)
    as (left & k_type & r_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & z_type & m_type).
  pose proof (object_identity_typed Sigma Gamma W W_type) as identity.
  pose proof (thenm_typed Sigma Gamma W W T id s W_type W_type T_type identity s_type) as s0_type.
  pose proof (thenm_typed Sigma Gamma W W E id z W_type W_type E_type identity z_type) as z0_type.
  pose proof (left_unit_typed Sigma Gamma W T s W_type T_type s_type) as qp_type.
  pose proof (left_unit_typed Sigma Gamma W E z W_type E_type z_type) as beta_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W T s0 s _ W_type T_type s0_type s_type qp_type) as outer_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z0 z beta W_type E_type z0_type z_type beta_type) as z_back_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W T E s0 c W_type T_type E_type s0_type H) as d_type.
  pose proof (fun c H => thenm_typed Sigma Gamma V T E h c V_type T_type E_type h_type H) as pulled_type.
  pose proof (fun c H => thenm_typed Sigma Gamma W V E t (thenm V T E h c) W_type V_type E_type t_type
    (pulled_type c H)) as f_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E x W_type E_type H) as refl_type.
  pose proof (fun x y e H K J => sphere_post_equation_typed Sigma Gamma W E X x y e p registry
    W_type E_type X_type H K J p_type) as post_type.
  pose proof (precomposed_right_fields_typed variance side W W E X T id p u u' ell s z m k r Sigma Gamma registry
    W_type W_type E_type X_type T_type identity p_type u_type u'_type ell_type fields) as pres.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s0 z0
    (precomposed_right_first variance side W W E T id u s z m)
    (precomposed_right_second variance side W W E X T id p u' s z k)
    (precomposed_right_equation variance side W W E X T id p u u' ell s z m k r) pres)
    as (left_pre & k_pre_type & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s0 z0 (precomposed_right_first variance side W W E T id u s z m) left_pre) as (_ & _ & _ & m_pre_type).
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W T E s0 u u' ell registry W_type T_type E_type
    s0_type u_type u'_type ell_type) as prefix_pre_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell registry V_type T_type E_type
    h_type u_type u'_type ell_type) as arrow_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t _ _ _ registry W_type V_type E_type
    t_type (pulled_type u u_type) (pulled_type u' u'_type) arrow_type) as prefix_type.
  pose proof (U.prefix_readout_typed Sigma Gamma variance side W V T E t h u u' ell s0 outer registry
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type s0_type outer_type) as align_type.
  assert (path_type : forall c, derivable Sigma (j_tm Gamma c (mapT T E)) ->
    derivable Sigma (j_tm Gamma (l c) (eqm W E (f c) (d c)))).
  {
    intros c c_type.
    pose proof (reverse_map_equality_typed Sigma Gamma W E (thenm W T E s c) (f c)
      (assoc3 W V T E t h c) W_type E_type
      (thenm_typed Sigma Gamma W T E s c W_type T_type E_type s_type c_type) (f_type c c_type)
      (assoc3_typed Sigma Gamma W V T E t h c W_type V_type T_type E_type t_type h_type c_type)) as back_type.
    pose proof (sphere_post_equation_typed Sigma Gamma W T E s s0 outer c registry
      W_type T_type E_type s_type s0_type outer_type c_type) as posted_type.
    exact (cylinder_endpoint_chain_typed Sigma Gamma W E (f c) (thenm W T E s c) (d c) _ _
      W_type E_type (f_type c c_type)
      (thenm_typed Sigma Gamma W T E s c W_type T_type E_type s_type c_type) (d_type c c_type) back_type posted_type).
  }
  pose proof (path_type u u_type) as l_type.
  pose proof (path_type u' u'_type) as l'_type.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_type.
  pose proof (precompose_cone_normalization_data_typed variance side W W E X T id p u u' ell s z m k r Sigma Gamma
    registry W_type W_type E_type X_type T_type identity p_type u_type u'_type ell_type s_type z_type m_type k_type r_type) as stage1.
  unfold U.prefix_type in align_type.
  unfold right_cone_base_type in k_pre_type.
  assert (m_pre_exact : derivable Sigma (j_tm Gamma m_pre (arrv variance side W E (d u) z0))).
  { lazymatch type of m_pre_type with
    | derivable _ (j_tm _ ?old ?old_type) =>
      lazymatch goal with |- derivable _ (j_tm _ ?new ?new_type) =>
        assert (term_shape : old = new);
        [|assert (type_shape : old_type = new_type)]
      end
    end.
    - unfold after_precompose, precompose_cone_normalization_data, normalized_cone_step_data; cbn [cone_first].
    unfold precomposed_right_first, Q.restrict_m, Q.source, Q.target, Q.restrict, Q.tt_, Q.reassociate.
    unfold ChiRightConePrecomposition.pulled_m, ChiRightConePrecomposition.a,
      ChiRightConePrecomposition.pulled.
    unfold ChiRightPrecomposeNormalizationInstance.alpha, ChiRightConePrecomposition.pulled,
      ChiRightConePrecomposition.a, ChiRightConePrecomposition.pulled_m, d.
    reflexivity.
    - unfold d. reflexivity.
    - abstract (now rewrite <- term_shape, <- type_shape). }
  assert (k_pre_exact : derivable Sigma (j_tm Gamma k_pre (arrv variance side W X (on (d u')) (on z0)))).
  { lazymatch type of k_pre_type with
    | derivable _ (j_tm _ ?old ?old_type) =>
      lazymatch goal with |- derivable _ (j_tm _ ?new ?new_type) =>
        assert (term_shape : old = new);
        [|assert (type_shape : old_type = new_type)]
      end
    end.
    - unfold after_precompose, precompose_cone_normalization_data, normalized_cone_step_data; cbn [cone_second].
    unfold precomposed_right_second, Q.restrict_k, Q.projected, Q.source, Q.target, Q.restrict, Q.tt_,
      Q.posted_reassociate, Q.final_path, Q.post_path, Q.reassociate.
    unfold ChiRightConeNormalizationStep.final_k, ChiRightConeNormalizationStep.m', ChiRightConeNormalizationStep.r',
      ChiRightPrecomposeNormalizationInstance.alpha, ChiRightPrecomposeNormalizationInstance.fixed, d.
    unfold ChiRightConePrecomposition.b, ChiRightConePrecomposition.pulled.
    reflexivity.
    - unfold d. reflexivity.
    - abstract (now rewrite <- term_shape, <- type_shape). }
  assert (stage2 : derivable Sigma (j_tm Gamma after_unrestrict_comparison
    (cone_normalization_type variance side W X (on (f u)) (on z0) (image (f u) z0 m0)
      (compose (on (f u)) (on (f u')) (on z0) (image (f u) (f u') prefix) k0) r0 after_unrestrict))).
  {
    unfold after_unrestrict, after_unrestrict_comparison, r0.
    apply normalized_cone_step_data_typed.
    - exact registry.
    - exact W_type.
    - exact E_type.
    - exact X_type.
    - exact p_type.
    - exact (d_type u u_type).
    - exact (d_type u' u'_type).
    - exact z0_type.
    - exact (f_type u u_type).
    - exact (f_type u' u'_type).
    - exact z0_type.
    - exact l_type.
    - exact l'_type.
    - exact (refl_type z0 z0_type).
    - exact prefix_pre_type.
    - exact prefix_type.
    - unfold U.original, U.indexed in align_type. abstract exact align_type.
    - exact m_pre_exact.
    - exact k_pre_exact.
    - abstract exact stage1.
  }
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E (d u) z0 (f u) z0 (l u)
    (fixed z0) m_pre W_type E_type (d_type u u_type) z0_type (f_type u u_type) z0_type l_type (refl_type z0 z0_type)
    m_pre_exact) as m0_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X (on (d u')) (on z0)
    (on (f u')) (on z0) _ _ k_pre W_type X_type (on_type _ (d_type u' u'_type)) (on_type _ z0_type)
    (on_type _ (f_type u' u'_type)) (on_type _ z0_type)
    (post_type _ _ _ (f_type u' u'_type) (d_type u' u'_type) l'_type)
    (post_type z0 z0 (fixed z0) z0_type z0_type (refl_type z0 z0_type)) k_pre_exact) as k0_type.
  exact (conj stage2 (conj (f_type u u_type) (conj (f_type u' u'_type) (conj z0_type
    (conj prefix_type (conj m0_type k0_type)))))).
Qed.

Theorem identity_cone_normalization_typed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;s;W] (sg_ctx (entries (Rsg variance side E X p T u u' ell)))) ->
  derivable Sigma (j_tm Gamma identity_cone_normalization_comparison identity_cone_normalization_type).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type t_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & _).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & _ & z_type & _).
  destruct (unrestriction_normalization_data_typed Sigma Gamma registry E_type X_type p_type T_type u_type u'_type
    ell_type V_type h_type t_type fields) as (stage2 & fu_type & fu'_type & z0_type & prefix_type & m0_type & k0_type).
  pose proof (left_unit_typed Sigma Gamma W E z W_type E_type z_type) as beta_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E z0 z beta W_type E_type z0_type z_type beta_type) as z_back_type.
  pose proof (fun x H => unary_map_refl_typed Sigma Gamma W E x W_type E_type H) as refl_type.
  pose proof (ChiRightTotalEquationExplicit.moved_prefix_same_typed Sigma Gamma variance side W E (f u) (f u') prefix
    W_type E_type fu_type fu'_type prefix_type) as same_type.
  unfold identity_cone_normalization_type, identity_cone_normalization, identity_cone_normalization_comparison, r_total.
  apply normalized_cone_step_data_typed;
    [exact registry|exact W_type|exact E_type|exact X_type|exact p_type
     |exact fu_type|exact fu'_type|exact z0_type
     |exact fu_type|exact fu'_type|exact z_type
     |exact (refl_type _ fu_type)|exact (refl_type _ fu'_type)|exact z_back_type
     |exact prefix_type|exact prefix_type|exact same_type|exact m0_type|exact k0_type|].
  change (derivable Sigma (j_tm Gamma after_unrestrict_comparison
    (cone_normalization_type variance side W X (on (f u)) (on z0) (image (f u) z0 m0)
      (compose (on (f u)) (on (f u')) (on z0) (image (f u) (f u') prefix) k0) r0 after_unrestrict))).
  exact stage2.
Qed.
End Identity.
