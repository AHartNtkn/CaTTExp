(* Read the unrestriction comparison on the canonical right-cone lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering UnaryMapEquations CylinderEvaluationPostcomposition CanonicalCylinderPostcomposition ContractionReflexivityTyping
  Presupposition ProductProjectionTyping ResultTypeFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiRightIdentityActualCone ChiRightConeTyping ChiConeStructures ChiForwardNaturality ChiRestrictionCoordinates
  ChiRestrictionEquation ChiRightCanonicalCoordinate
  ChiRightFirstArrowReadout ChiRightRestriction ChiRightRestrictionPoint ChiRightUnrestriction
  ChiRightUnrestrictionCarriedEquation ChiRightUnrestrictionMorphismContraction
  ChiRightUnrestrictionMorphismPointAssembly ChiRightUnrestrictionOfMap ChiRightUnrestrictionPullbackUnit
  ChiRightUnrestrictionSection ChiRightIdentityTopRebase ChiRightUnrestrictionIdentityAtCone ChiRightUnrestrictionMorphismPoint
  ChiRightUnrestrictionWhiskeredEquation ChiRightConePrecomposition ChiRightConePrecompositionInput
  ChiRightRestrictionNaturality ChiRightConeRebase ChiRightPrecomposeDirected ChiSourceChange.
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
