From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Replace the pre-whiskered right-cone equation by the equation carried along its prefix. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping FibrationUnaryWhiskering JudgmentPresentations
  LiftCarrierFormation LaxCommaProjectionTransport Presupposition ProductProjectionTyping ResultTypeFormation SourceSubstitution
  SubstitutionJudgment TermFormation UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionEquation ChiRightConePrecomposition
  ChiRightConePrecompositionInput ChiRightConeTyping ChiRightConeRebase ChiRightPreWhiskeredEquation ChiRightRestrictionNaturality
  ChiRightRestrictionPoint ChiRightUnrestriction ChiRightUnrestrictionOfMap ChiRightUnrestrictionWhiskeredEquation
  ChiRightUpperLiftComponents ChiTransportedEquationReflexivity.
Import ListNotations.
(* Prefer unfolding the local comparison over a shared map or pasting operation. *)
Local Strategy 1000 [thenm postc glue].

Module Cone := ChiRightConePrecomposition.
Module Input := ChiRightConePrecompositionInput.
Local Abbreviation v := var.

Local Lemma whiskered_hom_type variance side W U X j a b x y r :
  ty_of (hom_of (pre W j (Cel (view (eqT (arrv variance side U X a b) x y)) r))) =
  pre_lift_arrow_equation_type variance side W U X j a b x y.
Proof.
  destruct variance, side;
    lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end.
Qed.

Section Lift.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t z m k r tV coord : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation U := (gen R 0).
Local Abbreviation s := (gen R 1).
Local Abbreviation y := (gen R 2).
Local Abbreviation m_R := (gen R 3).
Local Abbreviation k_R := (gen R 4).
Local Abbreviation r_R := (gen R 5).
Local Abbreviation j := (lft R args 0).
Local Abbreviation h5 := (lifts R args 5).
Local Abbreviation tau5 := [k_R;m_R;y;s;U].
Local Abbreviation a := (thenm U T E s u).
Local Abbreviation b := (thenm U T E s u').
Local Abbreviation base f := (thenm U E X f p).
Local Abbreviation prefix := (pre_lift_cell variance side U T E s u u' ell).
Local Abbreviation post_m := (post_lift_cell variance side U E X a y m_R p).
Local Abbreviation post_prefix := (post_lift_cell variance side U E X a b prefix p).
Local Abbreviation composite := (ChiRightConeRebase.prefix_compose variance side U X (base a) (base b) (base y) post_prefix k_R).
Local Abbreviation whiskered := (pre_whiskered_directed_equation variance side W U X j (base a) (base y)
  post_m composite r_R).
Local Abbreviation transported := (pre_lift_arrow_equation variance side W U X j (base a) (base y)
  post_m composite r_R).
Local Abbreviation carried := (carried_ (part_at R args 5) (h5 ++ tau5)).
Local Abbreviation A := (right_whiskered_equation_type variance side W U E X T j p u u' ell s y m_R k_R).
Local Abbreviation on a := (thenm W U X j (base a)).
Local Abbreviation lifted_m := (pre_lift_cell variance side W U X j (base a) (base y) post_m).
Local Abbreviation lifted_composite := (pre_lift_cell variance side W U X j (base a) (base y) composite).
Local Abbreviation bridge := (pre_whiskered_directed_equation_comparison variance side W U X j (base a) (base y)
  post_m composite r_R).
Local Abbreviation replacement := (ChiTransportedEquationReflexivity.equation_chain variance side W X (on a) (on y)
  lifted_m lifted_composite carried whiskered transported (lft R args 5) bridge).
Local Abbreviation from_ := (right_unrestriction_from_whiskered_equation variance side W U E X T j p u u' ell V h tV s coord
  y m_R k_R).
Definition right_unrestriction_carried_to_explicit :=
  right_unrestriction_whiskered_equation_congruence variance side W U E X T j p u u' ell V h tV s coord
    y m_R k_R carried transported replacement.
Definition right_unrestriction_carried_to_explicit_type :=
  eqm W (gen H 0) (from_ carried)
    (right_unrestriction_of_map variance side E X p T u u' ell V h W tV j coord).

Local Lemma upper_term_shape :
  right_upper_lift_equation variance side E X p T u u' ell W t z m k r =
  pre W j (Cel (view (eqT (arrv variance side U X (base a) (base y)) post_m composite)) r_R).
Proof.
  unfold right_upper_lift_equation.
  assert (instantiated : (ChiRightUpperLiftComponents.r_type variance side E X p T u u' ell)[^ tau5] =
    right_cone_comparison_type variance side E X p T u u' ell U s y m_R k_R).
  { unfold ChiRightUpperLiftComponents.r_type. rewrite right_cone_comparison_type_substitution.
    now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  change (pre W j (Cel (view ((ChiRightUpperLiftComponents.r_type variance side E X p T u u' ell)[^tau5])) r_R) =
    pre W j (Cel (view (eqT (arrv variance side U X (base a) (base y)) post_m composite)) r_R)).
  rewrite instantiated, ChiRightEquationTransport.right_comparison_shape.
  reflexivity.
Qed.

Local Lemma evaluation_shape :
  from_ transported = right_unrestriction_of_map variance side E X p T u u' ell V h W tV j coord.
Proof.
  unfold right_unrestriction_from_whiskered_equation, right_unrestriction_of_map, ChiRightUnrestrictionOfMap.original_coordinate.
  assert (input : Input.precomposed_right_equation_from_whiskered variance side W U E X T j p u u' ell s y m_R k_R
    transported = Cone.precomposed_right_equation variance side W U E X T j p u u' ell s y m_R k_R r_R).
  { replace transported with (Input.original_whiskered variance side W U E X T j p u u' ell s y m_R k_R r_R).
    - exact (Input.precomposed_right_equation_from_whiskered_original variance side W U E X T j p u u' ell s y m_R k_R r_R).
    - unfold Input.original_whiskered, Input.post_m, Input.composed, Input.post_prefix, Input.prefix, Input.a, Input.b, Input.base,
        ChiRightConeRebase.prefix_compose, ChiRightPrecomposeDirected.seq_. reflexivity. }
  set (builder := fun last =>
    right_unrestriction_at_cone variance side W E X p T u u' ell V h tV (thenm W U T j s) coord
      (Cone.precomposed_right_total W U E j y)
      (Cone.precomposed_right_first variance side W U E T j u s y m_R)
      (Cone.precomposed_right_second variance side W U E X T j p u' s y k_R) last).
  lazymatch goal with |- ?expected => exact (f_equal builder input <: expected) end.
Qed.
End Lift.

Section Typing.
Context (variance : sign) (side : side) (E X p T u u' ell V h W t z m k r tV coord : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation H := (restricted_chi_right variance side E X p T u u' ell V h).
Local Abbreviation args := [r;k;m;z;t;W].
Local Abbreviation U := (gen R 0).
Local Abbreviation s := (gen R 1).
Local Abbreviation y := (gen R 2).
Local Abbreviation m_R := (gen R 3).
Local Abbreviation k_R := (gen R 4).
Local Abbreviation r_R := (gen R 5).
Local Abbreviation j := (lft R args 0).
Local Abbreviation h5 := (lifts R args 5).
Local Abbreviation tau5 := [k_R;m_R;y;s;U].
Local Abbreviation a := (thenm U T E s u).
Local Abbreviation b := (thenm U T E s u').
Local Abbreviation base f := (thenm U E X f p).
Local Abbreviation prefix := (pre_lift_cell variance side U T E s u u' ell).
Local Abbreviation post_m := (post_lift_cell variance side U E X a y m_R p).
Local Abbreviation post_prefix := (post_lift_cell variance side U E X a b prefix p).
Local Abbreviation composite := (ChiRightConeRebase.prefix_compose variance side U X (base a) (base b) (base y) post_prefix k_R).
Local Abbreviation whiskered := (pre_whiskered_directed_equation variance side W U X j (base a) (base y)
  post_m composite r_R).
Local Abbreviation transported := (pre_lift_arrow_equation variance side W U X j (base a) (base y)
  post_m composite r_R).
Local Abbreviation carried := (carried_ (part_at R args 5) (h5 ++ tau5)).
Local Abbreviation A := (right_whiskered_equation_type variance side W U E X T j p u u' ell s y m_R k_R).
Local Abbreviation on a := (thenm W U X j (base a)).
Local Abbreviation lifted_m := (pre_lift_cell variance side W U X j (base a) (base y) post_m).
Local Abbreviation lifted_composite := (pre_lift_cell variance side W U X j (base a) (base y) composite).
Local Abbreviation bridge := (pre_whiskered_directed_equation_comparison variance side W U X j (base a) (base y)
  post_m composite r_R).
Local Abbreviation replacement := (ChiTransportedEquationReflexivity.equation_chain variance side W X (on a) (on y)
  lifted_m lifted_composite carried whiskered transported (lft R args 5) bridge).

Theorem carried_replacement_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma replacement (eqT A carried transported)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type signature fields.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields)
    as (source & base_type & top_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source) as (W_type & _).
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r signature
    source base_type top_type) as j_type.
  pose proof (ChiRightUnrestrictionOfMap.generated_cone_typed variance side E X p T u u' ell Sigma Gamma signature)
    as generated.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell U s y m_R k_R r_R generated)
    as (target & k_R_type & r_R_type).
  destruct (read_left_cone Sigma Gamma variance side E T u U s y m_R target) as (U_type & s_type & y_type & _).
  pose proof (right_cone_tail_args Sigma Gamma variance side E X p T u u' ell U s y m_R k_R target k_R_type) as target_tail.
  rewrite ChiRightEquationTransport.right_comparison_shape in r_R_type.
  change (derivable Sigma (j_tm Gamma r_R (eqT (arrv variance side U X (base a) (base y)) post_m composite))) in r_R_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry r_R_type)) as r_R_formed.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side U X
    (base a) (base y) _ _ _ registry r_R_type) as (post_m_type & composite_type).
  pose proof (thenm_typed Sigma Gamma U T E s u U_type T_type E_type s_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma U E X a p U_type E_type X_type a_type p_type) as base_a.
  pose proof (thenm_typed Sigma Gamma U E X y p U_type E_type X_type y_type p_type) as base_y.
  pose proof (pre_whiskered_directed_equation_comparison_typed Sigma Gamma variance side W U X j (base a) (base y)
    post_m composite r_R W_type U_type X_type j_type base_a base_y post_m_type composite_type r_R_type) as whisker_path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry whisker_path)) as whisker_formed.
  assert (whiskered_type : derivable Sigma (j_tm Gamma whiskered A) /\ derivable Sigma (j_tm Gamma transported A)).
  { destruct variance, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ whisker_formed). }
  destruct whiskered_type as (whiskered_type & transported_type).
  destruct (right_upper_lift_components_typed variance side E X p T u u' ell W t z m k r Sigma Gamma j_type)
    as [_ raw_comparison].
  unfold right_upper_equation_component_type in raw_comparison.
  rewrite upper_term_shape, whiskered_hom_type in raw_comparison.
  assert (component : derivable Sigma (j_tm Gamma (lft R args 5) (eqT A carried whiskered))).
  { unfold lifts in raw_comparison. exact raw_comparison. }
  assert (carried_type : derivable Sigma (j_tm Gamma carried A)).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry component)) as c_type.
    destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ c_type)). }
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U X j (base a) (base y) post_m registry
    W_type U_type X_type j_type base_a base_y post_m_type) as lm_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U X j (base a) (base y) composite registry
    W_type U_type X_type j_type base_a base_y composite_type) as lc_type.
  pose proof (thenm_typed Sigma Gamma W U X j (base a) W_type U_type X_type j_type base_a) as on_a.
  pose proof (thenm_typed Sigma Gamma W U X j (base y) W_type U_type X_type j_type base_y) as on_y.
  assert (A_shape : A = eqT (arrv variance side W X (on a) (on y)) lifted_m lifted_composite).
  { destruct variance, side;
    lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold pre_whiskered_directed_equation_comparison_type in whisker_path.
  assert (whisker_A : pre_lift_arrow_equation_type variance side W U X j (base a) (base y) post_m composite =
     eqT (arrv variance side W X (on a) (on y)) lifted_m lifted_composite).
  { destruct variance, side; reflexivity. }
  rewrite whisker_A in whisker_path.
  change (derivable Sigma (j_tm Gamma lifted_m (arrv variance side W X (on a) (on y)))) in lm_type.
  change (derivable Sigma (j_tm Gamma lifted_composite (arrv variance side W X (on a) (on y)))) in lc_type.
  rewrite A_shape in carried_type, whiskered_type, transported_type, component |- *.
  exact (ChiTransportedEquationReflexivity.equation_chain_typed Sigma Gamma variance side W X
    (on a) (on y) lifted_m lifted_composite carried whiskered transported (lft R args 5) bridge
    W_type X_type on_a on_y lm_type lc_type carried_type whiskered_type transported_type component whisker_path).
Qed.


Theorem right_unrestriction_carried_to_explicit_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma tV (mapT W V)) ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma coord (eqm W T (thenm W V T tV h) (thenm W U T j s))) ->
  derivable Sigma (j_tm Gamma
    (right_unrestriction_carried_to_explicit variance side E X p T u u' ell V h W t z m k r tV coord)
    (right_unrestriction_carried_to_explicit_type variance side E X p T u u' ell V h W t z m k r tV coord)).
Proof.
  intros registry E_type X_type p_type T_type u_type u'_type ell_type V_type h_type tV_type signature fields coord_type.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W t z m k r fields)
    as (source & base_type & top_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W t z m source) as (W_type & _).
  pose proof (right_cone_lift_typed Sigma Gamma variance side E X p T u u' ell W t z m k r signature
    source base_type top_type) as j_type.
  pose proof (ChiRightUnrestrictionOfMap.generated_cone_typed variance side E X p T u u' ell Sigma Gamma signature)
    as generated.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell U s y m_R k_R r_R generated)
    as (target & k_R_type & r_R_type).
  destruct (read_left_cone Sigma Gamma variance side E T u U s y m_R target) as (U_type & s_type & y_type & _).
  pose proof (right_cone_tail_args Sigma Gamma variance side E X p T u u' ell U s y m_R k_R target k_R_type) as target_tail.
  pose proof (carried_replacement_typed Sigma Gamma registry E_type X_type p_type T_type u_type u'_type
    ell_type signature fields) as replacement_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry replacement_type)) as replacement_formed.
  assert (endpoints : derivable Sigma (j_tm Gamma carried A) /\ derivable Sigma (j_tm Gamma transported A)).
  { destruct variance, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ replacement_formed). }
  destruct endpoints as [carried_type transported_type].
  pose proof (right_unrestriction_whiskered_equation_congruence_typed variance side W U E X T j p u u' ell
    V h tV s coord y m_R k_R Sigma Gamma carried transported replacement
    registry W_type U_type E_type X_type T_type V_type j_type h_type p_type u_type u'_type ell_type tV_type
    coord_type target_tail carried_type transported_type replacement_type) as result.
  unfold right_unrestriction_carried_to_explicit_type.
  rewrite <- evaluation_shape. exact result.
Qed.
End Typing.
