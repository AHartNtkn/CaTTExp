From CaTTExp.Facts Require Import DirectedArrowPrecomposition.
From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Precompose all six fields of a checked right cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FibrationUnaryWhiskering JudgmentPresentations
  LaxCommaProjectionTransport LiftArrowTransformEquations LiftCarrierFormation ProductProjectionTyping
  PullbackLiftTotalArrow SelfPullSupportingCoherences TermFormation UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiLeftRestriction
  ChiRestrictionEquation ChiRightConeRebase ChiRightEquationTransport ChiRightConeTyping ChiRightRestriction
  ChiRightRestrictionPoint ChiRightUnrestriction ChiSourceChange.
From CaTTExp.Derived Require ChiRightConePrecomposition.
From CaTTExp.Facts Require Import SourceSubstitution ContractionReflexivityTyping SubstitutionJudgment.
Import ListNotations.

Section Cone.
Context (variance : sign) (side : side) (W U E X T j p u u' ell s z m k r : tm).
Local Abbreviation pre := (pre_lift_cell variance side W U).
Local Abbreviation post := (post_lift_cell variance side).
Local Abbreviation compose := (DirectedArrowPrecomposition.seq_ variance side).
Local Definition a := thenm U T E s u.
Local Definition b := thenm U T E s u'.
Local Definition base x := thenm U E X x p.
Local Definition pulled x := thenm W U E j x.
Local Definition pulled_base x := thenm W U X j (base x).
Local Definition flat_base x := thenm W E X (pulled x) p.
Local Definition boundary x := assoc3 W U E X j x p.
Local Definition prefix := pre_lift_cell variance side U T E s u u' ell.
Local Definition pulled_prefix := pre E j a b prefix.
Local Definition pulled_m := pre E j a z m.
Local Definition nested_k := pre X j (base b) (base z) k.
Local Definition pulled_k :=
  PullbackLiftTotalArrow.move_lift_leg variance side W X (pulled_base b) (pulled_base z) (flat_base b) (flat_base z)
    (boundary b) (boundary z) nested_k.
Local Definition post_m := post U E X a z m p.
Local Definition post_prefix := post U E X a b prefix p.
Local Definition post_pulled_m := post W E X (pulled a) (pulled z) pulled_m p.
Local Definition post_pulled_prefix := post W E X (pulled a) (pulled b) pulled_prefix p.
Local Definition composed := compose U X (base a) (base b) (base z) post_prefix k.
Local Definition lifted_composed := pre X j (base a) (base z) composed.
Local Definition lifted_m := pre X j (base a) (base z) post_m.
Local Definition lifted_prefix := pre X j (base a) (base b) post_prefix.
Local Definition paired :=
  compose W X (pulled_base a) (pulled_base b) (pulled_base z) lifted_prefix nested_k.
Local Definition pulled_comparison_from equation :=
  directed_arrow_equality_chain variance side W X (pulled_base a) (pulled_base z) lifted_m lifted_composed paired
    equation
    (precompose_directed_pair variance side W U X j (base a) (base b) (base z) post_prefix k).
Local Definition pulled_equation_from equation :=
  precompose_directed_transport variance side W X (pulled_base a) (pulled_base b) (pulled_base z)
    (flat_base a) (flat_base b) (flat_base z) (boundary a) (boundary b) (boundary z)
    lifted_m lifted_prefix nested_k post_pulled_m post_pulled_prefix (pulled_comparison_from equation)
    (lift_arrow_whiskering_interchange variance side W U E X j a z m p)
    (lift_arrow_whiskering_interchange variance side W U E X j a b prefix p).

Definition precomposed_right_coordinate := thenm W U T j s.
Definition precomposed_right_total := pulled z.
Definition precomposed_right_first :=
  restrict_m variance side E T u U s W j (pulled z) pulled_m.
Definition precomposed_right_second :=
  restrict_k variance side E X p T u' U s W j (pulled z) pulled_k.
Local Definition original_whiskered := pre_lift_arrow_equation variance side W U X j (base a) (base z) post_m composed r.
Definition precomposed_right_equation_from_whiskered equation :=
  cone_comparison variance side E X p T u u' ell U s W j (pulled z) pulled_m pulled_k (pulled_equation_from equation).
Definition precomposed_right_equation := precomposed_right_equation_from_whiskered original_whiskered.
Definition precomposed_right_fields :=
  [precomposed_right_equation;precomposed_right_second;precomposed_right_first;
    precomposed_right_total;precomposed_right_coordinate;W].

Local Opaque thenm wh glue assoc3 postc cone_beta.

Local Lemma nested_right_cone_typed Sigma Gamma equation :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT U E)) -> derivable Sigma (j_tm Gamma b (mapT U E)) ->
  derivable Sigma (j_tm Gamma z (mapT U E)) ->
  derivable Sigma (j_tm Gamma prefix (arrv variance side U E a b)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side U E a z)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side U X (base b) (base z))) ->
  derivable Sigma (j_tm Gamma equation (eqT (arrv variance side W X (pulled_base a) (pulled_base z)) lifted_m lifted_composed)) ->
  derivable Sigma (j_tm Gamma pulled_m (arrv variance side W E (pulled a) (pulled z))) /\
  derivable Sigma (j_tm Gamma pulled_k (arrv variance side W X (flat_base b) (flat_base z))) /\
  derivable Sigma (j_tm Gamma (pulled_equation_from equation)
    (right_cone_equation variance side W E X p (pulled a) (pulled b) (pulled z) post_pulled_prefix pulled_m pulled_k)).
Proof.
  intros registry W_type U_type E_type X_type j_type p_type a_type b_type z_type prefix_type m_type k_type composed_equation.
  pose proof (fun x typed => thenm_typed Sigma Gamma U E X x p U_type E_type X_type typed p_type) as base_typed.
  pose proof (fun x typed => thenm_typed Sigma Gamma W U E j x W_type U_type E_type j_type typed) as pulled_typed.
  pose proof (fun x typed => thenm_typed Sigma Gamma W U X j (base x) W_type U_type X_type j_type (base_typed x typed))
    as pulled_base_typed.
  pose proof (fun x typed => thenm_typed Sigma Gamma W E X (pulled x) p W_type E_type X_type (pulled_typed x typed) p_type)
    as flat_base_typed.
  pose proof (fun x typed => assoc3_typed Sigma Gamma W U E X j x p W_type U_type E_type X_type j_type typed p_type)
    as boundary_typed.
  pose proof (post_lift_cell_typed Sigma Gamma variance side U E X a b prefix p registry
    U_type E_type X_type a_type b_type prefix_type p_type) as post_prefix_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U E j a z m registry
    W_type U_type E_type j_type a_type z_type m_type) as pulled_m_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U X j (base b) (base z) k registry
    W_type U_type X_type j_type (base_typed b b_type) (base_typed z z_type) k_type) as nested_k_type.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X
    (pulled_base b) (pulled_base z) (flat_base b) (flat_base z) (boundary b) (boundary z) nested_k
    W_type X_type (pulled_base_typed b b_type) (pulled_base_typed z z_type) (flat_base_typed b b_type) (flat_base_typed z z_type)
    (boundary_typed b b_type) (boundary_typed z z_type) nested_k_type) as pulled_k_type.
  pose proof (precompose_directed_pair_typed Sigma Gamma variance side W U X j (base a) (base b) (base z) post_prefix k
    W_type U_type X_type j_type (base_typed a a_type) (base_typed b b_type) (base_typed z z_type) post_prefix_type k_type)
    as pair_equation.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (pulled_base a) (pulled_base z)
    lifted_m lifted_composed _ registry composed_equation) as (lifted_m_type & lifted_composed_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (pulled_base a) (pulled_base z)
    lifted_composed paired _ registry pair_equation) as (_ & paired_type).
  pose proof (directed_arrow_equality_chain_typed Sigma Gamma variance side W X (pulled_base a) (pulled_base z)
    lifted_m lifted_composed paired _ _ registry W_type X_type (pulled_base_typed a a_type) (pulled_base_typed z z_type)
    lifted_m_type lifted_composed_type paired_type composed_equation pair_equation) as pulled_comparison_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U X j (base a) (base b) post_prefix registry
    W_type U_type X_type j_type (base_typed a a_type) (base_typed b b_type) post_prefix_type) as lifted_prefix_type.
  pose proof (lift_arrow_whiskering_interchange_typed Sigma Gamma variance side W U E X j a z m p
    W_type U_type E_type X_type j_type a_type z_type m_type p_type) as interchange_m.
  pose proof (lift_arrow_whiskering_interchange_typed Sigma Gamma variance side W U E X j a b prefix p
    W_type U_type E_type X_type j_type a_type b_type prefix_type p_type) as interchange_prefix.
  rewrite lift_arrow_whiskering_interchange_shape in interchange_m, interchange_prefix.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (flat_base a) (flat_base z)
    post_pulled_m _ _ registry interchange_m) as (post_pulled_m_type & _).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (flat_base a) (flat_base b)
    post_pulled_prefix _ _ registry interchange_prefix) as (post_pulled_prefix_type & _).
  refine (conj pulled_m_type (conj pulled_k_type _)).
  exact (precompose_directed_transport_typed Sigma Gamma variance side W X
    (pulled_base a) (pulled_base b) (pulled_base z) (flat_base a) (flat_base b) (flat_base z)
    (boundary a) (boundary b) (boundary z) lifted_m lifted_prefix nested_k post_pulled_m post_pulled_prefix _ _ _
    W_type X_type (pulled_base_typed a a_type) (pulled_base_typed b b_type) (pulled_base_typed z z_type)
    (flat_base_typed a a_type) (flat_base_typed b b_type) (flat_base_typed z z_type)
    (boundary_typed a a_type) (boundary_typed b b_type) (boundary_typed z z_type)
    lifted_m_type lifted_prefix_type nested_k_type post_pulled_m_type post_pulled_prefix_type
    pulled_comparison_type interchange_m interchange_prefix).
Qed.

Definition precomposed_right_fields_from_whiskered equation :=
  [precomposed_right_equation_from_whiskered equation;precomposed_right_second;precomposed_right_first;
    precomposed_right_total;precomposed_right_coordinate;W].

Theorem precomposed_right_fields_from_whiskered_typed Sigma Gamma equation :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma j (mapT W U)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_args Gamma [k;m;z;s;U] (skipn 1 (sg_ctx (entries (Rsg variance side E X p T u u' ell))))) ->
  derivable Sigma (j_tm Gamma equation (eqT (arrv variance side W X (pulled_base a) (pulled_base z)) lifted_m lifted_composed)) ->
  derivable Sigma (j_args Gamma (precomposed_right_fields_from_whiskered equation)
    (sg_ctx (entries (Rsg variance side E X p T u u' ell)))).
Proof.
  intros registry W_type U_type E_type X_type T_type j_type p_type u_type u'_type ell_type fields equation_type.
  rewrite right_cone_context_shape in fields. apply arguments_ext_iff in fields as [left_fields k_type].
  rewrite right_cone_base_type_substitution in k_type.
  change 4 with (length [m;z;s;U]) in k_type at 1 2 3 4 5.
  rewrite !SourceSubstitution.subst_args_cancel_wk in k_type.
  destruct (read_left_cone Sigma Gamma variance side E T u U s z m left_fields) as (_ & s_type & z_type & m_type).
  pose proof (thenm_typed Sigma Gamma U T E s u U_type T_type E_type s_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma U T E s u' U_type T_type E_type s_type u'_type) as b_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side U T E s u u' ell registry
    U_type T_type E_type s_type u_type u'_type ell_type) as prefix_type.
  destruct (nested_right_cone_typed Sigma Gamma equation registry W_type U_type E_type X_type j_type p_type
    a_type b_type z_type prefix_type m_type k_type equation_type) as (pulled_m_type & pulled_k_type & pulled_r_type).
  pose proof (thenm_typed Sigma Gamma W U E j z W_type U_type E_type j_type z_type) as pulled_z_type.
  pose proof (chi_into_left_typed Sigma Gamma variance side E U a W j (pulled z) pulled_m
    registry E_type U_type a_type W_type j_type pulled_z_type pulled_m_type) as left_lift.
  apply term_derivation_iff in left_lift as (ps & row & checked).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row checked) as (_ & _ & _ & left_args).
  assert (nested_r_type : derivable Sigma (j_tm Gamma (pulled_equation_from equation)
    (right_cone_comparison_type variance side E X p U a b prefix W j (pulled z) pulled_m pulled_k))).
  { rewrite ChiRightEquationTransport.right_comparison_shape. exact pulled_r_type. }
  pose proof (right_cone_args Sigma Gamma variance side E X p U a b prefix W j (pulled z) pulled_m pulled_k (pulled_equation_from equation)
    left_args pulled_k_type nested_r_type) as nested_args.
  exact (chi_right_restriction_point_typed Sigma Gamma variance side E X p T u u' ell U s W j
    (pulled z) pulled_m pulled_k (pulled_equation_from equation) registry E_type X_type p_type T_type u_type u'_type ell_type
    U_type s_type nested_args).
Qed.
Lemma precomposed_right_equation_from_whiskered_original :
  precomposed_right_equation_from_whiskered original_whiskered =
  ChiRightConePrecomposition.precomposed_right_equation variance side W U E X T j p u u' ell s z m k r.
Proof.
  cbv beta zeta delta [a b base pulled pulled_base flat_base
    boundary prefix pulled_prefix pulled_m nested_k pulled_k
    post_m post_prefix post_pulled_m post_pulled_prefix composed lifted_composed
    lifted_m lifted_prefix paired pulled_comparison_from pulled_equation_from precomposed_right_coordinate
    precomposed_right_total precomposed_right_first precomposed_right_second original_whiskered precomposed_right_equation_from_whiskered precomposed_right_equation
    precomposed_right_fields precomposed_right_fields_from_whiskered ChiRightConePrecomposition.a ChiRightConePrecomposition.b ChiRightConePrecomposition.base ChiRightConePrecomposition.pulled
    ChiRightConePrecomposition.pulled_base ChiRightConePrecomposition.flat_base ChiRightConePrecomposition.boundary ChiRightConePrecomposition.prefix ChiRightConePrecomposition.pulled_prefix ChiRightConePrecomposition.pulled_m
    ChiRightConePrecomposition.nested_k ChiRightConePrecomposition.pulled_k ChiRightConePrecomposition.post_m ChiRightConePrecomposition.post_prefix ChiRightConePrecomposition.post_pulled_m ChiRightConePrecomposition.post_pulled_prefix
    ChiRightConePrecomposition.composed ChiRightConePrecomposition.lifted_composed ChiRightConePrecomposition.lifted_m ChiRightConePrecomposition.lifted_prefix ChiRightConePrecomposition.paired ChiRightConePrecomposition.pulled_comparison
    ChiRightConePrecomposition.pulled_equation ChiRightConePrecomposition.precomposed_right_coordinate ChiRightConePrecomposition.precomposed_right_total ChiRightConePrecomposition.precomposed_right_first ChiRightConePrecomposition.precomposed_right_second ChiRightConePrecomposition.precomposed_right_equation
    ChiRightConePrecomposition.precomposed_right_fields].
  reflexivity.
Qed.
End Cone.
