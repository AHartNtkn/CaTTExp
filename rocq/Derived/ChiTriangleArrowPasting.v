(* Read an arrow after two consecutive maps using the arrow of the second map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering LaxCommaProjectionTransport
  LiftArrowTransformEquations ProductProjectionTyping PullbackLiftTotalArrow SelfPullSupportingCoherences UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRestrictionLastInstance.

Section Pasting.
Context (variance : sign) (side : side) (W U V E f g a b arrow replacement readout : tm).
Local Definition composite := thenm W U V f g.
Local Definition at_u q := thenm U V E g q.
Local Definition nested q := thenm W U E f (at_u q).
Local Definition flat q := thenm W V E composite q.
Local Definition along q := assoc3 W U V E f g q.
Local Definition on_g := pre_lift_cell variance side U V E g a b arrow.
Local Definition double_prefix m := pre_lift_cell variance side W U E f (at_u a) (at_u b) m.
Local Definition reassociate m := PullbackLiftTotalArrow.move_lift_leg variance side W E
  (nested a) (nested b) (flat a) (flat b) (along a) (along b) (double_prefix m).
Local Definition on_composite := pre_lift_cell variance side W V E composite a b arrow.
Local Definition assoc_comparison := ChiRestrictionEquation.chi_precompose_comparison variance side W U V E f g a b arrow.
Local Definition whisker_readout := pre_lift_arrow_equation variance side W U E f (at_u a) (at_u b) on_g replacement readout.
Local Definition reassociate_readout := lift_transport_arrow_equation variance side W E (nested a) (nested b)
  (flat a) (flat b) (along a) (along b) (double_prefix on_g) (double_prefix replacement) whisker_readout.

Definition chi_triangle_reassociated_arrow := reassociate replacement.

Definition chi_triangle_arrow_pasting_type :=
  eqT (arrv variance side W E (flat a) (flat b)) on_composite chi_triangle_reassociated_arrow.

Definition chi_triangle_arrow_pasting :=
  LaxCommaProjectionTransport.chain variance side W E (flat a) (flat b)
    (reassociate on_g) on_composite chi_triangle_reassociated_arrow assoc_comparison reassociate_readout.

Local Lemma assoc_comparison_shape :
  ChiRestrictionEquation.precompose_type variance side W U V E f g a b arrow =
  eqT (arrv variance side W E (flat a) (flat b)) (reassociate on_g) on_composite.
Proof.
  cbv [ChiRestrictionEquation.precompose_type ChiRestrictionEquation.moved_prefix_equality
    ChiRestrictionEquation.pre_cell ChiRestrictionEquation.move reassociate on_g on_composite double_prefix
    nested flat at_u along composite].
  reflexivity.
Qed.

Local Opaque thenm pre_lift_cell PullbackLiftTotalArrow.move_lift_leg.

Theorem chi_triangle_arrow_pasting_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma f (mapT W U)) -> derivable Sigma (j_tm Gamma g (mapT U V)) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma b (mapT V E)) ->
  derivable Sigma (j_tm Gamma arrow (arrv variance side V E a b)) ->
  derivable Sigma (j_tm Gamma readout (eqT (arrv variance side U E (at_u a) (at_u b)) on_g replacement)) ->
  derivable Sigma (j_tm Gamma chi_triangle_arrow_pasting chi_triangle_arrow_pasting_type).
Proof.
  intros registry W_type U_type V_type E_type f_type g_type a_type b_type arrow_type readout_type.
  pose proof (thenm_typed Sigma Gamma W U V f g W_type U_type V_type f_type g_type) as composite_type.
  pose proof (thenm_typed Sigma Gamma U V E g a U_type V_type E_type g_type a_type) as at_u_a.
  pose proof (thenm_typed Sigma Gamma U V E g b U_type V_type E_type g_type b_type) as at_u_b.
  pose proof (thenm_typed Sigma Gamma W U E f (at_u a) W_type U_type E_type f_type at_u_a) as nested_a.
  pose proof (thenm_typed Sigma Gamma W U E f (at_u b) W_type U_type E_type f_type at_u_b) as nested_b.
  pose proof (thenm_typed Sigma Gamma W V E composite a W_type V_type E_type composite_type a_type) as flat_a.
  pose proof (thenm_typed Sigma Gamma W V E composite b W_type V_type E_type composite_type b_type) as flat_b.
  pose proof (assoc3_typed Sigma Gamma W U V E f g a W_type U_type V_type E_type f_type g_type a_type) as along_a.
  pose proof (assoc3_typed Sigma Gamma W U V E f g b W_type U_type V_type E_type f_type g_type b_type) as along_b.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side U E
    (at_u a) (at_u b) on_g replacement readout registry readout_type) as (on_g_type & replacement_type).
  pose proof (pre_lift_arrow_equation_typed Sigma Gamma variance side W U E f (at_u a) (at_u b)
    on_g replacement readout W_type U_type E_type f_type at_u_a at_u_b on_g_type replacement_type readout_type)
    as whiskered.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W E (nested a) (nested b)
    (flat a) (flat b) (along a) (along b) (double_prefix on_g) (double_prefix replacement) whisker_readout
    registry W_type E_type nested_a nested_b flat_a flat_b along_a along_b whiskered) as reassociated.
  pose proof (ChiRestrictionLastInstance.prefix_comparison_typed Sigma Gamma variance side W U V E f g a b arrow
    registry W_type U_type V_type E_type f_type g_type a_type b_type arrow_type) as assoc_typed.
  rewrite assoc_comparison_shape in assoc_typed.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (flat a) (flat b) (reassociate on_g) on_composite assoc_comparison registry assoc_typed) as (center & left).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E
    (flat a) (flat b) (reassociate on_g) chi_triangle_reassociated_arrow reassociate_readout registry reassociated)
    as (_ & right).
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W E (flat a) (flat b)
    (reassociate on_g) on_composite chi_triangle_reassociated_arrow assoc_comparison reassociate_readout
    W_type E_type flat_a flat_b center left right assoc_typed reassociated).
Qed.
End Pasting.
