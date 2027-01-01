(* Ambient substitutions commute with precomposition of right cone fields. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DirectedArrowEquality FibrationUnaryWhiskering LiftArrowTransformEquations LaxCommaProjectionTransport
  PasteSubstitution SelfPullDataSubstitution PullbackLiftTotalArrow UnaryArrowTransport UnaryWhiskeringEquations UnaryWhiskeringInterchange.
From CaTTExp.Derived Require Import ChiLeftRestriction ChiRestrictionBoundary ChiRestrictionTermSubstitution
  ChiRightConePrecompositionInput ChiRightConeRebase ChiRightPrecomposeDirected.
From CaTTExp.Derived Require ChiRightConePrecompositionSubstitution.
Import ListNotations.
Module Cone := ChiRightConePrecompositionInput.

Local Lemma directed_pair_substitution f variance side W U X j a b c m k :
  sub f (precompose_directed_pair variance side W U X j a b c m k) =
  precompose_directed_pair variance side (sub f W) (sub f U) (sub f X) (sub f j) (sub f a) (sub f b) (sub f c) (sub f m) (sub f k).
Proof. reflexivity. Qed.

Local Lemma directed_transport_substitution f variance side W X a b c A B C left middle right old_m old_p old_k m p compared moved_m moved_p :
  sub f (precompose_directed_transport variance side W X a b c A B C left middle right old_m old_p old_k m p compared moved_m moved_p) =
  precompose_directed_transport variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f c) (sub f A) (sub f B) (sub f C) (sub f left) (sub f middle) (sub f right) (sub f old_m) (sub f old_p) (sub f old_k) (sub f m) (sub f p) (sub f compared) (sub f moved_m) (sub f moved_p).
Proof. reflexivity. Qed.

Local Lemma interchange_substitution f variance side W U E X j a b m p :
  sub f (lift_arrow_whiskering_interchange variance side W U E X j a b m p) =
  lift_arrow_whiskering_interchange variance side (sub f W) (sub f U) (sub f E) (sub f X) (sub f j) (sub f a) (sub f b) (sub f m) (sub f p).
Proof. destruct variance; reflexivity. Qed.

Local Lemma comparison_syntax_substitution f variance side W U E X T j p u u' ell s z m k r :
  sub f (Cone.pulled_comparison_from variance side W U E X T j p u u' ell s z m k r) =
  Cone.pulled_comparison_from variance side (sub f W) (sub f U) (sub f E) (sub f X) (sub f T)
    (sub f j) (sub f p) (sub f u) (sub f u') (sub f ell) (sub f s) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  unfold Cone.pulled_comparison_from, directed_arrow_equality_chain, directed_arrow_equality_reverse.
  rewrite !ChiRightConePrecompositionSubstitution.chain_substitution, !directed_pair_substitution, subst_reflT,
    FibrationUnaryWhiskering.whisker_type_substitution.
  unfold Cone.lifted_m, Cone.lifted_composed, Cone.paired, Cone.composed, Cone.lifted_prefix, Cone.nested_k,
    Cone.pulled_base, Cone.base, Cone.a, Cone.b, Cone.post_m, Cone.post_prefix, Cone.prefix.
  change ChiRightPrecomposeDirected.seq_ with ChiRightConeRebase.prefix_compose.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution, !ChiRightConeRebase.prefix_compose_substitution.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution,
    !UnaryWhiskeringEquations.pre_lift_cell_substitution, !subst_thenm.
  unfold Cone.a, Cone.b.
  now rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution, !subst_thenm.
Qed.

Lemma precomposed_right_equation_from_whiskered_substitution f variance side W U E X T j p u u' ell s z m k r :
  sub f (precomposed_right_equation_from_whiskered variance side W U E X T j p u u' ell s z m k r) =
  precomposed_right_equation_from_whiskered variance side (sub f W) (sub f U) (sub f E) (sub f X) (sub f T)
    (sub f j) (sub f p) (sub f u) (sub f u') (sub f ell) (sub f s) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  unfold precomposed_right_equation_from_whiskered, Cone.pulled_equation_from.
  rewrite cone_comparison_substitution, directed_transport_substitution,
    comparison_syntax_substitution, !interchange_substitution.
  unfold Cone.pulled_k, Cone.nested_k, Cone.post_pulled_m, Cone.post_pulled_prefix, Cone.lifted_m, Cone.lifted_prefix,
    Cone.pulled_prefix, Cone.pulled_m, Cone.pulled, Cone.pulled_base, Cone.flat_base, Cone.boundary, Cone.base,
    Cone.a, Cone.b, Cone.post_m, Cone.post_prefix, Cone.prefix.
  rewrite !move_arrow_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  rewrite !UnaryWhiskeringEquations.post_lift_cell_substitution.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution.
  unfold Cone.pulled, Cone.a, Cone.b.
  now rewrite !subst_assoc3, !subst_thenm.
Qed.
