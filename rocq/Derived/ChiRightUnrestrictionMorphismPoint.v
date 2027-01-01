From CaTTExp.Facts Require Import DirectedArrowPrecomposition.
From CaTTExp.Derived Require Import ChiRightEquationTransport.
(* Replace the carried equation at the identity morphism by its explicit pre-whiskering. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CheckedSignaturePrefixes ConeSubstitution FibrationUnaryWhiskering
  JudgmentPresentations LaxCommaProjectionTransport OrdinaryLastLiftFormation OrdinaryMorphismFormation
  Presupposition ProductProjectionTyping PullbackMorphismFormation ResultTypeFormation TermFormation
  UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRestrictionEquation
  ChiRightConePrecompositionInput ChiRightConeRebase ChiRightConeTyping ChiRightPreWhiskeredEquation ChiRightRestrictionNaturality
  ChiRightRestrictionPoint ChiRightUnrestriction ChiRightUnrestrictionWhiskeredEquation
  ChiRightUpperMorphismReadout ChiTransportedEquationReflexivity LastMorphismUpperArgument.

(* Compose the ordinary morphism readout with the explicit pre-whiskering comparison. *)
Module CarriedEquation.
Import ListNotations.

Section Bridge.
Context (variance : sign) (side : side) (W U X j a b x y r c q : tm).
Local Abbreviation raw := (pre_whiskered_directed_equation variance side W U X j a b x y r).
Local Abbreviation explicit := (pre_lift_arrow_equation variance side W U X j a b x y r).
Local Abbreviation src := (arrv variance side U X a b).
Local Abbreviation dst := (pre_lift_arrow_equation_type variance side W U X j a b x y).
Local Abbreviation p := (pre_whiskered_directed_equation_comparison variance side W U X j a b x y r).
Local Abbreviation A := (thenm W U X j a).
Local Abbreviation B := (thenm W U X j b).
Local Abbreviation X' := (pre_lift_cell variance side W U X j a b x).
Local Abbreviation Y' := (pre_lift_cell variance side W U X j a b y).
Definition carried_equation_bridge :=
  ChiTransportedEquationReflexivity.equation_chain variance side W X A B X' Y' c raw explicit q p.
Definition carried_equation_bridge_type := eqT dst c explicit.

Theorem carried_equation_bridge_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma j (mapT W U)) ->
  derivable Sigma (j_tm Gamma a (mapT U X)) -> derivable Sigma (j_tm Gamma b (mapT U X)) ->
  derivable Sigma (j_tm Gamma x src) -> derivable Sigma (j_tm Gamma y src) ->
  derivable Sigma (j_tm Gamma r (eqT src x y)) ->
  derivable Sigma (j_tm Gamma q (eqT dst c raw)) ->
  derivable Sigma (j_tm Gamma carried_equation_bridge carried_equation_bridge_type).
Proof.
  intros registry W_type U_type X_type j_type a_type b_type x_type y_type r_type q_type.
  pose proof (pre_whiskered_directed_equation_comparison_typed Sigma Gamma variance side W U X j a b x y r
    W_type U_type X_type j_type a_type b_type x_type y_type r_type) as path.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry path)) as path_formed.
  assert (equations : derivable Sigma (j_tm Gamma raw dst) /\ derivable Sigma (j_tm Gamma explicit dst)).
  { destruct variance, side; exact (typed_cell_endpoints _ _ _ _ _ _ _ path_formed). }
  destruct equations as [raw_type explicit_type].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry q_type)) as q_formed.
  assert (c_type : derivable Sigma (j_tm Gamma c dst)).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ q_formed)). }
  pose proof (thenm_typed Sigma Gamma W U X j a W_type U_type X_type j_type a_type) as A_type.
  pose proof (thenm_typed Sigma Gamma W U X j b W_type U_type X_type j_type b_type) as B_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U X j a b x registry W_type U_type X_type j_type
    a_type b_type x_type) as X_type'.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W U X j a b y registry W_type U_type X_type j_type
    a_type b_type y_type) as Y_type'.
  assert (shape : dst = eqT (arrv variance side W X A B) X' Y').
  { destruct variance, side; reflexivity. }
  unfold pre_whiskered_directed_equation_comparison_type in path.
  unfold carried_equation_bridge_type.
  rewrite shape in path, q_type, c_type, raw_type, explicit_type |- *.
  exact (ChiTransportedEquationReflexivity.equation_chain_typed Sigma Gamma variance side W X A B X' Y'
    c raw explicit q p W_type X_type A_type B_type X_type' Y_type' c_type raw_type explicit_type q_type path).
Qed.
End Bridge.
End CarriedEquation.

Import CarriedEquation.
Import ListNotations.
Local Abbreviation v := var.

Section Identity.
Context (variance : sign) (side : side) (E X p T u u' ell W s z m k r : tm).
Local Abbreviation R := (Rsg variance side E X p T u u' ell).
Local Abbreviation args := [r;k;m;z;s;W].
Local Abbreviation ones := (one_mor Last (entries R) args).
Local Abbreviation tail := (skipn 1 ones).
Local Abbreviation low := [k;m;z;s;W].
Local Abbreviation Id := (id_ob W).
Local Abbreviation d := (part_at R args 5).
Local Abbreviation a := (thenm W T E s u).
Local Abbreviation b := (thenm W T E s u').
Local Abbreviation on x := (thenm W E X x p).
Local Abbreviation pref := (post_lift_cell variance side W E X a b
  (pre_lift_cell variance side W T E s u u' ell) p).
Local Abbreviation x := (post_lift_cell variance side W E X a z m p).
Local Abbreviation y := (ChiRightConeRebase.prefix_compose variance side W X (on a) (on b) (on z) pref k).
Definition carried := carried_ d (tail ++ low).
Local Abbreviation raw := (pre_whiskered_directed_equation variance side W W X Id (on a) (on z) x y r).
Definition explicit := pre_lift_arrow_equation variance side W W X Id (on a) (on z) x y r.
Local Abbreviation A := (right_whiskered_equation_type variance side W W E X T Id p u u' ell s z m k).
Local Definition one_comparison := nth 0 ones (v 0).
Definition right_identity_equation_bridge :=
  carried_equation_bridge variance side W W X Id (on a) (on z) x y r carried one_comparison.
Definition right_identity_equation_bridge_type := eqT A carried explicit.

Local Lemma identity_tail_shape :
  tail = [nth 1 ones (v 0);nth 2 ones (v 0);nth 3 ones (v 0);nth 4 ones (v 0);Id].
Proof. unfold tail, ones. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. Qed.

Theorem right_identity_equation_bridge_typed Sigma Gamma :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last (entries R) ->
  derivable Sigma (j_args Gamma args (sg_ctx (entries R))) ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma right_identity_equation_bridge right_identity_equation_bridge_type).
Proof.
  intros registry signature fields E_type X_type p_type T_type u_type u'_type ell_type.
  destruct (read_right_cone Sigma Gamma variance side E X p T u u' ell W s z m k r fields) as (left & _ & r_type).
  destruct (read_left_cone Sigma Gamma variance side E T u W s z m left) as (W_type & s_type & z_type & _).
  rewrite ChiRightEquationTransport.right_comparison_shape in r_type.
  change (derivable Sigma (j_tm Gamma r (eqT (arrv variance side W X (on a) (on z)) x y))) in r_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
    (on a) (on z) x y r registry r_type) as (x_type & y_type).
  pose proof (thenm_typed Sigma Gamma W T E s u W_type T_type E_type s_type u_type) as a_type.
  pose proof (thenm_typed Sigma Gamma W E X a p W_type E_type X_type a_type p_type) as on_a.
  pose proof (thenm_typed Sigma Gamma W E X z p W_type E_type X_type z_type p_type) as on_z.
  pose proof (morphism_identity_formation Sigma Gamma Last (entries R) args registry signature fields) as identity.
  pose proof (formed_signature_placement_in_any Sigma Gamma Last (entries R) signature) as placed.
  destruct (any_signature_entries _ placed) as (base & base_placed).
  apply signature_over_iff in signature as checks.
  destruct (CheckedSignaturePrefixes.checked_signature_scopes Sigma Gamma Last (entries R) registry placed (Forall_inv_tail checks))
    as (scope & context).
  assert (mors : sg_mor R = 6).
  { exact (Logic.proj2 (ChiRightRestrictionNaturality.right_cone_widths variance side E X p T u u' ell)). }
  assert (shape : ones = one_comparison :: tail).
  { unfold ones, one_comparison, tail. rewrite right_cone_shape, ChiSourceChange.left_chi_shape. reflexivity. }
  assert (identity_args : derivable Sigma (j_args Gamma (one_comparison :: tail) (mor_ctx R args args ones))).
  { rewrite <- shape. exact identity. }
  pose proof (last_morphism_upper_argument Sigma Gamma (entries R) args args tail one_comparison 5
    base_placed scope context fields fields identity_args mors) as component.
  rewrite identity_tail_shape in component.
  rewrite right_upper_morphism_readout in component.
  unfold right_upper_morphism_readout_type in component.
  rewrite <- identity_tail_shape in component.
  change (derivable Sigma (j_tm Gamma one_comparison (eqT A carried raw))) in component.
  assert (type_shape : A = pre_lift_arrow_equation_type variance side W W X Id (on a) (on z) x y).
  { unfold right_whiskered_equation_type, pre_lift_arrow_equation_type,
      ChiRightConePrecompositionInput.pulled_base, ChiRightConePrecompositionInput.lifted_m,
      ChiRightConePrecompositionInput.lifted_composed, ChiRightConePrecompositionInput.post_m,
      ChiRightConePrecompositionInput.composed, ChiRightConePrecompositionInput.post_prefix,
      ChiRightConePrecompositionInput.prefix, ChiRightConePrecompositionInput.a,
      ChiRightConePrecompositionInput.b, ChiRightConePrecompositionInput.base,
      DirectedArrowPrecomposition.seq_, ChiRightConeRebase.prefix_compose.
    reflexivity. }
  unfold right_identity_equation_bridge, right_identity_equation_bridge_type.
  rewrite type_shape in component |- *.
  exact (carried_equation_bridge_typed variance side W W X Id (on a) (on z) x y r carried one_comparison
    Sigma Gamma registry W_type W_type X_type (object_identity_typed Sigma Gamma W W_type)
    on_a on_z x_type y_type r_type component).
Qed.
End Identity.
