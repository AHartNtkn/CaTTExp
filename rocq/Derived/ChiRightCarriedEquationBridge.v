(* Compose the ordinary morphism readout with the explicit pre-whiskering comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering Presupposition ProductProjectionTyping
  ResultTypeFormation TermFormation UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRightPreWhiskeredEquation ChiTransportedEquationReflexivity.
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
