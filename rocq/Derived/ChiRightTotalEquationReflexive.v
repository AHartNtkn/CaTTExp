(* The explicitly transported top equation at the reflexive total path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FibrationUnaryWhiskering LiftArrowTransformEquations
  PullbackLiftTotalArrow ProductProjectionTyping Presupposition ResultTypeFormation
  LaxCommaProjectionTransport PullbackConeCenterComputation DirectedEndpointTransportLaws SphereBridgeTyping UnaryMapEquations UnaryArrowTransport UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiOutgoingTransportReturn ChiPostArrowUnit ChiRightConeRebase
  ChiRightTotalEquationExplicit ChiRightTotalEquationReflexivePaste ChiRightTotalEquationReflexivePaths
  ChiRightTotalRebaseUnit ChiRestrictionEquation ChiTotalUnitPrimitive ChiUnitTransportEquation.
Import ListNotations.
(* Prefer unfolding the local comparison over a shared map or pasting operation. *)
Local Strategy 1000 [thenm postc glue].

Module E := ChiRightTotalEquationExplicit.
Module P := ChiRightTotalEquationReflexivePaths.

Section Reflexive.
Context (variance : sign) (side : side) (W E0 X p a b z pref m k r : tm).
Local Abbreviation on x := (thenm W E0 X x p).
Local Abbreviation I x := (reflT (mapT W E0) x).
Local Abbreviation M := (right_total_first_moved variance side W E0 a z z (I z) m).
Local Abbreviation K := (right_total_second_moved variance side W E0 X p b z z (I z) k).
Local Abbreviation prefix := (P.pref variance side W E0 X p a b pref).
Local Abbreviation prefix' := (P.moved_pref variance side W E0 X p a b pref).
Local Abbreviation k' := (P.k' variance side W E0 X p b z k).
Local Abbreviation cmp f k := (ChiRightConeRebase.prefix_compose variance side W X (on a) (on b) (on z) f k).
Local Abbreviation x := (P.image_first variance side W E0 X p a z m).
Local Abbreviation xm := (P.on_move variance side W E0 X p a z x).
Local Abbreviation xf := (P.image_first variance side W E0 X p a z M).
Local Abbreviation y := (cmp prefix k).
Local Abbreviation ym := (P.on_move variance side W E0 X p a z y).
Local Abbreviation ys := (cmp prefix' k').
Local Abbreviation yn := (cmp prefix k').
Local Abbreviation yf := (cmp prefix K).
Local Abbreviation L := (P.first_unit variance side W E0 X p a z m).
Local Abbreviation l := (P.first_move variance side W E0 X p a z m).
Local Abbreviation R := (P.second_unit variance side W E0 X p a b z pref k).
Local Abbreviation d1 := (P.composition_move variance side W E0 X p a b z pref k).
Local Abbreviation d2 := (P.prefix_change variance side W E0 X p a b z pref k).
Local Abbreviation d3 := (P.second_move variance side W E0 X p a b z pref k).
Local Abbreviation ux := (P.on_move_unit variance side W E0 X p a z x).
Local Abbreviation uy := (P.on_move_unit variance side W E0 X p a z y).
Local Abbreviation a_loop := (P.image W E0 X p a).
Local Abbreviation z_loop := (P.image_z W E0 X p z).
Local Abbreviation A_unit := (P.image_refl W E0 X p a).
Local Abbreviation Z_unit := (P.image_z_refl W E0 X p z).
Local Abbreviation act := (lift_transport_arrow_equation variance side W X (on a) (on z) (on a) (on z) a_loop z_loop x y r).
Local Abbreviation fu := (post_lift_arrow_equation variance side W E0 X p a z M M (reflT (arrv variance side W E0 a z) M)).
Definition explicit_total_reflexive_comparison :=
  right_total_reflexive_paste variance side W X (on a) (on z) x xm xf y ym ys yn yf L l r R act ux uy d1 d2 d3 fu
    (transport_unit_equation variance side W X (on a) (on z) a_loop z_loop x y r A_unit Z_unit)
    (P.right_total_left_reflexive variance side W E0 X p a z m)
    (P.right_total_right_reflexive variance side W E0 X p a b z pref k)
    (ChiRightConeRebase.post_unit variance side W E0 X p a z M).
Local Lemma center_shape :
    ChiRightTotalEquationReflexivePaste.reflexive_paste variance side W X (on a) (on z) x xf y yf L r R =
    E.reflexive_equation variance side W E0 X p a b z pref m k r.
Proof.
    unfold ChiRightTotalEquationReflexivePaste.reflexive_paste, E.reflexive_equation, ChiRightConeRebase.rebase_right_cone_equation,
      ChiRightConeRebase.image, ChiRightConeRebase.composite, ChiRightConeRebase.on, P.image_first, P.first_unit, P.second_unit, P.pref, P.K.
    reflexivity.
Qed.

Local Lemma explicit_shape :
    ChiRightTotalEquationReflexivePaste.original_paste variance side W X (on a) (on z) xm xf ym ys yn yf l act d1 d2 d3 fu =
    E.right_total_equation_explicit variance side W E0 X p a b z z (I z) pref m k r.
Proof.
    unfold ChiRightTotalEquationReflexivePaste.original_paste, ChiRightTotalEquationReflexivePaste.action_path,
      E.right_total_equation_explicit, E.moved_equation, E.m_moved, E.k_moved, E.k_moved_with_post,
      E.k_source, E.k_target, E.pA, E.pB, E.pZ, E.prefix_base, E.on,
      ChiRightConeRebase.rebase_right_cone_equation, ChiRightConeRebase.image, ChiRightConeRebase.composite, ChiRightConeRebase.on,
      move_cone_equation, P.image_first, P.first_move, P.second_move, P.composition_move, P.prefix_change, P.pref, P.k', P.K,
      P.on_move, P.image, P.image_z, P.reverse_z, ChiRestrictionEquation.post_arrow, ChiRestrictionEquation.seq_base,
      ChiRestrictionEquation.on, ChiRestrictionEquation.l', ChiRestrictionEquation.r', ChiRestrictionEquation.last',
      ChiRestrictionEquation.image_path, right_total_first_moved.
    reflexivity.
Qed.

Theorem explicit_total_reflexive_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E0 star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT E0 X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E0)) -> derivable Sigma (j_tm Gamma b (mapT W E0)) ->
  derivable Sigma (j_tm Gamma z (mapT W E0)) ->
  derivable Sigma (j_tm Gamma pref (arrv variance side W E0 a b)) ->
  derivable Sigma (j_tm Gamma m (arrv variance side W E0 a z)) ->
  derivable Sigma (j_tm Gamma k (arrv variance side W X (on b) (on z))) ->
  derivable Sigma (j_tm Gamma r (right_cone_equation variance side W E0 X p a b z prefix m k)) ->
  derivable Sigma (j_tm Gamma explicit_total_reflexive_comparison
    (E.explicit_total_reflexive_comparison_type variance side W E0 X p a b z pref m k r)).
Proof.
  intros registry W_type E_type X_type p_type a_type b_type z_type pref_type m_type k_type r_type.
  pose proof (fun g gt => thenm_typed Sigma Gamma W E0 X g p W_type E_type X_type gt p_type) as projected.
  pose proof (fun g gt => unary_map_refl_typed Sigma Gamma W E0 g W_type E_type gt) as point_E.
  pose proof (fun g gt => sphere_post_equation_typed Sigma Gamma W E0 X g g _ p registry
    W_type E_type X_type gt gt (point_E g gt) p_type) as loop_type.
  pose proof (reverse_map_equality_typed Sigma Gamma W E0 z z _ W_type E_type z_type z_type (point_E z z_type))
    as inv_z_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W E0 X z z _ p
    registry W_type E_type X_type z_type z_type inv_z_type p_type) as z_loop_type.
  pose proof (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E0 X p a W_type E_type X_type p_type a_type) as a_unit_type.
  pose proof (ChiRightTotalRebaseUnit.posted_unit_typed Sigma Gamma W E0 X p z W_type E_type X_type p_type z_type)
    as z_unit_type.
  pose proof (post_lift_cell_typed Sigma Gamma variance side W E0 X a b pref p registry
    W_type E_type X_type a_type b_type pref_type p_type) as prefix_type.
  change (derivable Sigma (j_tm Gamma r (eqT (arrv variance side W X (on a) (on z)) x y))) in r_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
    (on a) (on z) x y r registry r_type) as (x_type & y_type).
  pose proof (right_total_first_unit_typed Sigma Gamma variance side W E0 a z m
    W_type E_type a_type z_type m_type) as m_unit.
  pose proof (right_total_second_unit_typed Sigma Gamma variance side W E0 X p b z k registry
    W_type E_type X_type p_type b_type z_type k_type) as k_unit.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W E0
    a z m M _ registry m_unit) as (_ & M_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X
    (on b) (on z) k K _ registry k_unit) as (_ & K_type).
  pose proof (directed_arrow_refl_typed Sigma Gamma variance side W E0 a z M registry M_type) as M_refl.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E0 X p a z m M _
    W_type E_type X_type p_type a_type z_type m_type M_type m_unit) as L_type.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E0 X p a z M M _
    W_type E_type X_type p_type a_type z_type M_type M_type M_refl) as fu_type.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E0 X a z a z (I a)
    (P.reverse_z W E0 z) m p W_type E_type X_type a_type z_type a_type z_type (point_E _ a_type)
    inv_z_type m_type p_type) as l_type.
  pose proof (ChiOutgoingTransportReturn.change_outgoing_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    prefix k K _ W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    prefix_type k_type K_type k_unit) as R_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X (on a) (on z) (on a) (on z)
    a_loop z_loop x y r registry W_type X_type (projected _ a_type) (projected _ z_type)
    (projected _ a_type) (projected _ z_type) (loop_type _ a_type) z_loop_type r_type) as act_type.
  pose proof (fun v vt => move_unit_typed Sigma Gamma variance side W X (on a) (on z) a_loop z_loop v A_unit Z_unit
    W_type X_type (projected _ a_type) (projected _ z_type) (loop_type _ a_type) z_loop_type vt a_unit_type z_unit_type)
    as unit_arrow.
  pose proof (transport_unit_equation_typed Sigma Gamma variance side W X (on a) (on z) a_loop z_loop x y r A_unit Z_unit
    W_type X_type (projected _ a_type) (projected _ z_type) (loop_type _ a_type) z_loop_type
    x_type y_type r_type a_unit_type z_unit_type) as action_comparison.
  pose proof (P.right_total_left_reflexive_typed Sigma Gamma variance side W E0 X p a z m
    W_type E_type X_type p_type a_type z_type m_type) as left_comparison.
  pose proof (P.right_total_right_reflexive_typed variance side W E0 X p a b z pref k Sigma Gamma
    registry W_type E_type X_type p_type a_type b_type z_type pref_type k_type) as right_comparison.
  pose proof (post_arrow_unit_typed Sigma Gamma variance side W E0 X p a z M
    W_type E_type X_type p_type a_type z_type M_type) as reflexive_comparison.
  pose proof (ChiOutgoingTransportReturn.transport_composite_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    (on a) (on b) (on z) a_loop (P.image W E0 X p b) z_loop prefix k
    W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    (projected _ a_type) (projected _ b_type) (projected _ z_type)
    (loop_type _ a_type) (loop_type _ b_type) z_loop_type prefix_type k_type) as d1_type.
  pose proof (P.prefix_unit_comparison_typed Sigma Gamma variance side W E0 X p a b pref
    W_type E_type X_type p_type a_type b_type pref_type) as prefix_compared.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry prefix_compared)) as pref_formed.
  assert (prefix_move_type : derivable Sigma (j_tm Gamma (P.prefix_move variance side W E0 X p a b pref)
    (eqT (arrv variance side W X (on a) (on b)) prefix' prefix))).
  { destruct variance, side; exact (Logic.proj1 (typed_cell_endpoints _ _ _ _ _ _ _ pref_formed)). }
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on b)
    prefix' prefix _ registry prefix_move_type) as (prefix'_type & _).
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W X (on b) (on z) (on b) (on z)
    (P.image W E0 X p b) z_loop k W_type X_type (projected _ b_type) (projected _ z_type)
    (projected _ b_type) (projected _ z_type) (loop_type _ b_type) z_loop_type k_type) as k'_type.
  pose proof (ChiOutgoingTransportReturn.compose_comparison_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    prefix' prefix k' _ W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    prefix'_type prefix_type k'_type prefix_move_type) as d2_type.
  (* Align the correction from the moved right arrow to the chosen total-moved arrow. *)
  assert (k_correction : derivable Sigma (j_tm Gamma (E.k_comparison variance side W E0 X p b z z (I z) k)
    (eqT (arrv variance side W X (on b) (on z)) k' K))).
  {
    exact (directed_endpoint_transport_congruence_typed Sigma Gamma variance side W X (on b) (on z) (on b) (on z)
      _ _ _ _ k k _ _ _ W_type X_type (projected _ b_type) (projected _ z_type)
      (projected _ b_type) (projected _ z_type) (loop_type _ b_type) z_loop_type
      (unary_map_refl_typed Sigma Gamma W X _ W_type X_type (projected _ b_type)) z_loop_type k_type k_type
      (PullbackConeCenterComputation.post_refl_typed Sigma Gamma W E0 X p b W_type E_type X_type p_type b_type)
      (LiftArrowTransformEquations.map_path_refl_typed Sigma Gamma W X (on z) (on z) z_loop registry z_loop_type)
      (directed_arrow_refl_typed Sigma Gamma variance side W X (on b) (on z) k registry k_type)).
  }
  pose proof (ChiOutgoingTransportReturn.change_outgoing_typed Sigma Gamma variance side W X (on a) (on b) (on z)
    prefix k' K _ W_type X_type (projected _ a_type) (projected _ b_type) (projected _ z_type)
    prefix_type k'_type K_type k_correction) as d3_type.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    x xm _ registry (unit_arrow x x_type)) as (_ & xm_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    x xf _ registry L_type) as (_ & xf_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    y ym _ registry (unit_arrow y y_type)) as (_ & ym_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    ys yn _ registry d2_type) as (ys_type & yn_type).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on a) (on z)
    y yf _ registry R_type) as (_ & yf_type).
  pose proof (right_total_reflexive_paste_typed Sigma Gamma variance side W X (on a) (on z) x xm xf y ym ys yn yf
    L l r R act ux uy d1 d2 d3 fu _ _ _ _ W_type X_type (projected _ a_type) (projected _ z_type)
    x_type xm_type xf_type y_type ym_type ys_type yn_type yf_type L_type l_type r_type R_type act_type
    (unit_arrow x x_type) (unit_arrow y y_type) d1_type d2_type d3_type fu_type
    action_comparison left_comparison right_comparison reflexive_comparison) as result.
  unfold right_total_reflexive_paste_type in result.
  rewrite center_shape, explicit_shape in result.
  exact result.
Qed.
End Reflexive.
