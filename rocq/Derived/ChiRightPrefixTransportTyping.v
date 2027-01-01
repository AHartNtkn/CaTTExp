(* Typing for the prefix comparison used in restricting a right χ-cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering LaxCommaProjectionTransport
  LiftArrowTransformEquations Presupposition ProductProjectionTyping PullbackEndpointProjectionPasting
  PullbackLiftTotalArrow SphereBridgeTyping UnaryWhiskeringEquations PullbackSquarePastingLaws
  SubstitutionJudgment DirectedArrowEquality.
From CaTTExp.Derived Require Import ChiRestrictionEquation.
Import ListNotations.
Local Abbreviation v := var.
Module Q := ChiRestrictionEquation.

Theorem right_precompose_prefix_typed Sigma Gamma variance side W V T E t h u u' ell :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_tm Gamma (Q.chi_precompose_comparison variance side W V T E t h u u' ell)
    (Q.precompose_type variance side W V T E t h u u' ell)).
Proof.
  intros W_type V_type T_type E_type t_type h_type u_type u'_type ell_type.
  set (args := [ell;u';u;h;t;E;T;V;W]).
  set (D := tel_ctx (Q.precompose_parameters variance side)).
  set (C := lower_ty 9 (Q.precompose_type variance side (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))).
  assert (shape : C[^args] = Q.precompose_type variance side W V T E t h u u' ell).
  { destruct variance, side; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 115 105).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - unfold D, args, Q.precompose_parameters.
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Theorem right_prefix_face_typed Sigma Gamma variance side W E X p a b A B l r old new compared :
  let on x := thenm W E X x p in
  let post x y h := PullbackEndpointProjectionPasting.post_path W E X p x y h in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma A (mapT W E)) -> derivable Sigma (j_tm Gamma B (mapT W E)) ->
  derivable Sigma (j_tm Gamma l (eqm W E A a)) -> derivable Sigma (j_tm Gamma r (eqm W E B b)) ->
  derivable Sigma (j_tm Gamma old (arrv variance side W E a b)) ->
  derivable Sigma (j_tm Gamma new (arrv variance side W E A B)) ->
  derivable Sigma (j_tm Gamma compared (moved_prefix_equality variance side W E a b A B l r old new)) ->
  derivable Sigma (j_tm Gamma (Q.prefix_comparison variance side W E X p a b A B l r old new compared)
    (eqT (arrv variance side W X (on A) (on B))
      (PullbackLiftTotalArrow.move_lift_leg variance side W X (on a) (on b) (on A) (on B) (post A a l) (post B b r)
        (post_lift_cell variance side W E X a b old p))
      (post_lift_cell variance side W E X A B new p))).
Proof.
  intros on post registry W_type E_type X_type p_type a_type b_type A_type B_type l_type r_type old_type new_type compared_type.
  pose proof (fun x H => thenm_typed Sigma Gamma W E X x p W_type E_type X_type H p_type) as on_type.
  pose proof (lift_moved_arrow_postcomposition_typed Sigma Gamma variance side W E X a b A B l r old p
    W_type E_type X_type a_type b_type A_type B_type l_type r_type old_type p_type) as interchange.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Sigma Gamma variance side W E a b A B l r old
    W_type E_type a_type b_type A_type B_type l_type r_type old_type) as moved.
  pose proof (post_lift_arrow_equation_typed Sigma Gamma variance side W E X p A B _ new compared
    W_type E_type X_type p_type A_type B_type moved new_type compared_type) as changed.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on A) (on B)
    _ _ _ registry interchange) as (posted_moved & moved_posted).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X (on A) (on B)
    _ _ _ registry changed) as (_ & new_posted).
  exact (LaxCommaProjectionTransport.chain_typed Sigma Gamma variance side W X (on A) (on B) _ _ _ _ _
    W_type X_type (on_type A A_type) (on_type B B_type) posted_moved moved_posted new_posted interchange changed).
Qed.

Definition advance_prefix_path variance side W X a b A B l r x y z e changed :=
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X a b A B l r in
  directed_arrow_equality_chain variance side W X A B (move x) (move y) z
    (lift_transport_arrow_equation variance side W X a b A B l r x y e) changed.

Theorem advance_prefix_path_typed Sigma Gamma variance side W X a b A B l r x y z e changed :
  let S := arrv variance side W X a b in
  let T := arrv variance side W X A B in
  let move := PullbackLiftTotalArrow.move_lift_leg variance side W X a b A B l r in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma A (mapT W X)) -> derivable Sigma (j_tm Gamma B (mapT W X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma e (eqT S x y)) ->
  derivable Sigma (j_tm Gamma changed (eqT T (move y) z)) ->
  derivable Sigma (j_tm Gamma (advance_prefix_path variance side W X a b A B l r x y z e changed) (eqT T (move x) z)).
Proof.
  intros S T move registry W_type X_type a_type b_type A_type B_type l_type r_type e_type changed_type.
  pose proof (lift_transport_arrow_equation_typed Sigma Gamma variance side W X a b A B l r x y e
    registry W_type X_type a_type b_type A_type B_type l_type r_type e_type) as moved.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B _ _ _
    registry moved) as (mx & my).
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Sigma Gamma variance side W X A B _ _ _
    registry changed_type) as (_ & z_type).
  exact (directed_arrow_equality_chain_typed Sigma Gamma variance side W X A B _ _ _ _ _
    registry W_type X_type A_type B_type mx my z_type moved changed_type).
Qed.
