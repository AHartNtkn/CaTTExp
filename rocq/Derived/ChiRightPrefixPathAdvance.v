(* Transport an incoming prefix comparison before appending the next change. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality FibrationUnaryWhiskering LaxCommaProjectionTransport
  LiftArrowTransformEquations PullbackLiftTotalArrow.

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
