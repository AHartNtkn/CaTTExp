(* The directed lift and its projection equation for the pulled-back family. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackLifts FibrationUnaryWhiskering PullbackLiftEndpointBaseProjection PullbackLiftEndpointCommutation
  PullbackLiftCylinderExtraction PullbackLiftCylinderEndpointPaths PullbackLiftTotalArrow.

Section PullbackLift.
Context (variance : sign) (side : side) (E S X p t a o old_lift old_equation : tm).
Local Definition P := pull_sg E S X p t.
Local Definition U := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side U S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition over := pullback_lift_target_over variance side E S X p t a o.
Local Definition first_square := pullback_lift_endpoint_commutation variance side E S X p t a o old_lift old_equation false.
Local Definition last_square := pullback_lift_endpoint_commutation variance side E S X p t a o old_lift old_equation true.

Definition family_pullback_directed_lift :=
  pullback_lift_arrow variance side E S X p t a o old_lift old_equation first_square last_square.
Definition family_pullback_lift_projection_equation :=
  pullback_lift_projection_equation variance side E S X p t a o old_lift old_equation first_square last_square.

Theorem family_pullback_lift_and_projection_equation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen R 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma old_lift (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_equation
    (lift_ty variance side E X p (gen R 0) (gen R 1) (gen R 2) (gen R 3) 3 a o old_lift (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma family_pullback_directed_lift (arrv variance side W U (gen Q 1) target)) /\
  derivable Sigma (j_tm Gamma family_pullback_lift_projection_equation
     (lift_ty variance side U S q W (gen Q 1) (gen Q 2) (gen Q 3) 3 target over family_pullback_directed_lift (var 0) (var 0))).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type.
  pose proof (pullback_lift_endpoint_commutation_typed variance side E S X p t a o old_lift old_equation false Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type) as first_type.
  pose proof (pullback_lift_endpoint_commutation_typed variance side E S X p t a o old_lift old_equation true Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type) as last_type.
  exact (pullback_lift_and_projection_equation_typed variance side E S X p t a o old_lift old_equation
    first_square last_square Sigma Gamma registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type
    first_type last_type).
Qed.

Local Definition first_path := pullback_lift_endpoint_path variance side E S X p t a o old_lift old_equation false first_square.
Local Definition last_path := pullback_lift_endpoint_path variance side E S X p t a o old_lift old_equation true last_square.
Local Definition first_total :=
  pullback_lift_endpoint_projection true variance side E S X p t a o old_lift old_equation false first_square.
Local Definition last_total :=
  pullback_lift_endpoint_projection true variance side E S X p t a o old_lift old_equation true last_square.

Definition family_pullback_directed_lift_comparison :=
  pullback_lift_extracted_projection variance side E S X p t a o old_lift old_equation first_path last_path
    true first_total last_total.

Definition family_pullback_directed_lift_comparison_type :=
  let g := gen Q 1 in
  eqT (arrv variance side W E (thenm W U E g e) (thenm W U E target e))
    (post_lift_cell variance side W U E g target family_pullback_directed_lift e)
    (pullback_lift_total_arrow variance side E S X p t a o old_lift).

Theorem family_pullback_directed_lift_comparison_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen R 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma old_lift (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_equation
    (lift_ty variance side E X p (gen R 0) (gen R 1) (gen R 2) (gen R 3) 3 a o old_lift (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma family_pullback_directed_lift_comparison family_pullback_directed_lift_comparison_type).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type.
  assert (square_type : forall endpoint, derivable Sigma
    (j_tm Gamma (pullback_lift_endpoint_commutation variance side E S X p t a o old_lift old_equation endpoint)
      (pullback_lift_endpoint_commutation_type variance side E S X p t a o old_lift old_equation endpoint))).
  { intro endpoint.
    exact (pullback_lift_endpoint_commutation_typed variance side E S X p t a o old_lift old_equation endpoint Sigma Gamma
      registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type). }
  assert (path_type : forall endpoint, derivable Sigma
    (j_tm Gamma (pullback_lift_endpoint_path variance side E S X p t a o old_lift old_equation endpoint
      (pullback_lift_endpoint_commutation variance side E S X p t a o old_lift old_equation endpoint))
      (pullback_lift_endpoint_type variance side E S X p t a o old_lift old_equation endpoint))).
  { intro endpoint.
    exact (pullback_lift_endpoint_path_typed variance side E S X p t a o old_lift old_equation endpoint
      (pullback_lift_endpoint_commutation variance side E S X p t a o old_lift old_equation endpoint) Sigma Gamma
      registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type (square_type endpoint)). }
  pose proof (pullback_lift_endpoint_projection_typed true variance side E S X p t a o old_lift old_equation false first_square
    Sigma Gamma registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type (square_type false))
    as first_type.
  pose proof (pullback_lift_endpoint_projection_typed true variance side E S X p t a o old_lift old_equation true last_square
    Sigma Gamma registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type (square_type true))
    as last_type.
  exact (pullback_lift_total_extraction_typed variance side E S X p t a o old_lift old_equation first_path last_path
    Sigma Gamma first_total last_total registry E_type S_type X_type p_type t_type a_type o_type old_lift_type old_eq_type
    (path_type false) (path_type true) first_type last_type).
Qed.
End PullbackLift.
