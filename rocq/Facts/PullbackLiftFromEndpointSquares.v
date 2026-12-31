(* Extracting the lift using square commutations at both ends of the canonical cylinder. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackLifts PullbackLiftCylinderEndpointPaths PullbackLiftCylinderExtraction.

Section Lift.
Context (variance : sign) (side : side) (E S X p t a o old_ell old_c first_square last_square : tm).
Context (first_projected last_projected : tm).
Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition phi := gen Q 3.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition over := pullback_lift_target_over variance side E S X p t a o.
Local Definition endpoint_type := pullback_lift_endpoint_commutation_type variance side E S X p t a o old_ell old_c.
Local Definition make_path := pullback_lift_endpoint_path variance side E S X p t a o old_ell old_c.
Local Definition first := make_path false first_square.
Local Definition last := make_path true last_square.
Local Definition projected_type := pullback_lift_endpoint_projection_agreement variance side E S X p t a o old_ell old_c false.
Definition pullback_lift_arrow_from_endpoint_squares :=
  pullback_lift_extracted_arrow variance side E S X p t a o old_ell old_c first last.
Definition pullback_lift_equation_from_endpoint_squares :=
  pullback_lift_extracted_equation variance side E S X p t a o old_ell old_c first last first_projected last_projected.

Theorem pullback_lift_from_endpoint_squares_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma S star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) -> derivable Sigma (j_tm Gamma t (mapT S X)) ->
  derivable Sigma (j_tm Gamma a (mapT (gen R 0) E)) ->
  derivable Sigma (j_tm Gamma o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Sigma (j_tm Gamma old_ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Sigma (j_tm Gamma old_c
    (lift_ty variance side E X p (gen R 0) (gen R 1) (gen R 2) (gen R 3) 3 a o old_ell (var 0) (var 0))) ->
  derivable Sigma (j_tm Gamma first_square (endpoint_type false)) ->
  derivable Sigma (j_tm Gamma last_square (endpoint_type true)) ->
  derivable Sigma (j_tm Gamma pullback_lift_arrow_from_endpoint_squares (arrv variance side W B g target)) /\
  (derivable Sigma (j_tm Gamma first_projected (projected_type false first)) ->
   derivable Sigma (j_tm Gamma last_projected (projected_type true last)) ->
   derivable Sigma (j_tm Gamma pullback_lift_equation_from_endpoint_squares
     (lift_ty variance side B S q W g f phi 3 target over pullback_lift_arrow_from_endpoint_squares (var 0) (var 0)))).
Proof.
  intros registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type first_square_type last_square_type.
  pose proof (pullback_lift_endpoint_path_typed variance side E S X p t a o old_ell old_c false first_square Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type first_square_type) as first_type.
  pose proof (pullback_lift_endpoint_path_typed variance side E S X p t a o old_ell old_c true last_square Sigma Gamma
    registry E_type S_type X_type p_type t_type a_type o_type old_ell_type old_c_type last_square_type) as last_type.
  exact (pullback_lift_cylinder_extraction_typed variance side E S X p t a o old_ell old_c first last
    Sigma Gamma first_projected last_projected registry E_type S_type X_type p_type t_type a_type o_type
    old_ell_type old_c_type first_type last_type).
Qed.
End Lift.
