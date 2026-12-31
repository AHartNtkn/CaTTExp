(* The projections of each endpoint of the canonical pullback lift cylinder. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledCylinderProjections BundledCylinderPullback CylinderEndpointProjection DirectedPullbackCylinder
  FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation ProductProjectionTyping PullbackFormation
  PullbackLiftCylinderLegs.

Local Definition chosen (variance : sign) (endpoint : bool) (source target : tm) :=
  match variance with Cocart => if endpoint then target else source | Cart => if endpoint then source else target end.
Local Definition row (endpoint : bool) := if endpoint then 2 else 1.

Local Lemma oriented_endpoint Σ Γ variance side W X a b z endpoint :
  PullbackLiftCylinderLegs.leg_formed Σ Γ variance side W X a b z ->
  derivable Σ (j_tm Γ (PullbackLiftCylinderLegs.leg_part variance side W X a b z (row endpoint))
    (eqm W X (pullback_cylinder_end side W X (PullbackLiftCylinderLegs.leg_part variance side W X a b z 0) endpoint)
      (chosen variance endpoint a b))).
Proof. intros (_ & start & finish). destruct variance, endpoint; assumption. Qed.

Local Lemma bundled_projection_type_at_interval side W E S X p t m n agreement (first : bool) :
  let A := fst (PullbackLiftCylinderLegs.side_inputs side W) in
  let B := snd (PullbackLiftCylinderLegs.side_inputs side W) in
  let P := pull_sg E S X p t in
  let Y := if first then E else S in
  bundled_cylinder_projection_type A B E S X p t m n agreement first =
  eqT (maps (cylinder_inputs side W) Y)
    (CylinderEndpointProjection.binary_post side W (gen P 0) Y
      (bundled_binary_pullback_cylinder A B E S X p t m n agreement) (gen P (if first then 1 else 2)))
    (if first then m else n).
Proof. destruct side, first; reflexivity. Qed.

Section Endpoint.
Context (variance : sign) (side : side) (E S X p t a o ell agreement : tm).
Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition V := fst (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition U := snd (PullbackLiftCylinderLegs.side_inputs side W).
Local Definition lift := pullback_lift_cylinder variance side E S X p t a o ell agreement.
Local Definition m := pullback_lift_total_cylinder_part variance side E S X p t a o ell 0.
Local Definition n := pullback_lift_base_cylinder_part variance side E S X p t a o 0.
Local Definition m_eval endpoint := pullback_lift_total_cylinder_part variance side E S X p t a o ell (row endpoint).
Local Definition n_eval endpoint := pullback_lift_base_cylinder_part variance side E S X p t a o (row endpoint).

Definition pullback_lift_total_endpoint_projection_type endpoint :=
  eqm W E (thenm W B E (pullback_cylinder_end side W B lift endpoint) e)
    (chosen variance endpoint (thenm W B E g e) (thenm W B E target e)).
Definition pullback_lift_base_endpoint_projection_type endpoint :=
  eqm W S (thenm W B S (pullback_cylinder_end side W B lift endpoint) q)
    (chosen variance endpoint (thenm W B S g q) (thenm W B S target q)).

Definition pullback_lift_total_endpoint_projection endpoint :=
  cylinder_endpoint_projection side W B E lift e m (bundled_cylinder_projection V U E S X p t m n agreement true)
    endpoint (chosen variance endpoint (thenm W B E g e) (thenm W B E target e)) (m_eval endpoint).
Definition pullback_lift_base_endpoint_projection endpoint :=
  cylinder_endpoint_projection side W B S lift q n (bundled_cylinder_projection V U E S X p t m n agreement false)
    endpoint (chosen variance endpoint (thenm W B S g q) (thenm W B S target q)) (n_eval endpoint).

Theorem pullback_lift_cylinder_endpoint_projections_typed Σ Γ endpoint :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT (gen R 0) E)) ->
  derivable Σ (j_tm Γ o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Σ (j_tm Γ agreement (pullback_lift_cylinder_compatibility_type variance side E S X p t a o ell)) ->
  derivable Σ (j_tm Γ (pullback_lift_total_endpoint_projection endpoint) (pullback_lift_total_endpoint_projection_type endpoint)) /\
  derivable Σ (j_tm Γ (pullback_lift_base_endpoint_projection endpoint) (pullback_lift_base_endpoint_projection_type endpoint)).
Proof.
  intros registry total source base project change_base lift_target lift_over arrow compatible.
  pose proof (pull_typed Σ Γ E S X p t registry total source base project change_base) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry total source base project change_base) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry total source base project change_base)
    as [q_type _].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type source q_type)
    as (W_type & g_type & _ & _).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o registry
    total source base project change_base lift_target lift_over) as (target_type & _).
  pose proof (pullback_lift_cylinder_legs_typed variance side E S X p t a o ell Σ Γ
    registry total source base project change_base lift_target lift_over arrow) as [m_parts n_parts].
  pose proof (oriented_endpoint Σ Γ variance side W E _ _ _ endpoint m_parts) as m_end.
  pose proof (oriented_endpoint Σ Γ variance side W S _ _ _ endpoint n_parts) as n_end.
  destruct m_parts as (m_type & _). destruct n_parts as (n_type & _).
  pose proof (pullback_lift_cylinder_typed Σ Γ variance side E S X p t a o ell agreement
    registry total source base project change_base lift_target lift_over arrow compatible) as lift_type.
  pose proof (pullback_lift_cylinder_projections_typed Σ Γ variance side E S X p t a o ell agreement
    registry total source base project change_base lift_target lift_over arrow compatible true) as total_beta.
  pose proof (pullback_lift_cylinder_projections_typed Σ Γ variance side E S X p t a o ell agreement
    registry total source base project change_base lift_target lift_over arrow compatible false) as base_beta.
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type total g_type e_type) as g_E_type.
  pose proof (thenm_typed Σ Γ W B E target e W_type B_type total target_type e_type) as target_E_type.
  pose proof (thenm_typed Σ Γ W B S g q W_type B_type source g_type q_type) as g_S_type.
  pose proof (thenm_typed Σ Γ W B S target q W_type B_type source target_type q_type) as target_S_type.
  assert (oriented_map : forall v at_end Y first last, derivable Σ (j_tm Γ first (mapT W Y)) ->
    derivable Σ (j_tm Γ last (mapT W Y)) ->
    derivable Σ (j_tm Γ (chosen v at_end first last) (mapT W Y))).
  { intros [] [] Y first last first_type last_type; assumption. }
  assert (total_eq : derivable Σ (j_tm Γ (bundled_cylinder_projection V U E S X p t m n agreement true)
    (eqT (maps (cylinder_inputs side W) E) (CylinderEndpointProjection.binary_post side W B E lift e) m))).
  { pose proof (bundled_projection_type_at_interval side W E S X p t m n agreement true) as shape.
    exact (eq_rect _ (fun T => derivable Σ (j_tm Γ (bundled_cylinder_projection V U E S X p t m n agreement true) T))
      total_beta _ shape). }
  assert (base_eq : derivable Σ (j_tm Γ (bundled_cylinder_projection V U E S X p t m n agreement false)
    (eqT (maps (cylinder_inputs side W) S) (CylinderEndpointProjection.binary_post side W B S lift q) n))).
  { pose proof (bundled_projection_type_at_interval side W E S X p t m n agreement false) as shape.
    exact (eq_rect _ (fun T => derivable Σ (j_tm Γ (bundled_cylinder_projection V U E S X p t m n agreement false) T))
      base_beta _ shape). }
  split.
  - exact (cylinder_endpoint_projection_typed Σ Γ side W B E lift e m _ endpoint _ (m_eval endpoint)
      registry W_type B_type total lift_type e_type m_type total_eq (oriented_map _ _ _ _ _ g_E_type target_E_type) m_end).
  - exact (cylinder_endpoint_projection_typed Σ Γ side W B S lift q n _ endpoint _ (n_eval endpoint)
      registry W_type B_type source lift_type q_type n_type base_eq (oriented_map _ _ _ _ _ g_S_type target_S_type) n_end).
Qed.
End Endpoint.
