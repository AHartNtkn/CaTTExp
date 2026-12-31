(* Completing the directed pullback lift from a compatible cylinder cone. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  DirectedPullbackCylinder PullbackFormation PullbackLiftBaseEquation.
Import ListNotations.

Section Lift.
Context (variance : sign) (side : side) (E S X p t a o : tm).
Context (V cylinder to_total to_source square start finish : tm).

Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition phi := gen Q 3.
Local Definition R := comma_sg variance side E X p.
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition over := pullback_lift_target_over variance side E S X p t a o.
Local Definition at_start := match variance with Cocart => g | Cart => target end.
Local Definition at_finish := match variance with Cocart => target | Cart => g end.
Local Definition lifted := pullback_cylinder_map side W V E S X p t cylinder to_total to_source square.

Definition pullback_lift_from_cylinder :=
  directed_pullback_cylinder side W B lifted at_start at_finish start finish.

Theorem pullback_lift_from_cylinder_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT (gen R 0) E)) ->
  derivable Σ (j_tm Γ o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ cylinder (maps (cylinder_inputs side W) V)) ->
  derivable Σ (j_tm Γ to_total (mapT V E)) ->
  derivable Σ (j_tm Γ to_source (mapT V S)) ->
  derivable Σ (j_tm Γ square (eqm V X (thenm V E X to_total p) (thenm V S X to_source t))) ->
  derivable Σ (j_tm Γ start (eqm W B (pullback_cylinder_end side W B lifted false) at_start)) ->
  derivable Σ (j_tm Γ finish (eqm W B (pullback_cylinder_end side W B lifted true) at_finish)) ->
  let ell := pullback_lift_from_cylinder in
  derivable Σ (j_tm Γ ell (arrv variance side W B g target)) /\
  forall agreement,
    derivable Σ (j_tm Γ agreement (pullback_lift_base_agreement_type variance side E S X p t a o ell)) ->
    derivable Σ (j_tm Γ (pullback_lift_equation variance side E S X p t a o ell agreement)
      (lift_ty variance side B S q W g f phi 3 target over ell (var 0) (var 0))).
Proof.
  intros registry total source base project change_base lift lift_over V_type cylinder_type
    to_total_type to_source_type square_type start_type finish_type ell.
  pose proof (pull_typed Σ Γ E S X p t registry total source base project change_base) as B_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry total source base project change_base)
    as [q_type _].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type source q_type)
    as (W_type & g_type & _ & _).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o registry
    total source base project change_base lift lift_over) as (target_type & _ & _).
  pose proof (pullback_cylinder_map_typed Σ Γ side W V E S X p t cylinder to_total to_source square registry
    W_type V_type total source base project change_base cylinder_type to_total_type to_source_type square_type)
    as lifted_type.
  assert (oriented_maps : forall v (C D : tm) h k,
    derivable Σ (j_tm Γ h (mapT C D)) ->
    derivable Σ (j_tm Γ k (mapT C D)) ->
    derivable Σ (j_tm Γ (match v with Cocart => h | Cart => k end) (mapT C D)) /\
    derivable Σ (j_tm Γ (match v with Cocart => k | Cart => h end) (mapT C D))).
  { intros [] C D h k h_type k_type; split; assumption. }
  destruct (oriented_maps variance W B g target g_type target_type) as [start_map finish_map].
  assert (orientation : forall v W B f g, arrv v side W B f g =
    cellT side W B (match v with Cocart => f | Cart => g end) (match v with Cocart => g | Cart => f end)).
  { intros []; reflexivity. }
  assert (ell_type : derivable Σ (j_tm Γ ell (arrv variance side W B g target))).
  { rewrite orientation. exact (directed_pullback_cylinder_typed Σ Γ side W B lifted at_start at_finish
      start finish registry lifted_type start_map finish_map start_type finish_type). }
  split; [exact ell_type|].
  intros agreement agreement_type.
  exact (Logic.proj2 (pullback_lift_base_equation_typed variance side E S X p t a o Σ Γ registry
    total source base project change_base lift lift_over) ell agreement ell_type agreement_type).
Qed.
End Lift.
