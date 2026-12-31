(* The universal arrow compared with the adjusted arrow in the pullback comma. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  LaxCommaProjectionTransport ProductProjectionTyping PullbackFormation.

Section PullbackComma.
Context (variance : sign) (side : side) (E S X p t : tm).
Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition q := gen P 2.
Local Definition e := gen P 1.
Local Definition Q := comma_sg variance side B S q.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition f_X := thenm W S X f t.
Local Definition g_E := thenm W B E g e.
Local Definition adjusted := pullback_comma_cell variance side W B E S X g e q p t (gen P 3) f (gen Q 3).

Definition pullback_comma_projection_transport :=
  lax_comma_projection_transport variance side E X p W g_E f_X adjusted.

Definition pullback_comma_projection_transport_type :=
  lax_comma_projection_transport_type variance side E X p W g_E f_X adjusted.

Theorem pullback_comma_projection_transport_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ pullback_comma_projection_transport pullback_comma_projection_transport_type).
Proof.
  intros registry E_type S_type X_type p_type t_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type square_type].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & f_type & phi_type).
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type E_type g_type e_type) as g_E_type.
  pose proof (thenm_typed Σ Γ W S X f t W_type S_type X_type f_type t_type) as f_X_type.
  pose proof (FamilyPullbackCommaTyping.pullback_comma_cell_typed Σ Γ variance side W B E S X g e q p t (gen P 3) f (gen Q 3)
    registry W_type B_type E_type S_type X_type g_type e_type q_type p_type t_type square_type f_type phi_type)
    as adjusted_type.
  exact (lax_comma_projection_transport_typed variance side E X p W g_E f_X adjusted Σ Γ
    registry E_type X_type p_type W_type g_E_type f_X_type adjusted_type).
Qed.
End PullbackComma.
