(* Evaluating a pullback cone on an interval cylinder. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation ArrowMapCylinder
  PlanarPostcompositionTyping Presupposition PullbackFormation.
Import ListNotations.

Definition cylinder_before side (W : tm) := match side with Before => [] | After => [W] end.
Definition cylinder_after side (W : tm) := match side with Before => [W] | After => [] end.
Definition cylinder_inputs side W := cylinder_before side W ++ I_ :: cylinder_after side W.
Definition cylinder_hom side W B := arr_hom (cylinder_before side W) (cylinder_after side W) B [].

Definition pullback_cylinder_map side W V E S X p t m e x i :=
  term (postc (map_cel (cylinder_inputs side W) V m) (pull E S X p t)
    (into_pull E S X p t V e x i)).

Definition pullback_cylinder_end side W B lifted endpoint :=
  term (at_end (the_I (gap_at side)) endpoint (Cel (cylinder_hom side W B) lifted)).

Definition directed_pullback_cylinder side W B lifted a b start finish :=
  arrow_move (the_I (gap_at side)) (Cel (cylinder_hom side W B) lifted)
    a start b finish.

Theorem pullback_cylinder_map_typed Σ Γ side W V E S X p t m e x i :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ m (maps (cylinder_inputs side W) V)) ->
  derivable Σ (j_tm Γ e (mapT V E)) ->
  derivable Σ (j_tm Γ x (mapT V S)) ->
  derivable Σ (j_tm Γ i (eqm V X (thenm V E X e p) (thenm V S X x t))) ->
  derivable Σ (j_tm Γ (pullback_cylinder_map side W V E S X p t m e x i)
    (maps (cylinder_inputs side W) (pull E S X p t))).
Proof.
  intros registry W_type V_type E_type S_type X_type p_type t_type m_type e_type x_type i_type.
  pose proof (Logic.proj1 (free_arrow_typed Σ Γ (term_context _ _ _ _ W_type))) as interval_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as pullback_type.
  pose proof (into_pull_typed Σ Γ E S X p t V e x i registry E_type S_type X_type p_type t_type
    V_type e_type x_type i_type) as cone_type.
  apply planar_postcomposition_typed; try assumption.
  destruct side; cbn [cylinder_inputs cylinder_before cylinder_after]; now repeat constructor.
Qed.

Theorem directed_pullback_cylinder_typed Σ Γ side W B lifted a b start finish :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ lifted (maps (cylinder_inputs side W) B)) ->
  derivable Σ (j_tm Γ a (mapT W B)) ->
  derivable Σ (j_tm Γ b (mapT W B)) ->
  derivable Σ (j_tm Γ start (eqm W B (pullback_cylinder_end side W B lifted false) a)) ->
  derivable Σ (j_tm Γ finish (eqm W B (pullback_cylinder_end side W B lifted true) b)) ->
  derivable Σ (j_tm Γ (directed_pullback_cylinder side W B lifted a b start finish)
    (cellT side W B a b)).
Proof.
  intros registry lifted_type a_type b_type start_type finish_type.
  destruct side.
  - exact (cylinder_directed_map_typed Σ Γ [W] [] B lifted a b start finish
      registry lifted_type a_type b_type start_type finish_type).
  - exact (cylinder_directed_map_typed Σ Γ [] [W] B lifted a b start finish
      registry lifted_type a_type b_type start_type finish_type).
Qed.
