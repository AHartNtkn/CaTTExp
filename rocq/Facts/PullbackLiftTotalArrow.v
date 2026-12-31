(* The first leg of the pullback lift, with endpoints from the pullback cone. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  ProductProjectionTyping PullbackFormation FibrationUnaryWhiskering UnaryArrowTransport.

Local Definition move_lift_leg variance side W E a b A B start finish arrow :=
  let gap := gap_at side in
  match variance with
  | Cocart => move_unary_arrow gap W E a b A B start finish arrow
  | Cart => move_unary_arrow gap W E b a B A finish start arrow
  end.

Local Lemma move_lift_leg_typed Σ Γ variance side W E a b A B start finish arrow :
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ a (mapT W E)) ->
  derivable Σ (j_tm Γ b (mapT W E)) ->
  derivable Σ (j_tm Γ A (mapT W E)) ->
  derivable Σ (j_tm Γ B (mapT W E)) ->
  derivable Σ (j_tm Γ start (eqm W E A a)) ->
  derivable Σ (j_tm Γ finish (eqm W E B b)) ->
  derivable Σ (j_tm Γ arrow (arrv variance side W E a b)) ->
  derivable Σ (j_tm Γ (move_lift_leg variance side W E a b A B start finish arrow)
    (arrv variance side W E A B)).
Proof.
  intros W_type total a_type b_type A_type B_type start_type finish_type arrow_type.
  assert (gap : gap_at side <= 1) by (destruct side; simpl; lia).
  destruct variance; apply move_unary_arrow_typed; assumption.
Qed.

Section Pullback.
Context (variance : sign) (side : side) (E S X p t : tm).

Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition q := gen P 2.
Local Definition e := gen P 1.
Local Definition Q := comma_sg variance side B S q.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition R := comma_sg variance side E X p.
Local Definition T := gen R 0.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition old_source := thenm W T E h (gen R 1).
Local Definition new_source := thenm W B E g e.

Definition pullback_comma_first_beta :=
  cone_beta R (pullback_comma_args variance side E S X p t) 1.

Context (a o ell : tm).
Local Definition target := pullback_lift_target variance side E S X p t a o.
Local Definition old_target := thenm W T E h a.
Local Definition new_target := thenm W B E target e.
Local Definition start := reverse_map_equality W E old_source new_source pullback_comma_first_beta.
Local Definition finish := pullback_lift_target_to_total variance side E S X p t a o.
Local Definition arrow := pre_lift_cell variance side W T E h (gen R 1) a ell.

Definition pullback_lift_total_arrow :=
  move_lift_leg variance side W E old_source old_target new_source new_target start finish arrow.

Theorem pullback_lift_total_arrow_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ o (eqm T X (thenm T E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ ell (arrv variance side T E (gen R 1) a)) ->
  derivable Σ (j_tm Γ pullback_lift_total_arrow (arrv variance side W E new_source new_target)).
Proof.
  intros registry total source base project change_base lift lift_over ell_type.
  pose proof (pull_typed Σ Γ E S X p t registry total source base project change_base) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry total source base project change_base) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry total source base project change_base)
    as [q_type _].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type source q_type)
    as (W_type & g_type & _ & _).
  destruct (fibration_comma_typed Σ Γ variance side E X p registry total base project)
    as (T_type & leg_type & _ & _).
  destruct (family_pullback_comma_typed Σ Γ variance side E S X p t registry total source base project change_base)
    as (_ & _ & _ & _ & h_type & start_beta & _).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o registry
    total source base project change_base lift lift_over) as (target_type & _ & finish_type).
  pose proof (thenm_typed Σ Γ W T E h (gen R 1) W_type T_type total h_type leg_type) as old_source_type.
  pose proof (thenm_typed Σ Γ W T E h a W_type T_type total h_type lift) as old_target_type.
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type total g_type e_type) as new_source_type.
  pose proof (thenm_typed Σ Γ W B E target e W_type B_type total target_type e_type) as new_target_type.
  pose proof (reverse_map_equality_typed Σ Γ W E old_source new_source pullback_comma_first_beta
    W_type total old_source_type new_source_type start_beta) as start_type.
  pose proof (pre_lift_cell_typed Σ Γ variance side W T E h (gen R 1) a ell registry
    W_type T_type total h_type leg_type lift ell_type) as arrow_type.
  exact (move_lift_leg_typed Σ Γ variance side W E old_source old_target new_source new_target
    start finish arrow W_type total old_source_type old_target_type new_source_type new_target_type
    start_type finish_type arrow_type).
Qed.
End Pullback.
