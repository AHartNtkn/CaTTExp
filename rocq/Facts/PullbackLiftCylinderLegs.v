(* The two canonical cylinder legs of a pullback lift and their endpoint comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation ArrowMapCylinder DirectedPullbackCylinder
  BundledCylinderPullback FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation TensorUnit
  Presupposition ProductProjectionTyping PullbackFormation PullbackLiftBaseEquation PullbackLiftTotalArrow.
Import ListNotations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm assoc3 wh postc glue pull_sg cone_beta.

Local Definition cell_start (variance : sign) (a b : tm) := match variance with Cocart => a | Cart => b end.
Local Definition cell_finish (variance : sign) (a b : tm) := match variance with Cocart => b | Cart => a end.

Local Definition leg_part variance side W X a b r k :=
  arr (cylinder_before side W) (cylinder_after side W) X []
    (cell_start variance a b) (cell_finish variance a b) r k.

Local Definition leg_formed Σ Γ variance side W X a b r :=
  let leg := leg_part variance side W X a b r 0 in
  derivable Σ (j_tm Γ leg (maps (cylinder_inputs side W) X)) /\
  derivable Σ (j_tm Γ (leg_part variance side W X a b r 1)
    (eqm W X (pullback_cylinder_end side W X leg false) (cell_start variance a b))) /\
  derivable Σ (j_tm Γ (leg_part variance side W X a b r 2)
    (eqm W X (pullback_cylinder_end side W X leg true) (cell_finish variance a b))).

Local Lemma leg_formed_from_cell Σ Γ variance side W X a b r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) ->
  derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (arrv variance side W X a b)) ->
  leg_formed Σ Γ variance side W X a b r.
Proof.
  intros registry W_type X_type a_type b_type r_type.
  assert (input : Forall (fun B => derivable Σ (j_tm Γ B star)) [W]) by now constructor.
  destruct variance, side.
  - exact (directed_map_cylinder_typed Σ Γ [W] [] X a b r registry input X_type a_type b_type r_type).
  - exact (directed_map_cylinder_typed Σ Γ [] [W] X a b r registry input X_type a_type b_type r_type).
  - exact (directed_map_cylinder_typed Σ Γ [W] [] X b a r registry input X_type b_type a_type r_type).
  - exact (directed_map_cylinder_typed Σ Γ [] [W] X b a r registry input X_type b_type a_type r_type).
Qed.

Section Lift.
Context (variance : sign) (side : side) (E S X p t a o ell : tm).

Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition g := gen Q 1.
Local Definition target := pullback_lift_target variance side E S X p t a o.

Definition pullback_lift_total_cylinder_part :=
  leg_part variance side W E (thenm W B E g e) (thenm W B E target e)
    (pullback_lift_total_arrow variance side E S X p t a o ell).

Definition pullback_lift_base_cylinder_part :=
  leg_part variance side W S (thenm W B S g q) (thenm W B S target q)
    (pullback_lift_base_arrow variance side E S X p t a o).

Theorem pullback_lift_cylinder_legs_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ a (mapT (gen R 0) E)) ->
  derivable Σ (j_tm Γ o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  leg_formed Σ Γ variance side W E (thenm W B E g e) (thenm W B E target e)
    (pullback_lift_total_arrow variance side E S X p t a o ell) /\
  leg_formed Σ Γ variance side W S (thenm W B S g q) (thenm W B S target q)
    (pullback_lift_base_arrow variance side E S X p t a o).
Proof.
  intros registry total source base project change_base lift lift_over lift_arrow.
  pose proof (pull_typed Σ Γ E S X p t registry total source base project change_base) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry total source base project change_base) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry total source base project change_base)
    as [q_type _].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type source q_type)
    as (W_type & g_type & _ & _).
  destruct (family_pullback_lift_targets_typed Σ Γ variance side E S X p t a o registry
    total source base project change_base lift lift_over) as (target_type & _ & _).
  split.
  - apply leg_formed_from_cell; try assumption.
    + exact (thenm_typed Σ Γ W B E g e W_type B_type total g_type e_type).
    + exact (thenm_typed Σ Γ W B E target e W_type B_type total target_type e_type).
    + exact (pullback_lift_total_arrow_typed variance side E S X p t a o ell Σ Γ
        registry total source base project change_base lift lift_over lift_arrow).
  - apply leg_formed_from_cell; try assumption.
    + exact (thenm_typed Σ Γ W B S g q W_type B_type source g_type q_type).
    + exact (thenm_typed Σ Γ W B S target q W_type B_type source target_type q_type).
    + exact (Logic.proj1 (pullback_lift_base_equation_typed variance side E S X p t a o Σ Γ
        registry total source base project change_base lift lift_over)).
Qed.
End Lift.

Local Definition side_inputs side (W : tm) := match side with After => (W, I_) | Before => (I_, W) end.

Definition pullback_lift_cylinder_compatibility_type variance side E S X p t a o ell :=
  let P := pull_sg E S X p t in
  let W := gen (comma_sg variance side (gen P 0) S (gen P 2)) 0 in
  let A := fst (side_inputs side W) in let B := snd (side_inputs side W) in
  eqT (maps [A; B] X)
    (binary_comp A B E X (pullback_lift_total_cylinder_part variance side E S X p t a o ell 0) p)
    (binary_comp A B S X (pullback_lift_base_cylinder_part variance side E S X p t a o 0) t).

Definition pullback_lift_cylinder variance side E S X p t a o ell agreement :=
  let P := pull_sg E S X p t in
  let W := gen (comma_sg variance side (gen P 0) S (gen P 2)) 0 in
  let A := fst (side_inputs side W) in let B := snd (side_inputs side W) in
  bundled_binary_pullback_cylinder A B E S X p t
    (pullback_lift_total_cylinder_part variance side E S X p t a o ell 0)
    (pullback_lift_base_cylinder_part variance side E S X p t a o 0) agreement.

Local Lemma cylinder_typed_from_parts Σ Γ side W E S X p t m n c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ m (maps (cylinder_inputs side W) E)) ->
  derivable Σ (j_tm Γ n (maps (cylinder_inputs side W) S)) ->
  let A := fst (side_inputs side W) in let B := snd (side_inputs side W) in
  derivable Σ (j_tm Γ c (eqT (maps [A; B] X) (binary_comp A B E X m p) (binary_comp A B S X n t))) ->
  derivable Σ (j_tm Γ (bundled_binary_pullback_cylinder A B E S X p t m n c)
    (maps (cylinder_inputs side W) (pull E S X p t))).
Proof.
  intros registry W_type E_type S_type X_type p_type t_type m_type n_type.
  pose proof (Logic.proj1 (free_arrow_typed Σ Γ (term_context _ _ _ _ W_type))) as interval.
  destruct side; intro c_type; apply bundled_binary_pullback_cylinder_typed; assumption.
Qed.

Theorem pullback_lift_cylinder_typed Σ Γ variance side E S X p t a o ell agreement :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ S star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  let R := comma_sg variance side E X p in
  derivable Σ (j_tm Γ a (mapT (gen R 0) E)) ->
  derivable Σ (j_tm Γ o (eqm (gen R 0) X (thenm (gen R 0) E X a p) (gen R 2))) ->
  derivable Σ (j_tm Γ ell (arrv variance side (gen R 0) E (gen R 1) a)) ->
  derivable Σ (j_tm Γ agreement (pullback_lift_cylinder_compatibility_type variance side E S X p t a o ell)) ->
  let P := pull_sg E S X p t in let Q := comma_sg variance side (gen P 0) S (gen P 2) in
  derivable Σ (j_tm Γ (pullback_lift_cylinder variance side E S X p t a o ell agreement)
    (maps (cylinder_inputs side (gen Q 0)) (pull E S X p t))).
Proof.
  intros registry total source base project change_base R lift lift_over lift_arrow compatible P Q.
  destruct (pullback_lift_cylinder_legs_typed variance side E S X p t a o ell Σ Γ
    registry total source base project change_base lift lift_over lift_arrow) as
    ((m_type & _ & _) & (n_type & _ & _)).
  destruct (family_pullback_comma_typed Σ Γ variance side E S X p t registry total source base project change_base)
    as (W_type & _).
  unfold pullback_lift_cylinder_compatibility_type in compatible.
  unfold pullback_lift_cylinder.
  exact (cylinder_typed_from_parts Σ Γ side (gen Q 0) E S X p t _ _ agreement
    registry W_type total source base project change_base m_type n_type compatible).
Qed.
