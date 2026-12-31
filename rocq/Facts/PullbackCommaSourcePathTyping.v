(* Typing the first endpoint transport of the pullback comma comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  LaxCommaCellComponent ProductProjectionTyping PullbackCommaArrowPaths PullbackFormation SelfPullPasteFormation.
Import ListNotations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm.

Local Lemma comma_first_pasting_typed Σ Γ variance side E X p W e x z :
  let R := comma_sg variance side E X p in let T := gen R 0 in let a := gen R 1 in
  let args := [z; x; e; W] in let h := lft R args 0 in let h1 := lft R args 1 in
  let D := part_at R args 1 in let f := [h; T] in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ e (mapT W E)) ->
  derivable Σ (j_tm Γ h (mapT W T)) ->
  derivable Σ (j_tm Γ (Lc W T E X h a p (carried_ D f) e h1 (drop_ D f))
    (eqm W X (thenm W T X h (thenm T E X a p)) (thenm W E X e p))).
Proof.
  intros R T a args h h1 D f registry E_type X_type p_type W_type e_type h_type.
  destruct (fibration_comma_typed Σ Γ variance side E X p registry E_type X_type p_type)
    as (T_type & a_type & _).
  destruct (lax_comma_map_components_typed variance side E X p W e x z Σ Γ h_type) as [h1_type _].
  destruct (pull_first_part_drop_typed Σ Γ E X (var 0) W e x (var 0) T h
    registry E_type W_type e_type T_type h_type) as [carried_type drop_type].
  exact (Lc_typed Σ Γ W T E X h a p (carried_ D f) e h1 (drop_ D f)
    W_type T_type E_type X_type h_type a_type p_type carried_type e_type h1_type drop_type).
Qed.

Theorem pullback_comma_source_path_typed Σ Γ variance side E S X p t :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  let P := pull_sg E S X p t in let B := gen P 0 in let q := gen P 2 in let e := gen P 1 in
  let Q := comma_sg variance side B S q in let R := comma_sg variance side E X p in
  let W := gen Q 0 in let g := gen Q 1 in let T := gen R 0 in
  let h := pullback_comma_map variance side E S X p t in
  derivable Σ (j_tm Γ (pullback_comma_source_path variance side E S X p t)
    (eqm W X (thenm W T X h (thenm T E X (gen R 1) p)) (thenm W E X (thenm W B E g e) p))).
Proof.
  intros registry E_type S_type X_type p_type t_type P B q e Q R W g T h.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type _].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & _ & _).
  destruct (family_pullback_comma_typed Σ Γ variance side E S X p t registry E_type S_type X_type p_type t_type)
    as (_ & _ & _ & _ & h_type & _).
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type E_type g_type e_type) as g_E_type.
  exact (comma_first_pasting_typed Σ Γ variance side E X p W (PullbackCommaArrowPaths.g_E variance side E S X p t)
    (PullbackCommaArrowPaths.f_X variance side E S X p t) (PullbackCommaArrowPaths.phi variance side E S X p t)
    registry E_type X_type p_type W_type g_E_type h_type).
Qed.
