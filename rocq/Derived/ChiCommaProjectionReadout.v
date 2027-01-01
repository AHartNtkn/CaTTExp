(* Recover a supplied coordinate path from the first morphism component. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import PullbackCommaArrowPaths ResultTypeFormation ConeProjectionFormation TermFormation JudgmentPresentations CylinderEvaluationPostcomposition FibrationCommaFormation PullbackEndpointProjectionPasting SphereBridgeTyping ProductProjectionTyping Presupposition PullbackConeComparison PullbackSquarePastingLaws SubstitutionJudgment UnaryMapEquations.
From CaTTExp.Derived Require Import ChiCommaEndomorphism ChiCommaReturn FibrationCommaTyping OrdinaryContractionFrameComputation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 2)].
Definition projection_morphism_readout_type W Y x carried appeared drop beta :=
  let component := PullbackConeComparison.projection_to_morphism W Y x carried appeared drop beta in
  eqq W Y appeared x (span (mH W Y) carried appeared x component drop) beta.
Definition projection_morphism_readout W Y x carried appeared drop beta :=
  gencoh parameters (projection_morphism_readout_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    [W; Y; x; carried; appeared; drop; beta].

Theorem projection_morphism_readout_typed Sigma Gamma W Y x carried appeared drop beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma Y star) ->
  derivable Sigma (j_tm Gamma x (mapT W Y)) -> derivable Sigma (j_tm Gamma carried (mapT W Y)) ->
  derivable Sigma (j_tm Gamma appeared (mapT W Y)) ->
  derivable Sigma (j_tm Gamma drop (eqm W Y carried x)) -> derivable Sigma (j_tm Gamma beta (eqm W Y appeared x)) ->
  derivable Sigma (j_tm Gamma (projection_morphism_readout W Y x carried appeared drop beta)
    (projection_morphism_readout_type W Y x carried appeared drop beta)).
Proof.
  intros W_type Y_type x_type carried_type appeared_type drop_type beta_type.
  set (D := tel_ctx parameters).
  set (C := projection_morphism_readout_type (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [beta; drop; appeared; carried; x; Y; W]).
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 62 53).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Definition change_parameters :=
  let W := v 0 in let Y := v 1 in let x := v 2 in let y := v 3 in let z := v 4 in
  let L := eqm W Y x y in let R := eqm W Y y z in
  [star; star; mapT W Y; mapT W Y; mapT W Y; L; R; R; eqm W Y x z;
   eqq W Y y z (v 6) (v 7);
   eqq W Y x z (cylinder_endpoint_chain W Y x y z (v 5) (v 6)) (v 8)].

Local Definition change_type W Y x y z first second result :=
  eqq W Y x z (cylinder_endpoint_chain W Y x y z first second) result.

Definition change_projection_paste W Y x y z first second second' result change pasting :=
  gencoh change_parameters (change_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (v 8))
    [W; Y; x; y; z; first; second; second'; result; change; pasting].

Lemma change_projection_paste_typed Sigma Gamma W Y x y z first second second' result change pasting :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma Y star) ->
  derivable Sigma (j_tm Gamma x (mapT W Y)) -> derivable Sigma (j_tm Gamma y (mapT W Y)) ->
  derivable Sigma (j_tm Gamma z (mapT W Y)) ->
  derivable Sigma (j_tm Gamma first (eqm W Y x y)) ->
  derivable Sigma (j_tm Gamma second (eqm W Y y z)) ->
  derivable Sigma (j_tm Gamma second' (eqm W Y y z)) ->
  derivable Sigma (j_tm Gamma result (eqm W Y x z)) ->
  derivable Sigma (j_tm Gamma change (eqq W Y y z second second')) ->
  derivable Sigma (j_tm Gamma pasting (change_type W Y x y z first second result)) ->
  derivable Sigma (j_tm Gamma (change_projection_paste W Y x y z first second second' result change pasting)
    (change_type W Y x y z first second' result)).
Proof.
  intros W_type Y_type x_type y_type z_type first_type second_type second'_type result_type change_typed pasting_typed.
  set (D := tel_ctx change_parameters).
  set (C := change_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 3) (v 2)).
  set (args := [pasting; change; result; second'; second; first; z; y; x; Y; W]).
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 70 60).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Definition read_first_projection W Y center x carried appeared drop beta alpha center_beta comparison :=
  let component := PullbackConeComparison.projection_to_morphism W Y x carried appeared drop beta in
  let computed := span (mH W Y) carried appeared x component drop in
  change_projection_paste W Y center appeared x alpha computed beta center_beta
    (projection_morphism_readout W Y x carried appeared drop beta) comparison.

Theorem read_first_projection_typed Sigma Gamma W Y center x carried appeared drop beta alpha center_beta comparison :
  let component := PullbackConeComparison.projection_to_morphism W Y x carried appeared drop beta in
  let computed := span (mH W Y) carried appeared x component drop in
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma Y star) ->
  derivable Sigma (j_tm Gamma center (mapT W Y)) -> derivable Sigma (j_tm Gamma x (mapT W Y)) ->
  derivable Sigma (j_tm Gamma carried (mapT W Y)) -> derivable Sigma (j_tm Gamma appeared (mapT W Y)) ->
  derivable Sigma (j_tm Gamma drop (eqm W Y carried x)) -> derivable Sigma (j_tm Gamma beta (eqm W Y appeared x)) ->
  derivable Sigma (j_tm Gamma alpha (eqm W Y center appeared)) ->
  derivable Sigma (j_tm Gamma center_beta (eqm W Y center x)) ->
  derivable Sigma (j_tm Gamma comparison (change_type W Y center appeared x alpha computed center_beta)) ->
  derivable Sigma (j_tm Gamma (read_first_projection W Y center x carried appeared drop beta alpha center_beta comparison)
    (change_type W Y center appeared x alpha beta center_beta)).
Proof.
  intros component computed registry W_type Y_type center_type x_type carried_type appeared_type drop_type beta_type
    alpha_type center_beta_type comparison_type.
  pose proof (PullbackConeComparison.projection_to_morphism_typed W Sigma Gamma Y x carried appeared drop beta
    registry W_type Y_type x_type carried_type appeared_type drop_type beta_type) as component_type.
  pose proof (UnaryMapEquations.unary_map_span_typed Sigma Gamma W Y carried appeared x component drop
    registry W_type Y_type carried_type appeared_type x_type component_type drop_type) as computed_type.
  pose proof (projection_morphism_readout_typed Sigma Gamma W Y x carried appeared drop beta
    W_type Y_type x_type carried_type appeared_type drop_type beta_type) as readout.
  exact (change_projection_paste_typed Sigma Gamma W Y center appeared x alpha computed beta center_beta _ comparison
    W_type Y_type center_type appeared_type x_type alpha_type computed_type beta_type center_beta_type readout comparison_type).
Qed.

Section Comma.
Context (variance : sign) (side : side) (V E a W u y g k beta_first beta_second directed : tm).
Local Abbreviation J := (comma_sg variance side V E a).
Local Abbreviation U := (gen J 0).
Local Abbreviation t := (gen J 1).
Local Abbreviation args := [g; y; u; W].
Local Abbreviation center := (lft J args 0).
Local Abbreviation carried := (carried_ (part_at J args 1) [k; U]).
Local Abbreviation drop := (drop_ (part_at J args 1) [k; U]).
Local Abbreviation compare := (chi_comma_cone_to_map variance side V E a W u y g k beta_first beta_second directed).
Local Definition source := thenm W U V center t.
Local Definition appeared := thenm W U V k t.
Local Definition alpha := PullbackEndpointProjectionPasting.post_path W U V t center k compare.
Local Definition center_beta := cone_beta J args 1.
Local Definition component := PullbackConeComparison.projection_to_morphism W V u carried appeared drop beta_first.
Local Definition computed := span (mH W V) carried appeared u component drop.
Definition comma_projection_compatibility_type := change_type W V source appeared u alpha computed center_beta.
Definition comma_first_projection_type := change_type W V source appeared u alpha beta_first center_beta.
Definition comma_first_projection_readout comparison :=
  read_first_projection W V source u carried appeared drop beta_first alpha center_beta comparison.

Theorem comma_first_projection_readout_typed Sigma Gamma comparison :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma beta_first (eqm W V appeared u)) ->
  derivable Sigma (j_tm Gamma compare (eqm W U center k)) ->
  derivable Sigma (j_tm Gamma comparison comma_projection_compatibility_type) ->
  derivable Sigma (j_tm Gamma (comma_first_projection_readout comparison) comma_first_projection_type).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type compare_type comparison_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E a registry V_type E_type a_type)
    as (U_type & t_type & _).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side V E a W u y g
    registry V_type E_type a_type W_type u_type y_type g_type) as (center_type & center_beta_type & _).
  destruct (pull_first_part_drop_typed Sigma Gamma V E (v 0) W u y (v 0) U k
    registry V_type W_type u_type U_type k_type) as (carried_type & drop_type).
  pose proof (thenm_typed Sigma Gamma W U V center t W_type U_type V_type center_type t_type) as source_type.
  pose proof (thenm_typed Sigma Gamma W U V k t W_type U_type V_type k_type t_type) as appeared_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W U V center k compare t
    registry W_type U_type V_type center_type k_type compare_type t_type) as alpha_type.
  exact (read_first_projection_typed Sigma Gamma W V source u carried appeared drop beta_first alpha center_beta comparison
    registry W_type V_type source_type u_type carried_type appeared_type drop_type beta_type alpha_type
    center_beta_type comparison_type).
Qed.
End Comma.
