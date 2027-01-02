From CaTTExp.Kernel Require Judgments.
From CaTTExp.Facts Require ResultTypeFormation.
From CaTTExp.Facts Require ConeProjectionFormation.
From CaTTExp.Facts Require TermFormation.
From CaTTExp.Facts Require JudgmentPresentations.
From CaTTExp.Facts Require CylinderEvaluationPostcomposition.
From CaTTExp.Facts Require FibrationCommaFormation.
From CaTTExp.Facts Require PullbackEndpointProjectionPasting.
From CaTTExp.Facts Require SphereBridgeTyping.
From CaTTExp.Facts Require ProductProjectionTyping.
From CaTTExp.Facts Require Presupposition.
From CaTTExp.Facts Require PullbackConeComparison.
From CaTTExp.Facts Require PullbackSquarePastingLaws.
From CaTTExp.Facts Require SubstitutionJudgment.
From CaTTExp.Facts Require UnaryMapEquations.
From CaTTExp.Derived Require ChiCommaEndomorphism.
From CaTTExp.Derived Require ChiCommaReturn.
From CaTTExp.Derived Require FibrationCommaTyping.
From CaTTExp.Facts Require PullbackCommaArrowPaths LaxCommaCellComponent.
From CaTTExp.Derived Require OrdinaryContractionFrameComputation.

Module ChiCommaProjectionReadout.
(* Recover a supplied coordinate path from the first morphism component. *)
Import Judgments.
Import ResultTypeFormation ConeProjectionFormation TermFormation JudgmentPresentations CylinderEvaluationPostcomposition FibrationCommaFormation PullbackEndpointProjectionPasting SphereBridgeTyping ProductProjectionTyping Presupposition PullbackConeComparison PullbackSquarePastingLaws SubstitutionJudgment UnaryMapEquations.
Import ChiCommaEndomorphism ChiCommaReturn FibrationCommaTyping.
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

Definition change_type W Y x y z first second result :=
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

Section Second.
Context (variance : sign) (side : side) (V E a W u y g k beta_first beta_second directed : tm).
Local Abbreviation J := (comma_sg variance side V E a).
Local Abbreviation U := (gen J 0).
Local Abbreviation t := (gen J 2).
Local Abbreviation args := [g; y; u; W].
Local Abbreviation center := (lft J args 0).
Local Definition first := ChiCommaReturn.first variance side V E a W u y g k beta_first.
Local Abbreviation inputs := [first;k;gen J 1;U].
Local Abbreviation carried := (carried_ (part_at J args 2) inputs).
Local Abbreviation drop := (drop_ (part_at J args 2) inputs).
Local Abbreviation compare := (chi_comma_cone_to_map variance side V E a W u y g k beta_first beta_second directed).
Local Definition second_source := thenm W U E center t.
Local Definition second_appeared := thenm W U E k t.
Local Definition second_alpha := PullbackEndpointProjectionPasting.post_path W U E t center k compare.
Local Definition second_center_beta := cone_beta J args 2.
Local Definition second_computed := span (mH W E) carried second_appeared y
  (ChiCommaReturn.second variance side V E a W u y g k beta_first beta_second) drop.
Definition comma_second_projection_type := change_type W E second_source second_appeared y second_alpha beta_second second_center_beta.
Definition comma_second_projection_readout comparison :=
  read_first_projection W E second_source y carried second_appeared drop beta_second second_alpha second_center_beta comparison.

Theorem comma_second_projection_readout_typed Sigma Gamma comparison :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) ->
  derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) ->
  derivable Sigma (j_tm Gamma beta_second (eqm W E second_appeared y)) ->
  derivable Sigma (j_tm Gamma first (LaxCommaCellComponent.lax_comma_first_morphism_type variance side V E a W u y g k)) ->
  derivable Sigma (j_tm Gamma compare (eqm W U center k)) ->
  derivable Sigma (j_tm Gamma comparison (change_type W E second_source second_appeared y second_alpha second_computed second_center_beta)) ->
  derivable Sigma (j_tm Gamma (comma_second_projection_readout comparison) comma_second_projection_type).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type k_type beta_type first_type compare_type comparison_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E a registry V_type E_type a_type)
    as (U_type & first_gen_type & t_type & _).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side V E a W u y g
    registry V_type E_type a_type W_type u_type y_type g_type) as (center_type & _ & center_beta_type).
  destruct (pull_second_part_drop_typed Sigma Gamma V E (v 0) W u y (v 0) U (gen J 1) k first
    registry V_type E_type W_type u_type y_type U_type first_gen_type k_type first_type) as (carried_type & drop_type).
  pose proof (thenm_typed Sigma Gamma W U E center t W_type U_type E_type center_type t_type) as source_type.
  pose proof (thenm_typed Sigma Gamma W U E k t W_type U_type E_type k_type t_type) as appeared_type.
  pose proof (sphere_post_equation_typed Sigma Gamma W U E center k compare t
    registry W_type U_type E_type center_type k_type compare_type t_type) as alpha_type.
  exact (read_first_projection_typed Sigma Gamma W E second_source y carried second_appeared drop beta_second second_alpha second_center_beta comparison
    registry W_type E_type source_type y_type carried_type appeared_type drop_type beta_type alpha_type
    center_beta_type comparison_type).
Qed.
End Second.
End ChiCommaProjectionReadout.

Module ChiCommaProjectionPoint.
(* The canonical point and frame for the projection of a lax-comma contraction. *)
Import Judgments.
Import PullbackCommaArrowPaths ResultTypeFormation ConeProjectionFormation TermFormation JudgmentPresentations CylinderEvaluationPostcomposition FibrationCommaFormation PullbackEndpointProjectionPasting SphereBridgeTyping ProductProjectionTyping Presupposition PullbackConeComparison PullbackSquarePastingLaws SubstitutionJudgment UnaryMapEquations.
Import ChiCommaEndomorphism ChiCommaReturn FibrationCommaTyping OrdinaryContractionFrameComputation.
Import ChiCommaProjectionReadout.
Import ListNotations.
Local Abbreviation v := var.

Local Definition point_parameters :=
  let W := v 0 in let U := v 1 in let V := v 2 in let center := v 3 in let p := v 4 in
  let E := eqm W U center center in
  [star; star; star; mapT W U; mapT U V; mapT W V; E;
   eqT E (v 6) (reflT (mapT W U) center); eqm W V (thenm W U V center p) (v 5)].

Definition projected_reflexive_point_type W U V center p x proof beta :=
  let source := thenm W U V center p in
  let post := PullbackEndpointProjectionPasting.post_path W U V p center center proof in
  eqq W V source x (cylinder_endpoint_chain W V source source x post beta) beta.
Definition projected_reflexive_point W U V center p x proof computation beta :=
  gencoh point_parameters (projected_reflexive_point_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 8))
    [W; U; V; center; p; x; proof; computation; beta].

Theorem projected_reflexive_point_typed Sigma Gamma W U V center p x proof computation beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma center (mapT W U)) ->
  derivable Sigma (j_tm Gamma p (mapT U V)) -> derivable Sigma (j_tm Gamma x (mapT W V)) ->
  derivable Sigma (j_tm Gamma proof (eqm W U center center)) ->
  derivable Sigma (j_tm Gamma computation (eqq W U center center proof (reflT (mapT W U) center))) ->
  derivable Sigma (j_tm Gamma beta (eqm W V (thenm W U V center p) x)) ->
  derivable Sigma (j_tm Gamma (projected_reflexive_point W U V center p x proof computation beta)
    (projected_reflexive_point_type W U V center p x proof beta)).
Proof.
  intros W_type U_type V_type center_type p_type x_type proof_type computation_type beta_type.
  set (D := tel_ctx point_parameters).
  set (C := projected_reflexive_point_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 0)).
  set (args := [beta; computation; proof; x; p; center; V; U; W]).
  lazymatch goal with |- ?result =>
    refine ((_ : derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) <: result)
  end.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D C args 80 70).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Local Lemma checked_contraction_computation Sigma Gamma M C p args A K :
  contracts_to Gamma (motive_tel M) = Some K ->
  derivable Sigma (j_tm Gamma (con M C p args) A) ->
  derivable Sigma (j_tm Gamma (conb M C p)
    (eqT (C[^ point_ K]) (con M C p (point_ K)) p)).
Proof.
  intros point typed.
  apply term_derivation_iff in typed as (premises & row & checked).
  cbn [rule_tm] in row. rewrite point in row. inversion row; subst premises.
  apply Forall_app in checked as (prefix & ordinary).
  apply term_derivation_iff.
  eexists. split.
  - cbn [rule_tm]. rewrite point. reflexivity.
  - apply Forall_app. split; [exact prefix|].
    do 3 (constructor; [exact (Forall_inv ordinary) | apply Forall_inv_tail in ordinary]).
    constructor.
Qed.

Section CommaPoint.
Context (variance : sign) (side : side) (V E a W u y g : tm).
Local Abbreviation J := (comma_sg variance side V E a).
Local Abbreviation U := (gen J 0).
Local Definition index (first : bool) := if first then 1 else 2.
Local Definition Y (first : bool) := if first then V else E.
Local Definition coordinate (first : bool) := if first then u else y.
Local Definition t first := gen J (index first).
Local Definition coordinate_inputs (first : bool) k i :=
  if first then [k; U] else [i; k; gen J 1; U].
Local Abbreviation args := [g; y; u; W].
Local Abbreviation center := (lft J args 0).
Local Definition M := ordinary_motive (eLift J args).
Definition C := ChiCommaEndomorphism.motive variance side V E a W u y g.
Definition p := reflT (mapT W U) center.
Local Definition lifted := lifts J args 4.
Local Definition point_compare := chi_comma_cone_comparison variance side V E a W u y g lifted.
Local Definition point_beta first := cone_beta J args (index first).
Local Definition point_computation := conb M C p.
Definition comma_raw_projection_type (first : bool) h :=
  let target := nth 3 h (v 0) in
  let component := nth (if first then 2 else 1) h (v 0) in
  let part := part_at J args (index first) in
  let inputs := coordinate_inputs first target (nth 2 h (v 0)) in
  let source := thenm W U (Y first) center (t first) in
  let appeared := thenm W U (Y first) target (t first) in
  let drop := drop_ part inputs in
  let computed := span (mH W (Y first)) (carried_ part inputs) appeared (coordinate first) component drop in
  let comparison := chi_comma_cone_comparison variance side V E a W u y g h in
  let projected := PullbackEndpointProjectionPasting.post_path W U (Y first) (t first) center target comparison in
  ChiCommaProjectionReadout.change_type W (Y first) source appeared (coordinate first) projected computed (point_beta first).
Local Lemma comma_raw_projection_at_point first :
  comma_raw_projection_type first lifted = projected_reflexive_point_type W U (Y first) center (t first) (coordinate first) point_compare (point_beta first).
Proof.
  unfold comma_raw_projection_type, projected_reflexive_point_type, ChiCommaProjectionReadout.change_type, point_compare, point_beta.
  unfold lifted, lifts.
  cbn [seq rev app map nth length].
  destruct first; cbn [index Y coordinate t coordinate_inputs point_beta];
    [now rewrite PullbackCommaArrowPaths.lax_comma_first_beta_span
    |now rewrite PullbackCommaArrowPaths.lax_comma_second_beta_span].
Qed.
Definition comma_projection_point first :=
  projected_reflexive_point W U (Y first) center (t first) (coordinate first) point_compare point_computation (point_beta first).

Theorem comma_projection_point_typed first Sigma Gamma h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma a (mapT V E)) -> derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma u (mapT W V)) -> derivable Sigma (j_tm Gamma y (mapT W E)) ->
  derivable Sigma (j_tm Gamma g (arrv variance side W E (thenm W V E u a) y)) ->
  derivable Sigma (j_args Gamma h (comma_morphism_context variance side V E a W u y g)) ->
  derivable Sigma (j_tm Gamma (comma_projection_point first)
    (comma_raw_projection_type first lifted)).
Proof.
  intros registry V_type E_type a_type W_type u_type y_type g_type h_type.
  destruct (lax_comma_generators_typed Sigma Gamma variance side V E a registry V_type E_type a_type)
    as (U_type & t_type & other_type & _).
  destruct (fibration_comma_lift_typed Sigma Gamma variance side V E a W u y g registry
    V_type E_type a_type W_type u_type y_type g_type) as (center_type & beta_type & other_beta_type).
  pose proof (chi_comma_cone_comparison_typed variance side V E a W u y g Sigma Gamma h registry
    V_type E_type a_type W_type u_type y_type g_type h_type) as checked.
  change (derivable Sigma (j_tm Gamma (con M C p h) (eqm W U center (nth 3 h (v 0))))) in checked.
  pose proof checked as checked_row.
  apply term_derivation_iff in checked_row as (premises & row & _).
  destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ row) as (K & point & _).
  pose proof (checked_contraction_computation Sigma Gamma M C p h _ K point checked) as computation.
  assert (point_eq : point_ K = lifted).
  { unfold M in point. cbn [motive_tel contracts_to] in point.
    destruct (subst_ok Gamma args (sg_ctx (entries J))); [|discriminate].
    injection point as <-.
    change (lifts J args (sg_mor J) = lifted).
    assert (width : sg_mor J = 4) by (destruct variance, side; reflexivity).
    now rewrite width. }
  rewrite point_eq in computation.
  assert (type_eq : C[^ lifted] = eqm W U center center).
  { unfold C. rewrite ChiCommaEndomorphism.motive_instance by (destruct variance, side; reflexivity).
    unfold lifted, lifts. cbn [seq rev app map nth]. reflexivity. }
  rewrite type_eq in computation.
  change (derivable Sigma (j_tm Gamma point_computation (eqq W U center center point_compare p))) in computation.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry computation)) as formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as (point_type & _).
  rewrite comma_raw_projection_at_point.
  destruct first.
  - exact (projected_reflexive_point_typed Sigma Gamma W U V center (t true) u point_compare point_computation (point_beta true)
      W_type U_type V_type center_type t_type u_type point_type computation beta_type).
  - exact (projected_reflexive_point_typed Sigma Gamma W U E center (t false) y point_compare point_computation (point_beta false)
      W_type U_type E_type center_type other_type y_type point_type computation other_beta_type).
Qed.

Definition comma_comparison_in_frame := ordinary_contraction_in_frame (eLift J args) C p.
Theorem comma_comparison_in_frame_typed Sigma Gamma h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma (chi_comma_cone_comparison variance side V E a W u y g h)
    (eqm W U center (nth 3 h (v 0)))) ->
  derivable Sigma (j_tm (comma_morphism_context variance side V E a W u y g ++ Gamma)
    comma_comparison_in_frame C).
Proof.
  intros registry checked.
  change (derivable Sigma (j_tm Gamma (con M C p h) (eqm W U center (nth 3 h (v 0))))) in checked.
  pose proof checked as checked_row.
  apply term_derivation_iff in checked_row as (premises & row & checked_premises).
  destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ row) as (K & point & inputs).
  destruct (Logic.proj1 inputs checked_premises) as (contract & formed).
  pose proof (checked_contraction_computation Sigma Gamma M C p h _ K point checked) as computation.
  assert (direction : dir_of J = Last) by (destruct variance, side; reflexivity).
  assert (context : telescope K = comma_morphism_context variance side V E a W u y g).
  { unfold M in point. cbn [motive_tel contracts_to] in point.
    rewrite direction in point.
    destruct (subst_ok Gamma args (sg_ctx (entries J))); [|discriminate].
    injection point as <-.
    unfold comma_morphism_context. reflexivity. }
  rewrite <- context.
  exact (ordinary_contraction_in_frame_typed Sigma Gamma (eLift J args) (telescope K) (point_ K) C p
    registry contract (type_context _ _ _ (Forall_inv formed)) computation).
Qed.

Lemma comma_comparison_in_frame_instance h :
  length h = 4 ->
  comma_comparison_in_frame[! h] = chi_comma_cone_comparison variance side V E a W u y g h.
Proof.
  intro width. unfold comma_comparison_in_frame, chi_comma_cone_comparison, C, p.
  apply instantiate_ordinary_contraction_in_frame.
  rewrite width. destruct variance, side; reflexivity.
Qed.
End CommaPoint.
End ChiCommaProjectionPoint.
