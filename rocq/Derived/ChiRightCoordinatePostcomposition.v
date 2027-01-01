(* Natural maps of a right cone commute with posting its first coordinate. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound CompleteSubstitution InverseResidualSubstitution ContractionReflexivityTyping ConeSubstitution CylinderEvaluationPostcomposition EndpointPathNormalForms FibrationSubstitution JudgmentPresentations LiftArrowTransformEquations LiftRenaming PasteSubstitution PlacesAmbientSyntax ProductProjectionTyping
  OrderedTensorEtaEndpoint PullbackConeBaseNaturality PullbackConeComparison PullbackEndpointProjectionPasting Presupposition RenamingSound ResidualFormation ResultTypeFormation RuleWidths RunSound SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiForwardNaturality ChiRightConeTyping ChiRightConeTopChange ChiRightCoordinate ChiRightRestrictionTotalCoordinate ChiRightRestrictionNaturality ChiRightRestrictionPoint ChiPostMapTriple
  LastCarrierUnits LastMapNaturality LastRelativeEquationAction LastRelativeMapEquations LastRelativeMapNaturality.
Import ListNotations.
Local Abbreviation v := var.

Local Definition reassociate W U V T k q h :=
  reverse_map_equality W T (thenm W V T (thenm W U V k q) h) (thenm W U T k (thenm U V T q h))
    (assoc3 W U V T k q h).
Definition post_chi_coordinate W U V T k q h t beta :=
  cylinder_endpoint_chain W T (thenm W U T k (thenm U V T q h)) (thenm W V T (thenm W U V k q) h)
    (thenm W V T t h) (reassociate W U V T k q h)
    (PullbackEndpointProjectionPasting.post_path W V T h (thenm W U V k q) t beta).

Local Definition base_relative_equation W U V T k q h t beta beta_h :=
  relative_map_equation_naturality_type W U V T k h t q (thenm W V T t h) (thenm U V T q h)
    (reflT (mapT W T) (thenm W V T t h)) (reflT (mapT U T) (thenm U V T q h)) beta beta_h.

Local Definition extracting_type W U V T k q h t beta beta_h :=
  eqq W T (thenm W U T k (thenm U V T q h)) (thenm W V T t h) beta_h
    (post_chi_coordinate W U V T k q h t beta).
Local Definition extraction_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 7);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)))
     (thenm (v 0) (v 2) (v 3) (v 7) (v 6));
   base_relative_equation (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)].
Local Definition compare_type W T a b c alpha beta gamma :=
  eqq W T a c beta (cylinder_endpoint_chain W T a b c alpha gamma).
Local Definition result_type W T a b c alpha beta gamma :=
  eqq W T b c gamma (cylinder_endpoint_chain W T b a c (reverse_map_equality W T a b alpha) beta).
Local Definition cancellation_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 4); eqm (v 0) (v 1) (v 3) (v 4);
   compare_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)].
Local Definition collapse_type W T a b c alpha gamma mid :=
  eqq W T a c (three_endpoint_paths W T c b b a gamma mid alpha) (cylinder_endpoint_chain W T a b c alpha gamma).
Local Definition collapse_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 3) (v 3); eqq (v 0) (v 1) (v 3) (v 3) (v 7) (reflT (mapT (v 0) (v 1)) (v 3))].

Local Definition collapse W T a b c alpha gamma mid same :=
  gencoh collapse_parameters (collapse_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; T; a; b; c; alpha; gamma; mid; same].
Local Definition cancel W T a b c alpha beta gamma compared :=
  gencoh cancellation_parameters (result_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7))
    [W; T; a; b; c; alpha; beta; gamma; compared].
Local Definition append_identity_path W T a b e :=
  gencoh [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3)]
    (eqq (v 0) (v 1) (v 2) (v 3) (v 4)
      (cylinder_endpoint_chain (v 0) (v 1) (v 2) (v 3) (v 3) (v 4) (reflT (mapT (v 0) (v 1)) (v 3))))
    [W; T; a; b; e].

Local Definition extract_template W U V T k q h t beta beta_h compared :=
  let a := thenm W V T (thenm W U V k q) h in
  let b := thenm W U T k (thenm U V T q h) in
  let c := thenm W V T t h in
  let alpha := assoc3 W U V T k q h in
  let posted := PullbackEndpointProjectionPasting.post_path W V T h (thenm W U V k q) t beta in
  let middle := wh W U T k (thenm U V T q h) (thenm U V T q h) (reflT (mapT U T) (thenm U V T q h)) in
  let relative_left := cylinder_endpoint_chain W T a c c posted (reflT (mapT W T) c) in
  let relative_right := three_endpoint_paths W T c b b a beta_h middle alpha in
  let normalized := cylinder_endpoint_chain W T a b c alpha beta_h in
  let first := PullbackConeComparison.square_chain W T a c posted relative_left relative_right
    (append_identity_path W T a c posted) compared in
  let last := PullbackConeComparison.square_chain W T a c posted relative_right normalized first
    (collapse W T a b c alpha beta_h middle (OrderedTensorEtaEndpoint.wh_refl W U T k (thenm U V T q h))) in
  cancel W T a b c alpha posted beta_h last.

Local Definition extract W U V T k q h t beta beta_h compared :=
  (extract_template (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))[!
    [compared; beta_h; beta; t; h; q; k; T; V; U; W]].
Local Lemma extraction_context : derivable [] (j_ctx (tel_ctx extraction_parameters)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma extract_template_typed : derivable [] (j_tm (tel_ctx extraction_parameters)
  (extract_template (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
  (extracting_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1))).
Proof. apply (run_at_sound [] 64 64 _ _ extraction_context). vm_compute. reflexivity. Qed.

Local Lemma extract_typed Sigma Gamma W U V T k q h t beta beta_h compared :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma k (mapT W U)) -> derivable Sigma (j_tm Gamma q (mapT U V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma beta (eqm W V (thenm W U V k q) t)) ->
  derivable Sigma (j_tm Gamma beta_h (eqm W T (thenm W U T k (thenm U V T q h)) (thenm W V T t h))) ->
  derivable Sigma (j_tm Gamma compared (base_relative_equation W U V T k q h t beta beta_h)) ->
  derivable Sigma (j_tm Gamma (extract W U V T k q h t beta beta_h compared) (extracting_type W U V T k q h t beta beta_h)).
Proof.
  intros registry W_type U_type V_type T_type k_type q_type h_type t_type beta_type beta_h_type equation.
  set (args := [compared; beta_h; beta; t; h; q; k; T; V; U; W]).
  assert (substitution : derivable Sigma (j_sub Gamma args (tel_ctx extraction_parameters))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ extraction_context)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  exact (substitute_complete_term Sigma registry
    _ _ _ _ _ substitution (derivable_registry_extension [] Sigma _ extract_template_typed)).
Qed.

Section Comparison.
Context (variance : sign) (side : side) (E X p V u u' a W T h t z m k r : tm) (first : bool).
Local Abbreviation base := (if first then V else E).
Local Abbreviation target := (if first then t else z).
Local Abbreviation coordinate_var := (var (if first then 4 else 3)).
Local Definition Q := Rsg variance side E X p V u u' a.
Local Definition args := [r; k; m; z; t; W].
Local Definition q := gen Q (if first then 1 else 2).
Local Definition lift := lft Q args 0.
Local Definition image beta := post_chi_coordinate W (gen Q 0) base T lift q h target beta.
Local Definition coordinate := thenm (v 5) (wk 6 base) (wk 6 T) coordinate_var (wk 6 h).
Local Definition N := natural_last_map Q args (gens Q) (lifts Q args 6) base coordinate_var.
Local Definition M := natural_last_map Q args (gens Q) (lifts Q args 6) T coordinate.

Local Definition t_h := thenm W base T target h.
Local Definition computed_coordinate :=
  reflT (mapT (v 5) (wk 6 T)) coordinate.
Local Definition relative_witness :=
  natural_last_map_equation Q args base T h coordinate_var coordinate computed_coordinate (gens Q) (lifts Q args 6).
Definition chi_right_projection_postcomposition :=
  extract W (gen Q 0) base T lift q h target N M relative_witness.
Definition chi_right_projection_postcomposition_type :=
  eqq W T (thenm W (gen Q 0) T lift (thenm (gen Q 0) base T q h)) t_h M (image N).
End Comparison.
Section Checked.
Context (variance : sign) (side : side) (E X p V u u' a W T h t z m k r : tm) (first : bool).
Local Abbreviation base := (if first then V else E).
Local Abbreviation target := (if first then t else z).
Local Abbreviation coordinate_var := (var (if first then 4 else 3)).
Local Abbreviation Q := (Rsg variance side E X p V u u' a).
Local Abbreviation args := [r; k; m; z; t; W].
Local Abbreviation coordinate := (ChiRightCoordinatePostcomposition.coordinate E V T h first).
Local Abbreviation frame := (sg_ctx (entries Q)).
Local Abbreviation G := (computed_coordinate E V T h first).
Local Abbreviation lift := (lft Q args 0).

Local Lemma coordinate_instance carrier f k' m' z' r' :
  coordinate[! [r'; k'; m'; z'; f; carrier]] = thenm carrier base T (if first then f else z') h.
Proof.
  unfold coordinate. rewrite subst_thenm.
  change 6 with (length [r'; k'; m'; z'; f; carrier]) at 1 2 3.
  rewrite !SourceSubstitution.subst_args_cancel_wk. now destruct first.
Qed.

Local Lemma equation_instance carrier f k' m' z' r' :
  G[! [r'; k'; m'; z'; f; carrier]] = reflT (mapT carrier T) (thenm carrier base T (if first then f else z') h).
Proof.
  unfold computed_coordinate, mapT. rewrite subst_reflT, InverseResidualSubstitution.subst_maps, coordinate_instance.
  change 6 with (length [r'; k'; m'; z'; f; carrier]).
  now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

Theorem chi_right_projection_postcomposition_typed Sigma Gamma :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last (entries Q) ->
  derivable Sigma (j_tm Gamma base star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma h (mapT base T)) ->
  derivable Sigma (j_args Gamma args frame) ->
  derivable Sigma (j_tm Gamma (chi_right_projection_postcomposition variance side E X p V u u' a W T h t z m k r first)
    (chi_right_projection_postcomposition_type variance side E X p V u u' a W T h t z m k r first)).
Proof.
  intros registry signed V_type T_type h_type fields.
  destruct (read_right_cone Sigma Gamma variance side E X p V u u' a W t z m k r fields)
    as (left_fields & _ & _).
  destruct (read_left_cone Sigma Gamma variance side E V u W t z m left_fields) as (W_type & t_t & z_t & _).
  assert (t_type : derivable Sigma (j_tm Gamma target (mapT W base))) by (destruct first; assumption).
  pose proof (Logic.proj1 (signature_over_iff Sigma Gamma Last (entries Q)) signed) as formed.
  pose proof (Forall_inv (Forall_inv_tail formed)) as ctx.
  assert (source_coordinate : derivable Sigma (j_tm (frame ++ Gamma) coordinate_var (mapT (v 5) (wk 6 base)))).
  { destruct first.
    - apply (ChiRightCoordinate.coordinate_frame_typed variance side E X p V u u' a). exact ctx.
    - apply (ChiRightRestrictionTotalCoordinate.total_frame_typed variance side E X p V u u' a). exact ctx. }
  destruct (ChiRightRestrictionNaturality.right_cone_widths variance side E X p V u u' a) as (width & mor_width).
  assert (frame_width : length frame = 6) by (rewrite sg_ctx_length; exact width).
  pose proof (weaken_typed_term_aligned Sigma Gamma frame base star registry ctx V_type) as V_frame.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame T star registry ctx T_type) as T_frame.
  pose proof (weaken_typed_term_aligned Sigma Gamma frame h (mapT base T) registry ctx h_type) as h_frame.
  replace (length frame) with 6 in V_frame, T_frame, h_frame by exact (eq_sym frame_width).
  pose proof (variable_derivable Sigma (frame ++ Gamma) 5 star ctx eq_refl) as W_frame.
  pose proof (thenm_typed Sigma (frame ++ Gamma) (v 5) (wk 6 base) (wk 6 T) coordinate_var (wk 6 h)
    W_frame V_frame T_frame source_coordinate h_frame) as target_coordinate.
  fold coordinate in target_coordinate.
  pose proof (unary_map_refl_typed Sigma (frame ++ Gamma) (v 5) (wk 6 T) coordinate
    W_frame T_frame target_coordinate) as equation.
  set (later := firstn 5 (entries Q)).
  destruct (right_cone_carrier_shape variance side E X p V u u' a) as (shape & count).
  fold later in shape, count.
  pose proof (last_relative_map_equation_naturality_typed later Sigma Gamma args base T h coordinate_var coordinate G registry) as naturality.
  cbv zeta in naturality. rewrite shape, width, mor_width in naturality.
  pose proof (thenm_typed Sigma Gamma W base T target h W_type V_type T_type t_type h_type) as projected_t.
  assert (source : derivable Sigma (j_tm Gamma (coordinate[! args]) (mapT W T))) by now rewrite coordinate_instance.
  assert (chosen_source : derivable Sigma (j_tm Gamma coordinate_var[! args] (mapT W base)))
    by (destruct first; exact t_type).
  pose proof (naturality (right_cone_operations variance side E X p V u u' a) signed fields V_type T_type h_type chosen_source
    source source_coordinate target_coordinate equation) as comparison.
  assert (generators : gens Q = [gen Q 5; gen Q 4; gen Q 3; gen Q 2; gen Q 1; gen Q 0])
    by (unfold gens; now rewrite width).
  assert (k_at_source : coordinate_var[! args] = target) by (destruct first; reflexivity).
  assert (k_at_target : coordinate_var[! gens Q] = gen Q (if first then 1 else 2)) by (rewrite generators; destruct first; reflexivity).
  assert (coordinate_at_target : coordinate[! gens Q] = thenm (gen Q 0) base T (gen Q (if first then 1 else 2)) h)
    by (rewrite generators, coordinate_instance; now destruct first).
  assert (equation_at_target : G[! gens Q] =
      reflT (mapT (gen Q 0) T) (thenm (gen Q 0) base T (gen Q (if first then 1 else 2)) h))
    by (rewrite generators, equation_instance; now destruct first).
  rewrite k_at_source, k_at_target, coordinate_instance, coordinate_at_target, equation_instance, equation_at_target in comparison.
  pose proof (generated_structure_typed Sigma Gamma Last (entries Q) signed) as all_args.
  change (derivable Sigma (j_args Gamma (gens Q) frame)) in all_args.
  rewrite generators in all_args.
  destruct (read_right_cone Sigma Gamma variance side E X p V u u' a
    (gen Q 0) (gen Q 1) (gen Q 2) (gen Q 3) (gen Q 4) (gen Q 5) all_args) as (left_args & _).
  destruct (read_left_cone Sigma Gamma variance side E V u (gen Q 0) (gen Q 1) (gen Q 2) (gen Q 3) left_args)
    as (_ & q1t & q2t & _).
  assert (q_type : derivable Sigma (j_tm Gamma (gen Q (if first then 1 else 2)) (mapT (gen Q 0) base)))
    by (destruct first; assumption).
  assert (beta : derivable Sigma (j_tm Gamma
    (natural_last_map Q args (gens Q) (lifts Q args 6) base coordinate_var)
    (eqm W base (thenm W (gen Q 0) base lift (gen Q (if first then 1 else 2))) target))).
  { destruct first.
    - exact (right_coordinate_beta_typed variance side E X p V u u' a Sigma Gamma W t z m k r
        registry V_type signed fields).
    - exact (right_total_beta_typed variance side E X p V u u' a Sigma Gamma W t z m k r
        registry V_type signed fields). }
  assert (carrier_signed : signature_over Sigma Gamma Last (entries (Sg Last (later ++ [carrier])))) by now rewrite shape.
  assert (carrier_args : derivable Sigma (j_args Gamma args (sg_ctx (entries (Sg Last (later ++ [carrier]))))))
    by now rewrite shape.
  pose proof (LastCarrierUnits.last_first_carrier_lift_typed later Sigma Gamma args carrier_signed carrier_args) as lift_type.
  rewrite shape, count in lift_type.
  destruct (Logic.proj1 (maps_formation_iff Sigma Gamma [W] (gen Q 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry lift_type))) as (_ & Q_type & _).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry comparison)) as compared_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ compared_formed) as (_ & _ & right_route & _).
  destruct (ChiPostMapTriple.triple_inputs Sigma Gamma false W T _ _ _ _ _ _ _ right_route)
    as (_ & _ & _ & _ & _ & _ & beta_h).
  exact (extract_typed Sigma Gamma W (gen Q 0) base T lift (gen Q (if first then 1 else 2)) h target _ _ _
    registry W_type Q_type V_type T_type lift_type q_type h_type t_type beta beta_h comparison).
Qed.
End Checked.


Section FirstCoordinate.
Context (variance : sign) (side : side) (E X p V u u' a W T h t z m k r : tm).

Definition chi_right_coordinate_postcomposition :=
  chi_right_projection_postcomposition variance side E X p V u u' a W T h t z m k r true.

Definition chi_right_coordinate_postcomposition_type :=
  chi_right_projection_postcomposition_type variance side E X p V u u' a W T h t z m k r true.

Theorem chi_right_coordinate_postcomposition_typed Sigma Gamma :
  definitions_ok Sigma ->
  signature_over Sigma Gamma Last (entries (Rsg variance side E X p V u u' a)) ->
  derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_args Gamma [r;k;m;z;t;W] (sg_ctx (entries (Rsg variance side E X p V u u' a)))) ->
  derivable Sigma (j_tm Gamma chi_right_coordinate_postcomposition chi_right_coordinate_postcomposition_type).
Proof.
  exact (chi_right_projection_postcomposition_typed variance side E X p V u u' a W T h t z m k r true Sigma Gamma).
Qed.

End FirstCoordinate.
