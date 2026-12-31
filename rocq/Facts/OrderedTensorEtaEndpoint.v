(* The tensor η path recovers the chosen binary comparison at an interval endpoint. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivity CylinderEndpointProjection
  CylinderEndpointSpanComputation CylinderEvaluationPostcomposition CylinderPostcomposition DirectedPullbackCylinder OrderedTensorBeta
  OrderedTensorDirectBeta OrderedTensorEta OrderedTensorSources PasteSubstitution PlanarPostcompositionTyping Presupposition
  PullbackConeBaseNaturality PullbackConeComparison RunSound SourceSubstitution StructurePairSubstitution SubstitutionContractions SubstitutionJudgment
  TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition sources := cylinder_inputs.
Local Definition tensor s W := ordered_tensor_source (sources s W).
Local Definition generator s W := ordered_tensor_generator (sources s W).
Local Definition gen_end s W which := CylinderEndpointProjection.evaluate s W I_ (tensor s W) (generator s W) (Iend which).
Local Definition carrier s W X f := carrier_postcompose (sources s W) (tensor s W) X (generator s W) f.
Local Definition planar s W X f := CylinderEndpointProjection.binary_post s W (tensor s W) X (generator s W) f.
Local Definition eval s W X m which := CylinderEndpointProjection.evaluate s W I_ X m (Iend which).
Local Definition eval_eq s W X m n h which := CylinderEndpointProjection.evaluated_equation s W I_ X m n h (Iend which).
Local Definition bundled s W X m := bundle_multimap (sources s W) X m.
Local Definition eta s W X m f h := ordered_tensor_carrier_eta (sources s W) X m f h.
Local Definition carry_to_planar s W X f := carrier_planar_comparison (sources s W) (tensor s W) X (generator s W) f.
Local Definition from_carrier s W X f which :=
  cylinder_endpoint_chain W X (eval s W X (carrier s W X f) which) (eval s W X (planar s W X f) which)
    (thenm W (tensor s W) X (gen_end s W which) f)
    (eval_eq s W X (carrier s W X f) (planar s W X f) (carry_to_planar s W X f) which)
    (cylinder_post_endpoint s W I_ (tensor s W) X (generator s W) f (Iend which)).
Local Definition beta_path s W X m f h which :=
  let P := eval s W X (carrier s W X f) which in
  let Q := thenm W (tensor s W) X (gen_end s W which) f in
  cylinder_endpoint_chain W X Q P (eval s W X m which)
    (reverse_map_equality W X P Q (from_carrier s W X f which)) (eval_eq s W X (carrier s W X f) m h which).
Local Definition selected s W X m := lft (ordered_tensor_signature (sources s W)) [m; X] 1.
Local Definition natural_type s W X m f h which :=
  let u := thenm W (tensor s W) X (gen_end s W which) (bundled s W X m) in
  let v' := thenm W (tensor s W) X (gen_end s W which) f in
  let endpoint := eval s W X m which in
  eqq W X u endpoint
    (cylinder_endpoint_chain W X u v' endpoint
      (wh W (tensor s W) X (gen_end s W which) (bundled s W X m) f (eta s W X m f h)) (beta_path s W X m f h which))
    (beta_path s W X m (bundled s W X m) (selected s W X m) which).
Local Definition refl_eta s W X m := reflT (mapT (tensor s W) X) (bundled s W X m).
Local Definition eta_computation s W X m :=
  conb (ordinary_motive (eLift (ordered_tensor_signature (sources s W)) [m; X]))
    (eqT (maps [wk 2 (tensor s W)] (wk 2 X)) (wk 2 (bundled s W X m)) (v 1)) (refl_eta s W X m).
Local Definition wh_equation W T X g a b u v' same := term (pre W g (Cel (view (eqq T X a b u v')) same)).
Local Definition wh_refl_parameters := [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2)].
Local Definition wh_refl_type W T X g a :=
  let u := thenm W T X g a in
  eqq W X u u (wh W T X g a a (reflT (mapT T X) a)) (reflT (mapT W X) u).
Local Definition wh_refl W T X g a :=
  gencoh wh_refl_parameters (wh_refl_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W; T; X; g; a].
Local Definition at_point s W X m which :=
  let g := gen_end s W which in let V := tensor s W in let f := bundled s W X m in let h := selected s W X m in
  let u := thenm W V X g f in let qa := eta s W X m f h in let r := refl_eta s W X m in
  let e0 := wh W V X g f f qa in let e1 := wh W V X g f f r in let e2 := reflT (mapT W X) u in
  let beta := beta_path s W X m f h which in
  let same := PullbackConeComparison.square_chain W X u u e0 e1 e2
    (wh_equation W V X g f f qa r (eta_computation s W X m)) (wh_refl W V X g f) in
  PullbackConeBaseNaturality.chain_unit W X u (eval s W X m which) e0 beta same.
Local Definition parameters s := [star; star; maps (sources s (v 0)) (v 1)].
Local Definition W := v 2.
Local Definition X := v 1.
Local Definition m := v 0.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition motive s W X m which := natural_type s (wk 2 W) (wk 2 X) (wk 2 m) (v 1) (v 0) which.
Local Definition prove_naturality s W X m f h which :=
  con (ordinary_motive (eLift (ordered_tensor_signature (sources s W)) [m; X]))
    (motive s W X m which) (at_point s W X m which) [h; f].
Local Definition frame s := OrderedTensorEta.bundle_frame (sources s W) X m ++ tel_ctx (parameters s).
Local Definition template s which := prove_naturality s (wk 2 W) (wk 2 X) (wk 2 m) (v 1) (v 0) which.
Local Definition template_type s which := natural_type s (wk 2 W) (wk 2 X) (wk 2 m) (v 1) (v 0) which.
Local Lemma frame_typed s : derivable [] (j_ctx (frame s)).
Proof. destruct s; apply (run_sound [] 130 [] _ empty_context); vm_compute; reflexivity. Qed.
Local Lemma template_typed s which : derivable [] (j_tm (frame s) (template s which) (template_type s which)).
Proof.
  pose proof (frame_typed s) as context.
  destruct s, which; apply (run_sound [] 195 _ _ context); vm_compute; reflexivity.
Qed.

Local Lemma shifted_sources_substitution f n ss :
  map (sub (up_sub n f)) (map (wk n) ss) = map (wk n) (map (sub f) ss).
Proof. rewrite !map_map. apply map_ext. apply sub_wk_ambient. Qed.

Local Lemma equality_span_substitution f ss X0 a b c p q :
  sub f (equality_span_map ss X0 a b c p q) =
  equality_span_map (map (sub f) ss) (sub f X0) (sub f a) (sub f b) (sub f c) (sub f p) (sub f q).
Proof.
  unfold equality_span_map. cbv zeta. rewrite SubstitutionContractions.substitute_con_syntax, subst_eqT,
    subst_wk_ty, sub_wk_ambient.
  change (sub_motive f (ordinary_motive (path_from (maps ss X0) a))) with
    (ordinary_motive (sub_tel f (path_from (maps ss X0) a))).
  rewrite path_from_substitution. reflexivity.
Qed.

Local Lemma carrier_planar_substitution f ss U X0 m0 h :
  sub f (carrier_planar_comparison ss U X0 m0 h) =
  carrier_planar_comparison (map (sub f) ss) (sub f U) (sub f X0) (sub f m0) (sub f h).
Proof.
  unfold carrier_planar_comparison. cbv zeta.
  rewrite SubstitutionContractions.substitute_con_syntax.
  unfold OrderedTensorDirectBeta.comparison_motive. cbv zeta.
  change (up_sub (tel_size (motive_tel (ordinary_motive (eMor (Sg First [Syntax.carrier]) [U]))))) with (up_sub 2).
  rewrite !subst_eqT, OrderedTensorDirectBeta.carrier_after_substitution, OrderedTensorDirectBeta.planar_after_substitution.
  rewrite !shifted_sources_substitution, !sub_wk_ambient.
  rewrite !equality_span_substitution, !OrderedTensorDirectBeta.carrier_after_substitution, !OrderedTensorDirectBeta.planar_after_substitution.
  rewrite !subst_reflT, OrderedTensorDirectBeta.carrier_after_substitution.
  rewrite !subst_identity, SubstitutionContractions.substitute_conb_syntax.
  change (up_sub (tel_size (motive_tel (ordinary_motive (eMor (Sg First [Syntax.carrier]) [U]))))) with (up_sub 2).
  unfold planar_postcomposition_right_unit. cbv zeta.
  change (sub_ty (up_sub 2 f) (maps (map (wk 2) ss) (v 1))) with
    (maps (map (sub (up_sub 2 f)) (map (wk 2) ss)) (v 1)).
  rewrite shifted_sources_substitution, length_map, !rev_app_distr, <- map_rev.
  cbn [sub_motive sub_tel sub_args map sub]. reflexivity.
Qed.

Local Lemma sources_substitution f s W0 : map (sub f) (sources s W0) = sources s (sub f W0).
Proof. now destruct s. Qed.

Local Lemma tensor_substitution f s W0 : sub f (tensor s W0) = tensor s (sub f W0).
Proof.
  unfold tensor, ordered_tensor_source.
  change (gen (sub_sg f (ordered_tensor_signature (sources s W0))) 0 =
    gen (ordered_tensor_signature (sources s (sub f W0))) 0).
  now rewrite ordered_tensor_signature_substitution, sources_substitution.
Qed.

Local Lemma generator_substitution f s W0 : sub f (generator s W0) = generator s (sub f W0).
Proof.
  unfold generator, ordered_tensor_generator.
  change (gen (sub_sg f (ordered_tensor_signature (sources s W0))) 1 =
    gen (ordered_tensor_signature (sources s (sub f W0))) 1).
  now rewrite ordered_tensor_signature_substitution, sources_substitution.
Qed.

Local Lemma bundled_substitution f s W0 X0 m0 : sub f (bundled s W0 X0 m0) = bundled s (sub f W0) (sub f X0) (sub f m0).
Proof.
  unfold bundled, bundle_multimap.
  change (lft (sub_sg f (ordered_tensor_signature (sources s W0))) [sub f m0; sub f X0] 0 =
    lft (ordered_tensor_signature (sources s (sub f W0))) [sub f m0; sub f X0] 0).
  now rewrite ordered_tensor_signature_substitution, sources_substitution.
Qed.

Local Lemma selected_substitution f s W0 X0 m0 : sub f (selected s W0 X0 m0) = selected s (sub f W0) (sub f X0) (sub f m0).
Proof.
  unfold selected.
  change (lft (sub_sg f (ordered_tensor_signature (sources s W0))) [sub f m0; sub f X0] 1 =
    lft (ordered_tensor_signature (sources s (sub f W0))) [sub f m0; sub f X0] 1).
  now rewrite ordered_tensor_signature_substitution, sources_substitution.
Qed.

Local Lemma eta_substitution f s W0 X0 m0 g h :
  sub f (eta s W0 X0 m0 g h) = eta s (sub f W0) (sub f X0) (sub f m0) (sub f g) (sub f h).
Proof.
  unfold eta, ordered_tensor_carrier_eta. cbv zeta.
  rewrite SubstitutionContractions.substitute_con_syntax.
  change (up_sub (tel_size (motive_tel (ordinary_motive (eLift (ordered_tensor_signature (sources s W0)) [m0; X0]))))) with (up_sub 2).
  change (sub_motive f (ordinary_motive (eLift (ordered_tensor_signature (sources s W0)) [m0; X0]))) with
    (ordinary_motive (eLift (sub_sg f (ordered_tensor_signature (sources s W0))) [sub f m0; sub f X0])).
  rewrite ordered_tensor_signature_substitution, sources_substitution.
  rewrite subst_eqT, subst_reflT.
  change (sub_ty (up_sub 2 f) (maps [wk 2 (ordered_tensor_source (sources s W0))] (wk 2 X0))) with
    (maps [sub (up_sub 2 f) (wk 2 (ordered_tensor_source (sources s W0)))] (sub (up_sub 2 f) (wk 2 X0))).
  rewrite !sub_wk_ambient.
  change (ordered_tensor_source (sources s W0)) with (tensor s W0).
  change (bundle_multimap (sources s W0) X0 m0) with (bundled s W0 X0 m0).
  change (sub_ty f (maps [tensor s W0] X0)) with (maps [sub f (tensor s W0)] (sub f X0)).
  rewrite !bundled_substitution, !tensor_substitution. reflexivity.
Qed.

Local Lemma binary_post_substitution f s W0 U X0 m0 g :
  sub f (CylinderEndpointProjection.binary_post s W0 U X0 m0 g) =
  CylinderEndpointProjection.binary_post s (sub f W0) (sub f U) (sub f X0) (sub f m0) (sub f g).
Proof. now destruct s. Qed.

Local Lemma post_endpoint_substitution f s W0 U X0 m0 g which :
  sub f (cylinder_post_endpoint s W0 I_ U X0 m0 g (Iend which)) =
  cylinder_post_endpoint s (sub f W0) I_ (sub f U) (sub f X0) (sub f m0) (sub f g) (Iend which).
Proof. now destruct s, which. Qed.

Local Lemma beta_path_substitution f s W0 X0 m0 g h which :
  sub f (beta_path s W0 X0 m0 g h which) = beta_path s (sub f W0) (sub f X0) (sub f m0) (sub f g) (sub f h) which.
Proof.
  unfold beta_path, from_carrier, cylinder_endpoint_chain. cbv zeta.
  rewrite !subst_glue, !subst_mH. cbn [sub_args map fst snd].
  unfold gen_end, eval, eval_eq.
  rewrite !reverse_map_equality_substitution, !subst_glue, !subst_mH.
  cbn [sub_args map fst snd].
  rewrite !subst_thenm, !CylinderEndpointSpanComputation.endpoint_substitution,
    !CylinderEndpointSpanComputation.equation_substitution.
  unfold carrier, carry_to_planar, planar.
  rewrite !OrderedTensorDirectBeta.carrier_after_substitution, !carrier_planar_substitution,
    !binary_post_substitution, !post_endpoint_substitution.
  rewrite !sources_substitution, !generator_substitution, !tensor_substitution.
  destruct which; reflexivity.
Qed.

Local Lemma natural_type_substitution f s W0 X0 m0 g h which :
  sub_ty f (natural_type s W0 X0 m0 g h which) = natural_type s (sub f W0) (sub f X0) (sub f m0) (sub f g) (sub f h) which.
Proof.
  unfold natural_type, cylinder_endpoint_chain. cbv zeta.
  rewrite subst_eqq, subst_glue, subst_mH. cbn [sub_args map fst snd].
  rewrite subst_wh, eta_substitution, !beta_path_substitution, selected_substitution, !subst_thenm, !bundled_substitution.
  unfold gen_end, eval. rewrite !CylinderEndpointSpanComputation.endpoint_substitution, !tensor_substitution, !generator_substitution.
  destruct which; reflexivity.
Qed.

Definition tensor_eta_endpoint_computation s W0 X0 m0 g h which :=
  (template s which)[! [h; g; m0; X0; W0]].

Theorem tensor_eta_endpoint_computation_typed Sigma Gamma s W0 X0 m0 g h which :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W0 star) -> derivable Sigma (j_tm Gamma X0 star) ->
  derivable Sigma (j_tm Gamma m0 (maps (sources s W0) X0)) ->
  derivable Sigma (j_tm Gamma g (mapT (tensor s W0) X0)) ->
  derivable Sigma (j_tm Gamma h (eqT (maps (sources s W0) X0) (carrier s W0 X0 g) m0)) ->
  derivable Sigma (j_tm Gamma (tensor_eta_endpoint_computation s W0 X0 m0 g h which) (natural_type s W0 X0 m0 g h which)).
Proof.
  intros registry W_type X_type m_type g_type h_type.
  pose proof (derivable_registry_extension [] Sigma _ (template_typed s which)) as checked.
  assert (actual : derivable Sigma (j_sub Gamma [h; g; m0; X0; W0] (frame s))).
  { apply substitution_iff. split; [exact (@term_context _ _ _ _ checked)|].
    unfold frame. rewrite OrderedTensorEta.bundle_frame_shape.
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ actual checked) as result.
  unfold template_type in result. rewrite natural_type_substitution in result. exact result.
Qed.
