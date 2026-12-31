(* Identifying the endpoint of a bundled postcomposition β with the usual unary β. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BundledPostBetaEndpoint BundledProjectionEndpointCancellation ArrowIntervalFormation BundledCylinderPullback CanonicalCylinderEndpointCancellation CoherenceSound ContractionReflexivityTyping CylinderEndpointPostcompositionCoherences
  CylinderEndpointProjection CylinderEvaluationPostcomposition CylinderPostcomposition OrderedTensorBeta OrderedTensorDirectBeta OrderedTensorEta
  OrderedTensorSources PullbackLiftCylinderLegs Presupposition ResultTypeFormation RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := cylinder_endpoint_chain.
Local Definition reverse := reverse_map_equality.
Local Definition span := unary_map_span.
Local Definition post_eq := CylinderEndpointPostcompositionCoherences.post_eq.
Local Definition lift W E X p a := thenm W E X a p.

Local Definition post_beta_type W E X p a b c d h :=
  let A := lift W E X p a in let B := lift W E X p b in let C := lift W E X p c in
  eqq W X B C (post_eq W E X b c (chain W E b a c (reverse W E a b d) h) p)
    (chain W X B A C (reverse W X A B (post_eq W E X a b d p)) (post_eq W E X a c h p)).
Local Definition post_beta_parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 4) (v 6)].
Local Definition post_beta W E X p a b c d h :=
  gencoh post_beta_parameters (post_beta_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; E; X; p; a; b; c; d; h].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Ltac check_pasting Sigma Gamma D C args W_type :=
  let formed := fresh "formed" in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension; apply (run_sound [] 90 [] _ empty_context);
      vm_compute; reflexivity);
  let current := lazymatch goal with |- ?current => current end in
  replace current with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 85); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Lemma post_beta_typed Sigma Gamma W E X p a b c d h :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma a (mapT W E)) -> derivable Sigma (j_tm Gamma b (mapT W E)) ->
  derivable Sigma (j_tm Gamma c (mapT W E)) ->
  derivable Sigma (j_tm Gamma d (eqm W E a b)) -> derivable Sigma (j_tm Gamma h (eqm W E a c)) ->
  derivable Sigma (j_tm Gamma (post_beta W E X p a b c d h) (post_beta_type W E X p a b c d h)).
Proof.
  intros W_type E_type X_type p_type a_type b_type c_type d_type h_type.
  set (D := tel_ctx post_beta_parameters).
  set (C := post_beta_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h; d; c; b; a; p; X; E; W]).
  check_pasting Sigma Gamma D C args W_type.
Qed.

Local Definition assoc_word := BundledProjectionEndpointCancellation.assoc_word.
Local Definition post_word W X a A C c d_a posted d_c :=
  chain W X a C c (chain W X a A C d_a posted) (reverse W X c C d_c).
Local Definition cancellation_type W X b c G H C d_b d_c associator postevaluated beta :=
  eqq W X H c (chain W X H b c (reverse W X b H d_b) beta)
    (chain W X H C c (chain W X H G C (reverse W X G H associator) postevaluated) (reverse W X c C d_c)).
Local Definition cancellation_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 6) (v 5); eqm (v 0) (v 1) (v 3) (v 8); eqm (v 0) (v 1) (v 7) (v 8);
   eqm (v 0) (v 1) (v 4) (v 8); eqm (v 0) (v 1) (v 2) (v 6); eqm (v 0) (v 1) (v 2) (v 7); eqm (v 0) (v 1) (v 6) (v 7);
   eqq (v 0) (v 1) (v 2) (v 6) (v 16)
     (assoc_word (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 9) (v 10) (v 11) (v 12));
   eqq (v 0) (v 1) (v 2) (v 7) (v 17) (post_word (v 0) (v 1) (v 2) (v 3) (v 8) (v 7) (v 9) (v 13) (v 14));
   eqq (v 0) (v 1) (v 4) (v 8) (v 15)
     (chain (v 0) (v 1) (v 4) (v 3) (v 8) (reverse (v 0) (v 1) (v 3) (v 4) (v 10)) (v 13));
   eqq (v 0) (v 1) (v 6) (v 7) (v 18) (span (v 0) (v 1) (v 2) (v 6) (v 7) (v 16) (v 17))].
Local Definition cancellation W X a A G H b c C d_a d_corr associator d_b posted d_c postevaluated b_assoc b_post beta same_assoc same_post same_poste same_beta :=
  gencoh cancellation_parameters (cancellation_type (v 0) (v 1) (v 6) (v 7) (v 4) (v 5) (v 8)
    (v 12) (v 14) (v 11) (v 15) (v 18))
    [W; X; a; A; G; H; b; c; C; d_a; d_corr; associator; d_b; posted; d_c; postevaluated; b_assoc; b_post; beta;
     same_assoc; same_post; same_poste; same_beta].

Local Lemma cancellation_typed Sigma Gamma W X a A G H b c C d_a d_corr associator d_b posted d_c postevaluated b_assoc b_post beta
    same_assoc same_post same_poste same_beta :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma A (mapT W X)) ->
  derivable Sigma (j_tm Gamma G (mapT W X)) -> derivable Sigma (j_tm Gamma H (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) -> derivable Sigma (j_tm Gamma c (mapT W X)) ->
  derivable Sigma (j_tm Gamma C (mapT W X)) ->
  derivable Sigma (j_tm Gamma d_a (eqm W X a A)) -> derivable Sigma (j_tm Gamma d_corr (eqm W X A G)) ->
  derivable Sigma (j_tm Gamma associator (eqm W X G H)) -> derivable Sigma (j_tm Gamma d_b (eqm W X b H)) ->
  derivable Sigma (j_tm Gamma posted (eqm W X A C)) -> derivable Sigma (j_tm Gamma d_c (eqm W X c C)) ->
  derivable Sigma (j_tm Gamma postevaluated (eqm W X G C)) ->
  derivable Sigma (j_tm Gamma b_assoc (eqm W X a b)) -> derivable Sigma (j_tm Gamma b_post (eqm W X a c)) ->
  derivable Sigma (j_tm Gamma beta (eqm W X b c)) ->
  derivable Sigma (j_tm Gamma same_assoc (eqq W X a b b_assoc (assoc_word W X a A G H b d_a d_corr associator d_b))) ->
  derivable Sigma (j_tm Gamma same_post (eqq W X a c b_post (post_word W X a A C c d_a posted d_c))) ->
  derivable Sigma (j_tm Gamma same_poste (eqq W X G C postevaluated (chain W X G A C (reverse W X A G d_corr) posted))) ->
  derivable Sigma (j_tm Gamma same_beta (eqq W X b c beta (span W X a b c b_assoc b_post))) ->
  derivable Sigma (j_tm Gamma (cancellation W X a A G H b c C d_a d_corr associator d_b posted d_c postevaluated b_assoc b_post beta
    same_assoc same_post same_poste same_beta) (cancellation_type W X b c G H C d_b d_c associator postevaluated beta)).
Proof.
  intros W_type X_type a_type A_type G_type H_type b_type c_type C_type da_type corr_type assoc_type db_type posted_type dc_type
    postevaluated_type b_assoc_type b_post_type beta_type same_assoc_type same_post_type same_poste_type same_beta_type.
  set (D := tel_ctx cancellation_parameters).
  set (T := cancellation_type (v 22) (v 21) (v 16) (v 15) (v 18) (v 17) (v 14)
    (v 10) (v 8) (v 11) (v 7) (v 4)).
  set (args := [same_beta; same_poste; same_post; same_assoc; beta; b_post; b_assoc; postevaluated; d_c; posted;
    d_b; associator; d_corr; d_a; C; c; b; H; G; A; a; X; W]).
  check_pasting Sigma Gamma D T args W_type.
Qed.

Module BundledBeta.
Module P := BundledPostBetaEndpoint.
Section Endpoint.
Context (side : side) (W E X m p : tm) (which : bool).
Local Definition I := I_.
Local Definition inputs := P.inputs side W.
Local Definition A0 := P.A side W.
Local Definition B0 := P.B side W.
Local Definition V := P.V side W.
Local Definition g := P.generator side W.
Local Definition f := P.f side W E m.
Local Definition shown := P.shown side W E m.
Local Definition left := P.left side W E X m p.
Local Definition middle := P.middle side W E X m p.
Local Definition right := P.right side W E X m p.
Local Definition at_end := Iend which.
Local Definition ev T a := CylinderPostcomposition.eval side W I T a at_end.
Local Definition ap T a b h := CylinderEndpointProjection.evaluated_equation side W I T a b h at_end.
Local Definition a := ev X middle.
Local Definition b := ev X left.
Local Definition c := ev X right.
Local Definition s := ev E shown.
Local Definition F := thenm W V E (ev V g) f.
Local Definition M := ev E m.
Local Definition A := lift W E X p s.
Local Definition G := lift W E X p F.
Local Definition H := thenm W V X (ev V g) (thenm V E X f p).
Local Definition C := lift W E X p M.
Local Definition d_a := cylinder_post_endpoint side W I E X shown p at_end.
Local Definition d_b := cylinder_post_endpoint side W I V X g (thenm V E X f p) at_end.
Local Definition d_c := cylinder_post_endpoint side W I E X m p at_end.
Local Definition d_f := cylinder_post_endpoint side W I V E g f at_end.
Local Definition d_corr := post_eq W E X s F d_f p.
Local Definition associa := assoc3 W V E X (ev V g) f p.
Local Definition direct := P.beta side W E m.
Local Definition readout := ap E shown m direct.
Local Definition posted := post_eq W E X s M readout p.
Local Definition leg_beta := chain W E F s M (reverse W E s F d_f) readout.
Local Definition postevaluated := post_eq W E X F M leg_beta p.
Local Definition b_assoc := ap X middle left (P.assoc side W E X m p).
Local Definition b_post := ap X middle right (P.posted side W E X m p).
Local Definition beta := ap X left right (bundled_binary_post_beta A0 B0 E X m p).
Local Definition h_assoc := bundled_post_beta_endpoint_assoc side W E X m p which.
Local Definition h_post := bundled_post_beta_endpoint_post_eq side W E X m p which.
Local Definition h_poste := post_beta W E X p s F M d_f readout.
Local Definition h_span := bundled_post_beta_endpoint_span side W E X m p which.

Definition bundled_post_beta_endpoint_cancellation :=
  cancellation W X a A G H b c C d_a d_corr associa d_b posted d_c postevaluated b_assoc b_post beta h_assoc h_post h_poste h_span.
Definition bundled_post_beta_endpoint_cancellation_type :=
  cancellation_type W X b c G H C d_b d_c associa postevaluated beta.

Local Opaque cancellation wh thenm eqq assoc3 cylinder_endpoint_chain
  cylinder_post_endpoint CylinderEndpointProjection.evaluated_equation CylinderPostcomposition.eval.
Theorem bundled_post_beta_endpoint_cancellation_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma E star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (maps inputs E)) -> derivable Sigma (j_tm Gamma p (mapT E X)) ->
  derivable Sigma (j_tm Gamma bundled_post_beta_endpoint_cancellation bundled_post_beta_endpoint_cancellation_type).
Proof.
  intros registry W_type E_type X_type m_type p_type.
  destruct (bundled_post_beta_endpoint_computations_typed side W E X m p which Sigma Gamma registry W_type E_type X_type
    m_type p_type) as (hB & hA & hP).
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hB))) as [beta_type _].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hA))) as [b_assoc_type hA_word].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry hP))) as [b_post_type hP_word].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X a H b
    (chain W X a A H d_a (chain W X A G H d_corr associa)) (reverse W X b H d_b) hA_word) as [assoc_prefix rev_d_b].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X a A H
    d_a (chain W X A G H d_corr associa) assoc_prefix) as [d_a_type assoc_suffix].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X A G H d_corr associa assoc_suffix)
    as [d_corr_type associa_type].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X a C c
    (chain W X a A C d_a posted) (reverse W X c C d_c) hP_word) as [post_prefix rev_d_c].
  destruct (CanonicalCylinderEndpointCancellation.chain_inputs_typed Sigma Gamma W X a A C d_a posted post_prefix) as [_ posted_type].
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X b H d_b rev_d_b) as d_b_type.
  pose proof (CanonicalCylinderEndpointCancellation.reverse_input_typed Sigma Gamma W X c C d_c rev_d_c) as d_c_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_a_type))) as [a_type A_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry associa_type))) as [G_type H_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry beta_type))) as [b_type c_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_c_type))) as [_ C_type].
  pose proof (term_context _ _ _ _ W_type) as context.
  destruct (free_arrow_typed Sigma Gamma context) as (I_type & endpoints & _).
  assert (shape : [A0; B0] = inputs).
  { unfold A0, B0, P.A, P.B, inputs, P.inputs, PullbackLiftCylinderLegs.side_inputs, CylinderEndpointProjection.shape.
    now destruct side. }
  assert (sources_type : Forall (fun T => derivable Sigma (j_tm Gamma T star)) [A0; B0]).
  { rewrite shape. unfold inputs, P.inputs, CylinderEndpointProjection.shape. destruct side; now repeat constructor. }
  assert (binary_m_type : derivable Sigma (j_tm Gamma m (maps [A0; B0] E))) by now rewrite shape.
  pose proof (OrderedTensorEta.ordered_tensor_object_typed Sigma Gamma [A0; B0] registry context sources_type) as V_type.
  pose proof (ordered_tensor_generator_typed Sigma Gamma [A0; B0] registry context sources_type) as g_type.
  pose proof (bundle_multimap_typed Sigma Gamma [A0; B0] E m registry sources_type E_type binary_m_type) as f_type.
  pose proof (bundle_multimap_direct_beta_typed Sigma Gamma [A0; B0] E m registry sources_type E_type binary_m_type) as direct_type.
  assert (beta_shape : OrderedTensorDirectBeta.planar_after [A0; B0] V E g f = shown).
  { change (OrderedTensorDirectBeta.planar_after [A0; B0] V E g f = CylinderPostcomposition.post side W I V E g f).
    unfold A0, B0, P.A, P.B, PullbackLiftCylinderLegs.side_inputs.
    generalize V, g, f. now destruct side. }
  change (derivable Sigma (j_tm Gamma g (maps [A0; B0] V))) in g_type.
  change (derivable Sigma (j_tm Gamma direct (eqT (maps [A0; B0] E) (OrderedTensorDirectBeta.planar_after [A0; B0] V E g f) m))) in direct_type.
  rewrite beta_shape, shape in direct_type.
  rewrite shape in g_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry direct_type))) as [shown_type _].
  pose proof (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W I E shown m direct at_end W_type I_type E_type
    shown_type m_type direct_type (endpoints which)) as readout_type.
  pose proof (cylinder_post_endpoint_typed Sigma Gamma side W I V E g f at_end W_type I_type V_type E_type g_type f_type
    (endpoints which)) as d_f_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_f_type))) as [s_type F_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry readout_type))) as [_ M_type].
  pose proof (post_beta_typed Sigma Gamma W E X p s F M d_f readout W_type E_type X_type p_type s_type F_type M_type d_f_type
    readout_type) as h_poste_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry h_poste_type)))
    as [postevaluated_type _].
  exact (cancellation_typed Sigma Gamma W X a A G H b c C d_a d_corr associa d_b posted d_c postevaluated b_assoc b_post beta
    h_assoc h_post h_poste h_span W_type X_type a_type A_type G_type H_type b_type c_type C_type d_a_type d_corr_type associa_type
    d_b_type posted_type d_c_type postevaluated_type b_assoc_type b_post_type beta_type hA hP h_poste_type hB).
Qed.
End Endpoint.
End BundledBeta.
