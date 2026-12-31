(* Evaluating the complete chain of spans in a canonical cylinder comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation CanonicalCylinderAgreement CanonicalCylinderAgreementEndpoint CanonicalCylinderPostcomposition
  CoherenceSound ContractionReflexivityTyping CylinderEndpointProjection CylinderEndpointSpanComputation
  DirectedPullbackCylinder Presupposition ResultTypeFormation RunSound SubstitutionJudgment TermFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition span := unary_map_span.
Local Definition ap := CylinderEndpointProjection.evaluated_equation.
Local Definition evaluate := CylinderEndpointProjection.evaluate.
Local Definition parameters := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 2) (v 5);
  eqm (v 0) (v 1) (v 2) (v 2); eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 2) (v 4);
  eqm (v 0) (v 1) (v 4) (v 5);
  eqq (v 0) (v 1) (v 2) (v 2) (v 9) (reflT (mapT (v 0) (v 1)) (v 2));
  eqq (v 0) (v 1) (v 3) (v 2) (v 10) (span (v 0) (v 1) (v 2) (v 3) (v 2) (v 6) (v 9));
  eqq (v 0) (v 1) (v 2) (v 4) (v 11) (span (v 0) (v 1) (v 3) (v 2) (v 4) (v 10) (v 7));
  eqq (v 0) (v 1) (v 4) (v 5) (v 12) (span (v 0) (v 1) (v 2) (v 4) (v 5) (v 11) (v 8))].
Local Definition comparison W X V U L R d e f actual :=
  eqq W X L R actual (span W X U L R e (span W X V U R d f)).
Local Definition endpoint_pasting W X V U L R d e f reflexive erase left actual r z0 z1 z2 :=
  gencoh parameters (comparison (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 12))
    [W; X; V; U; L; R; d; e; f; reflexive; erase; left; actual; r; z0; z1; z2].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma endpoint_pasting_typed Sigma Gamma W X V U L R d e f reflexive erase left actual r z0 z1 z2 :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma V (mapT W X)) -> derivable Sigma (j_tm Gamma U (mapT W X)) ->
  derivable Sigma (j_tm Gamma L (mapT W X)) -> derivable Sigma (j_tm Gamma R (mapT W X)) ->
  derivable Sigma (j_tm Gamma d (eqm W X V U)) -> derivable Sigma (j_tm Gamma e (eqm W X U L)) ->
  derivable Sigma (j_tm Gamma f (eqm W X V R)) -> derivable Sigma (j_tm Gamma reflexive (eqm W X V V)) ->
  derivable Sigma (j_tm Gamma erase (eqm W X U V)) -> derivable Sigma (j_tm Gamma left (eqm W X V L)) ->
  derivable Sigma (j_tm Gamma actual (eqm W X L R)) ->
  derivable Sigma (j_tm Gamma r (eqq W X V V reflexive (reflT (mapT W X) V))) ->
  derivable Sigma (j_tm Gamma z0 (eqq W X U V erase (span W X V U V d reflexive))) ->
  derivable Sigma (j_tm Gamma z1 (eqq W X V L left (span W X U V L erase e))) ->
  derivable Sigma (j_tm Gamma z2 (eqq W X L R actual (span W X V L R left f))) ->
  derivable Sigma (j_tm Gamma (endpoint_pasting W X V U L R d e f reflexive erase left actual r z0 z1 z2)
    (comparison W X V U L R d e f actual)).
Proof.
  intros W_type X_type V_type U_type L_type R_type d_type e_type f_type refl_type erase_type left_type actual_type r_type
    z0_type z1_type z2_type.
  set (D := tel_ctx parameters).
  set (C := comparison (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 4)).
  set (args := [z2; z1; z0; r; actual; left; erase; reflexive; f; e; d; R; L; U; V; X; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 65 [] _ empty_context). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 45). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (@term_context _ _ _ _ W_type).
Qed.

Local Definition shape := CylinderEndpointProjection.shape.
Local Definition binary_carrier s W J X := maps (shape s W J) X.
Local Definition reflexive_parameters s := [star; star; star; binary_carrier s (v 0) (v 1) (v 2); maps [] (v 1)].
Local Definition ap_refl_type s W J X m j :=
  let u := evaluate s W J X m j in
  eqq W X u u (ap s W J X m m (reflT (binary_carrier s W J X) m) j) (reflT (mapT W X) u).
Local Definition ap_refl s W J X m j :=
  gencoh (reflexive_parameters s) (ap_refl_type s (v 0) (v 1) (v 2) (v 3) (v 4)) [W; J; X; m; j].

Local Lemma ap_refl_typed Sigma Gamma s W J X m j :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma J star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma m (binary_carrier s W J X)) -> derivable Sigma (j_tm Gamma j (maps [] J)) ->
  derivable Sigma (j_tm Gamma (ap_refl s W J X m j) (ap_refl_type s W J X m j)).
Proof.
  intros W_type J_type X_type m_type j_type.
  set (D := tel_ctx (reflexive_parameters s)).
  set (C := ap_refl_type s (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [j; m; X; J; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 40 [] _ empty_context). destruct s; vm_compute; reflexivity. }
  replace (j_tm Gamma (ap_refl s W J X m j) (ap_refl_type s W J X m j))
    with (j_tm Gamma (coh D C args) (C[^ args])) by (now destruct s).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 36). destruct s; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (@type_context _ _ _ formed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).
Qed.

Section Canonical.
Context (side : side) (W E S X a b A B z w p t l r h : tm) (which : bool).
Local Definition left := CanonicalCylinderAgreement.left side W E X a b z p.
Local Definition right := CanonicalCylinderAgreement.right side W S X A B w t.
Local Definition zp := CanonicalCylinderAgreement.zp side W E X a b z p.
Local Definition wt := CanonicalCylinderAgreement.wt side W S X A B w t.
Local Definition base_change := CanonicalCylinderAgreement.change_base side W E S X a b A B z w p t l r h.
Local Definition left_beta := CanonicalCylinderAgreement.left_beta side W E X a b z p.
Local Definition right_beta := CanonicalCylinderAgreement.right_beta side W S X A B w t.
Local Definition variable_reflexivity := reflT (maps (cylinder_inputs side W) X) wt.
Local Definition erase := CanonicalCylinderAgreement.erase side W E S X a b A B z w p t l r h.
Local Definition compare_left := CanonicalCylinderAgreement.compare_left side W E S X a b A B z w p t l r h.
Local Definition agreement := canonical_cylinder_agreement side W E S X a b A B z w p t l r h.
Local Definition end_value := Iend which.
Local Definition at_end m := evaluate side W I_ X m end_value.
Local Definition at_eq m n e := ap side W I_ X m n e end_value.
Local Definition L := at_end left.
Local Definition R := at_end right.
Local Definition V := at_end wt.
Local Definition U := at_end zp.
Local Definition d := at_eq wt zp base_change.
Local Definition e := at_eq zp left left_beta.
Local Definition f := at_eq wt right right_beta.
Local Definition rr := at_eq wt wt variable_reflexivity.
Local Definition q0 := at_eq zp wt erase.
Local Definition q1 := at_eq wt left compare_left.
Local Definition q2 := at_eq left right agreement.
Local Definition erased := cylinder_endpoint_span_comparison side W I_ X wt zp wt base_change variable_reflexivity end_value.
Local Definition compared := cylinder_endpoint_span_comparison side W I_ X zp wt left erase left_beta end_value.
Local Definition joined := canonical_cylinder_agreement_endpoint side W E S X a b A B z w p t l r h which.

Definition canonical_cylinder_endpoint_normalization :=
  endpoint_pasting W X V U L R d e f rr q0 q1 q2 (ap_refl side W I_ X wt end_value) erased compared joined.
Definition canonical_cylinder_endpoint_normalization_type := comparison W X V U L R d e f q2.

Theorem canonical_cylinder_endpoint_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma agreement (canonical_cylinder_agreement_type side W E S X a b A B z w p t)) ->
  derivable Sigma (j_tm Gamma canonical_cylinder_endpoint_normalization canonical_cylinder_endpoint_normalization_type).
Proof.
  intros registry W_type X_type checked.
  destruct (free_arrow_typed Sigma Gamma (term_context _ _ _ _ W_type)) as (I_type & ends & _).
  pose proof (ends which) as j_type.
  assert (typed_maps : forall s u v, derivable Sigma (j_ty Gamma (eqT (maps (shape s W I_) X) u v)) ->
    derivable Sigma (j_tm Gamma u (maps (shape s W I_) X)) /\
    derivable Sigma (j_tm Gamma v (maps (shape s W I_) X))).
  { intros [] u v formed; now apply typed_cell_endpoints in formed. }
  assert (typed_endpoints : forall u v e0,
    derivable Sigma (j_tm Gamma u (maps (shape side W I_) X)) ->
    derivable Sigma (j_tm Gamma v (maps (shape side W I_) X)) ->
    derivable Sigma (j_tm Gamma e0 (eqT (maps (shape side W I_) X) u v)) ->
    derivable Sigma (j_tm Gamma (at_eq u v e0) (eqm W X (at_end u) (at_end v)))).
  { intros u v e0 u_type v_type e_type. exact (CylinderEndpointProjection.evaluated_equation_typed Sigma Gamma side W I_ X u v e0 end_value
      W_type I_type X_type u_type v_type e_type j_type). }
  destruct (canonical_cylinder_agreement_endpoint_data_typed side W E S X a b A B z w p t l r h which Sigma Gamma
    registry W_type X_type checked) as (compare_left_typed & right_beta_typed & joined_typed).
  destruct (binary_span_paths_typed Sigma Gamma (cylinder_inputs side W) X zp wt left erase left_beta compare_left_typed)
    as [erase_typed left_beta_typed].
  destruct (binary_span_paths_typed Sigma Gamma (cylinder_inputs side W) X wt zp wt base_change variable_reflexivity erase_typed)
    as [base_change_typed refl_typed].
  assert (agrees : derivable Sigma (j_tm Gamma agreement (eqT (maps (cylinder_inputs side W) X) left right))) by exact checked.
  rewrite CanonicalCylinderPostcomposition.cylinder_input_shape in compare_left_typed, right_beta_typed, erase_typed, left_beta_typed, base_change_typed, refl_typed, agrees.
  destruct (typed_maps side wt zp (Logic.proj2 (term_presupposition _ _ _ _ registry base_change_typed))) as [wt_type zp_type].
  destruct (typed_maps side left right (Logic.proj2 (term_presupposition _ _ _ _ registry agrees))) as [left_type right_type].
  pose proof (typed_endpoints wt zp base_change wt_type zp_type base_change_typed) as d_type.
  pose proof (typed_endpoints zp left left_beta zp_type left_type left_beta_typed) as e_type.
  pose proof (typed_endpoints wt right right_beta wt_type right_type right_beta_typed) as f_type.
  pose proof (typed_endpoints wt wt variable_reflexivity wt_type wt_type refl_typed) as rr_type.
  pose proof (typed_endpoints zp wt erase zp_type wt_type erase_typed) as q0_type.
  pose proof (typed_endpoints wt left compare_left wt_type left_type compare_left_typed) as q1_type.
  pose proof (typed_endpoints left right agreement left_type right_type agrees) as q2_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry d_type))) as [V_type U_type].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ registry q2_type))) as [L_type R_type].
  pose proof (cylinder_endpoint_span_comparison_typed Sigma Gamma side W I_ X wt zp wt base_change variable_reflexivity end_value
    registry W_type I_type X_type wt_type zp_type wt_type base_change_typed refl_typed j_type) as erased_typed.
  pose proof (cylinder_endpoint_span_comparison_typed Sigma Gamma side W I_ X zp wt left erase left_beta end_value
    registry W_type I_type X_type zp_type wt_type left_type erase_typed left_beta_typed j_type) as compared_typed.
  pose proof (ap_refl_typed Sigma Gamma side W I_ X wt end_value W_type I_type X_type wt_type j_type) as ap_refl_typed'.
  assert (rr_shape : variable_reflexivity = reflT (binary_carrier side W I_ X) wt).
  { unfold variable_reflexivity, binary_carrier. now rewrite CanonicalCylinderPostcomposition.cylinder_input_shape. }
  unfold ap_refl_type in ap_refl_typed'.
  rewrite <- rr_shape in ap_refl_typed'.
  unfold canonical_cylinder_agreement_endpoint_type in joined_typed.
  unfold CylinderEndpointSpanComputation.span_ap_type, CylinderEndpointSpanComputation.inputs in erased_typed, compared_typed, joined_typed.
  pose proof (CanonicalCylinderPostcomposition.cylinder_input_shape side W) as input_shape.
  change (cylinder_inputs side W = CylinderEndpointProjection.shape side W I_) in input_shape.
  rewrite <- input_shape in erased_typed, compared_typed, joined_typed.
  exact (endpoint_pasting_typed Sigma Gamma W X V U L R d e f rr q0 q1 q2 _ erased compared joined
    W_type X_type V_type U_type L_type R_type d_type e_type f_type rr_type q0_type q1_type q2_type
    ap_refl_typed' erased_typed compared_typed joined_typed).
Qed.
End Canonical.
