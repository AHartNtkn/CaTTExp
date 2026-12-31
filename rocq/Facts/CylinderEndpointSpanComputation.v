(* Endpoint evaluation preserves the binary-map equality span. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowRuleSubstitution CoherenceSound CompleteSubstitution ConeSubstitution
  ContractionReflexivity CylinderEndpointProjection EqualityCongruenceTyping JudgmentPresentations OrderedTensorDirectBeta PasteSubstitution Presupposition PullbackConeComparison
  RunSound SourceSubstitution SubstitutionContractions SubstitutionJudgment TermFormation UnaryMapEquations.
Import ListNotations.
Local Abbreviation v := var.
Local Definition inputs := CylinderEndpointProjection.shape.
Local Definition ev := CylinderEndpointProjection.evaluate.
Local Definition ap := CylinderEndpointProjection.evaluated_equation.
Local Definition B s W J X := maps (inputs s W J) X.
Local Definition rho s W J X a := reflT (B s W J X) a.
Local Definition span_ap_type s W J X a b c p q j :=
  let ea := ev s W J X a j in let eb := ev s W J X b j in let ec := ev s W J X c j in
  eqq W X eb ec (ap s W J X b c (equality_span_map (inputs s W J) X a b c p q) j)
    (unary_map_span W X ea eb ec (ap s W J X a b p j) (ap s W J X a c q j)).
Local Definition refl_span s W J X a c q := equality_span_map (inputs s W J) X a a c (rho s W J X a) q.
Local Definition refl_span_beta s W J X a c q :=
  let T := B s W J X in
  conb (ordinary_motive (path_from T a)) (eqT (wk_ty 2 T) (v 1) (wk 2 c)) q.

Local Definition base_parms s := [star; star; star; B s (v 0) (v 1) (v 2); B s (v 0) (v 1) (v 2);
  eqT (B s (v 0) (v 1) (v 2)) (v 3) (v 4); maps [] (v 1)].
Local Definition high_parms s := [star; star; star; B s (v 0) (v 1) (v 2); B s (v 0) (v 1) (v 2);
  eqT (B s (v 0) (v 1) (v 2)) (v 3) (v 4); eqT (B s (v 0) (v 1) (v 2)) (v 3) (v 4);
  eqT (eqT (B s (v 0) (v 1) (v 2)) (v 3) (v 4)) (v 5) (v 6); maps [] (v 1)].
Local Definition ap_higher_type s W J X a c h k j :=
  eqq W X (ev s W J X a j) (ev s W J X c j) (ap s W J X a c h j) (ap s W J X a c k j).
Local Definition ap_higher s W J X a c h k same j :=
  gencoh (high_parms s) (ap_higher_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 8)) [W; J; X; a; c; h; k; same; j].
Local Definition point_unit_type s W J X a c q j :=
  let ea := ev s W J X a j in let ec := ev s W J X c j in let eq := ap s W J X a c q j in
  eqq W X ea ec eq (unary_map_span W X ea ea ec (ap s W J X a a (rho s W J X a) j) eq).
Local Definition point_unit s W J X a c q j :=
  gencoh (base_parms s) (point_unit_type s (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) [W; J; X; a; c; q; j].
Local Definition point s W J X a c q j :=
  let ea := ev s W J X a j in let ec := ev s W J X c j in let eq := ap s W J X a c q j in
  let lhs := ap s W J X a c (refl_span s W J X a c q) j in
  let rhs := unary_map_span W X ea ea ec (ap s W J X a a (rho s W J X a) j) eq in
  PullbackConeComparison.square_chain W X ea ec lhs eq rhs
    (ap_higher s W J X a c (refl_span s W J X a c q) q (refl_span_beta s W J X a c q) j)
    (point_unit s W J X a c q j).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Definition W := v 6.
Local Definition J := v 5.
Local Definition X := v 4.
Local Definition a := v 3.
Local Definition c := v 2.
Local Definition q := v 1.
Local Definition j := v 0.

Local Definition D s := [eqT (wk_ty 1 (B s W J X)) (wk 1 a) (v 0); B s W J X].
Local Definition motive s W J X a c q j :=
  span_ap_type s (wk 2 W) (wk 2 J) (wk 2 X) (wk 2 a) (v 1) (wk 2 c) (v 0) (wk 2 q) (wk 2 j).
Local Definition comparison s W J X a b c p q j :=
  con (ordinary_motive (path_from (B s W J X) a)) (motive s W J X a c q j) (point s W J X a c q j) [p; b].

Local Definition frame s := D s ++ tel_ctx (base_parms s).
Local Definition generic_term s :=
  comparison s (wk 2 W) (wk 2 J) (wk 2 X) (wk 2 a) (v 1) (wk 2 c) (v 0) (wk 2 q) (wk 2 j).
Local Definition generic_type s :=
  span_ap_type s (wk 2 W) (wk 2 J) (wk 2 X) (wk 2 a) (v 1) (wk 2 c) (v 0) (wk 2 q) (wk 2 j).
Local Lemma generic_typed s : derivable [] (j_tm (frame s) (generic_term s) (generic_type s)).
Proof. destruct s; apply (run_sound [] 125 [] _ empty_context); vm_compute; reflexivity. Qed.

Local Lemma endpoint_substitution f s W0 J0 X0 m j0 :
  sub f (ev s W0 J0 X0 m j0) = ev s (sub f W0) (sub f J0) (sub f X0) (sub f m) (sub f j0).
Proof.
  unfold ev, CylinderEndpointProjection.evaluate.
  pose proof (f_equal term (at_end_substitution f (Slot J0 j0 j0 (v 0) (gap_at s)) false
    (Hom (Some (inputs s W0 J0, X0)) (gap_at s) []) m ltac:(discriminate))) as image.
  destruct s; exact image.
Qed.

Local Lemma binary_span_substitution f s W0 J0 X0 a0 b c0 p q0 :
  sub f (equality_span_map (inputs s W0 J0) X0 a0 b c0 p q0) =
  equality_span_map (inputs s (sub f W0) (sub f J0)) (sub f X0)
    (sub f a0) (sub f b) (sub f c0) (sub f p) (sub f q0).
Proof.
  unfold equality_span_map. cbv zeta. rewrite SubstitutionContractions.substitute_con_syntax, subst_eqT, subst_wk_ty, sub_wk_ambient.
  now destruct s.
Qed.

Local Lemma equation_substitution f s W0 J0 X0 m n h j0 :
  sub f (ap s W0 J0 X0 m n h j0) =
  ap s (sub f W0) (sub f J0) (sub f X0) (sub f m) (sub f n) (sub f h) (sub f j0).
Proof. reflexivity. Qed.

Local Lemma unary_span_substitution f W0 X0 a0 b c0 p q0 :
  sub f (unary_map_span W0 X0 a0 b c0 p q0) =
  unary_map_span (sub f W0) (sub f X0) (sub f a0) (sub f b) (sub f c0) (sub f p) (sub f q0).
Proof. reflexivity. Qed.

Local Lemma span_ap_type_substitution f s W0 J0 X0 a0 b c0 p q0 j0 :
  sub_ty f (span_ap_type s W0 J0 X0 a0 b c0 p q0 j0) =
  span_ap_type s (sub f W0) (sub f J0) (sub f X0) (sub f a0) (sub f b) (sub f c0) (sub f p) (sub f q0) (sub f j0).
Proof.
  unfold span_ap_type. cbv zeta.
  now rewrite subst_eqq, unary_span_substitution, !endpoint_substitution, !equation_substitution, binary_span_substitution.
Qed.

Definition cylinder_endpoint_span_comparison s W0 J0 X0 a0 b c0 p q0 j0 :=
  (generic_term s)[! [p; b; j0; q0; c0; a0; X0; J0; W0]].

Theorem cylinder_endpoint_span_comparison_typed Sigma Gamma s W0 J0 X0 a0 b c0 p q0 j0 :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W0 star) -> derivable Sigma (j_tm Gamma J0 star) -> derivable Sigma (j_tm Gamma X0 star) ->
  derivable Sigma (j_tm Gamma a0 (B s W0 J0 X0)) -> derivable Sigma (j_tm Gamma b (B s W0 J0 X0)) ->
  derivable Sigma (j_tm Gamma c0 (B s W0 J0 X0)) ->
  derivable Sigma (j_tm Gamma p (eqT (B s W0 J0 X0) a0 b)) ->
  derivable Sigma (j_tm Gamma q0 (eqT (B s W0 J0 X0) a0 c0)) -> derivable Sigma (j_tm Gamma j0 (maps [] J0)) ->
  derivable Sigma (j_tm Gamma (cylinder_endpoint_span_comparison s W0 J0 X0 a0 b c0 p q0 j0)
    (span_ap_type s W0 J0 X0 a0 b c0 p q0 j0)).
Proof.
  intros registry W_type J_type X_type a_type b_type c_type p_type q_type j_type.
  pose proof (derivable_registry_extension [] Sigma _ (generic_typed s)) as typed.
  assert (actual : derivable Sigma (j_sub Gamma [p; b; j0; q0; c0; a0; X0; J0; W0] (frame s))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ typed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ actual typed) as result.
  unfold generic_type in result. rewrite span_ap_type_substitution in result.
  exact result.
Qed.

(* Projecting the inputs of an already checked binary span. *)
Lemma binary_span_paths_typed Sigma Gamma inputs0 X0 a0 b c0 p q0 :
  derivable Sigma (j_tm Gamma (equality_span_map inputs0 X0 a0 b c0 p q0) (eqT (maps inputs0 X0) b c0)) ->
  derivable Sigma (j_tm Gamma p (eqT (maps inputs0 X0) a0 b)) /\
  derivable Sigma (j_tm Gamma q0 (eqT (maps inputs0 X0) a0 c0)).
Proof.
  intro typed. apply term_derivation_iff in typed as (ps & computed & premises).
  unfold equality_span_map in computed. cbv zeta in computed.
  destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ computed) as (K & row & inputs_typed).
  set (T := maps inputs0 X0).
  set (C := eqT (wk_ty 2 T) (v 1) (wk 2 c0)).
  set (g := length inputs0).
  set (D := [cell Eq g (wk_ty 1 T) (wk 1 a0) (v 0); T]).
  set (point := [reflT T a0; a0]).
  change (contracts_to Gamma (path_from T a0) = Some K) in row.
  change (Some (Contraction [j_ty Gamma T; j_tm Gamma a0 T; j_side (s_gap Eq g T)] D point
    (fun A => j_side (s_cells A))) = Some K) in row.
  injection row as <-.
  destruct (Logic.proj1 inputs_typed premises) as [_ checked].
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail checked))) as q_type.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail checked)))) as args.
  change (derivable Sigma (j_tm Gamma q0 (C[^ point]))) in q_type.
  unfold C, point in q_type. rewrite OrderedTensorDirectBeta.equality_span_motive in q_type.
  change (derivable Sigma (j_args Gamma [p; b] D)) in args.
  apply arguments_ext_iff in args as [_ p_type].
  change (derivable Sigma (j_tm Gamma p (cell Eq g ((wk_ty (length [b]) T)[^ [b]]) ((wk (length [b]) a0)[! [b]]) b))) in p_type.
  rewrite EqualityCongruenceTyping.cancel_type_weakening, SourceSubstitution.subst_args_cancel_wk in p_type.
  split; assumption.
Qed.
