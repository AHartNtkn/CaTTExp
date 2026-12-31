(* Endpoint evaluation of the contraction path for a unary cylinder. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowTelescopeContext CanonicalCylinderEndpointNormalization
  CompleteSubstitution ConeSubstitution ContractionReflexivity CylinderEndpointProjection CylinderEndpointSpanComputation
  CylinderEvaluationPostcomposition CylinderUniqueness DirectedPullbackCylinder JudgmentPresentations PasteSubstitution Presupposition RunSound
  SourceSubstitution SubstitutionContractions SubstitutionJudgment TermFormation UnaryArrowTransport UnaryCanonicalCylinder.
Import ListNotations.
Local Abbreviation v := var.
Local Definition L := cylinder_before.
Local Definition R := cylinder_after.
Local Definition center s W X a b z := unary_cylinder_part s W X a b z 0.
Local Definition T s W X a b z := CylinderUniqueness.cylinder_telescope (L s W) (R s W) X a b z.
Local Definition to_center s W X a b z m l r h := unary_cylinder_to_center s W X a b z m l r h.
Local Definition at_end s W X m b := CylinderEndpointProjection.evaluate s W I_ X m (Iend b).
Local Definition ap := CylinderEndpointProjection.evaluated_equation.
Local Definition pick (which : bool) (a b : tm) := if which then b else a.
Local Definition beta s W X a b z (which : bool) := unary_cylinder_part s W X a b z (if which then 2 else 1).
Definition cylinder_contraction_endpoint_type s W X a b z m l r h which :=
  let start := at_end s W X (center s W X a b z) which in let finish := at_end s W X m which in
  let target := pick which a b in
  let projected := ap s W I_ X (center s W X a b z) m (to_center s W X a b z m l r h) (Iend which) in
  eqq W X start finish projected
    (cylinder_endpoint_chain W X start target finish (beta s W X a b z which)
      (reverse_map_equality W X finish target (pick which l r))).
Local Definition generic_parms s := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); cellT s (v 0) (v 1) (v 2) (v 3)].
Local Definition inverse_parameters := [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 2) (v 2); eqm (v 0) (v 1) (v 2) (v 2); eqm (v 0) (v 1) (v 2) (v 3);
  eqq (v 0) (v 1) (v 2) (v 2) (v 4) (v 5); eqq (v 0) (v 1) (v 2) (v 2) (v 5) (reflT (mapT (v 0) (v 1)) (v 2))].
Local Definition inverse_type W X u v' h b :=
  eqq W X u u h (cylinder_endpoint_chain W X u v' u b (reverse_map_equality W X u v' b)).
Local Definition inverse_pair W X u v' h k b e f :=
  gencoh inverse_parameters (inverse_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 6)) [W; X; u; v'; h; k; b; e; f].
Local Definition cylinder_refl s W X a b z := reflT (CylinderUniqueness.cylinder_type (L s W) (R s W) X) (center s W X a b z).
Local Definition cylinder_conb s W X a b z :=
  conb (ordinary_motive (eArr (L s W) (R s W) X [] a b z))
    (CylinderUniqueness.cylinder_equality_motive (L s W) (R s W) X a b z) (cylinder_refl s W X a b z).
Local Definition at_center s W X a b z which :=
  let m := center s W X a b z in
  let u := at_end s W X m which in let target := pick which a b in
  let path := to_center s W X a b z m (beta s W X a b z false) (beta s W X a b z true)
    (arr (L s W) (R s W) X [] a b z 3) in
  let refl := cylinder_refl s W X a b z in
  let h := ap s W I_ X m m path (Iend which) in let k := ap s W I_ X m m refl (Iend which) in
  let e := CylinderEndpointSpanComputation.ap_higher s W I_ X m m path refl (cylinder_conb s W X a b z) (Iend which) in
  let f := CanonicalCylinderEndpointNormalization.ap_refl s W I_ X m (Iend which) in
  inverse_pair W X u target h k (beta s W X a b z which) e f.
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Definition W := v 4.
Local Definition X := v 3.
Local Definition a := v 2.
Local Definition b := v 1.
Local Definition z := v 0.

Local Definition motive s W X a b z which :=
  cylinder_contraction_endpoint_type s (wk 4 W) (wk 4 X) (wk 4 a) (wk 4 b) (wk 4 z) (v 3) (v 2) (v 1) (v 0) which.
Local Definition comparison s W X a b z m l r h which :=
  con (ordinary_motive (eArr (L s W) (R s W) X [] a b z)) (motive s W X a b z which) (at_center s W X a b z which) [h; r; l; m].
Local Definition frame s := T s W X a b z ++ tel_ctx (generic_parms s).
Local Definition template s which :=
  comparison s (wk 4 W) (wk 4 X) (wk 4 a) (wk 4 b) (wk 4 z) (v 3) (v 2) (v 1) (v 0) which.

(* Both endpoints use the same formed arrow telescope. *)
Local Lemma frame_formed s : derivable [] (j_ctx (frame s)).
Proof.
  unfold frame.
  refine (Logic.proj1 (arrow_map_telescope_formation [] (tel_ctx (generic_parms s))
    (L s W) (R s W) X a b z (T s W X a b z) (CylinderUniqueness.cylinder_point (L s W) (R s W) X a b z)
    ltac:(constructor) _)).
  apply telescope_contracts_iff. eexists.
  repeat (split; [reflexivity|]).
  destruct s; repeat apply Forall_cons; try apply Forall_nil;
    apply (run_sound [] 25 [] _ empty_context); vm_compute; reflexivity.
Qed.

Local Lemma generic_typed s which : derivable [] (j_tm (frame s) (template s which)
  (cylinder_contraction_endpoint_type s (wk 4 W) (wk 4 X) (wk 4 a) (wk 4 b) (wk 4 z) (v 3) (v 2) (v 1) (v 0) which)).
Proof.
  pose proof (frame_formed s) as formed.
  destruct s, which; apply (run_sound [] 155 _ _ formed); vm_compute; reflexivity.
Qed.

Local Lemma to_center_substitution f s W0 X0 a0 b0 z0 m l r h :
  sub f (to_center s W0 X0 a0 b0 z0 m l r h) =
  to_center s (sub f W0) (sub f X0) (sub f a0) (sub f b0) (sub f z0)
    (sub f m) (sub f l) (sub f r) (sub f h).
Proof.
  unfold to_center, unary_cylinder_to_center, cylinder_to_center,
    CylinderUniqueness.cylinder_equality_motive, CylinderUniqueness.cylinder_type,
    CylinderUniqueness.cylinder_center.
  rewrite SubstitutionContractions.substitute_con_syntax, subst_eqT, subst_wk_ty, sub_wk_ambient.
  now destruct s.
Qed.

Local Lemma endpoint_type_substitution f s W0 X0 a0 b0 z0 m l r h which :
  sub_ty f (cylinder_contraction_endpoint_type s W0 X0 a0 b0 z0 m l r h which) =
  cylinder_contraction_endpoint_type s (sub f W0) (sub f X0) (sub f a0) (sub f b0) (sub f z0)
    (sub f m) (sub f l) (sub f r) (sub f h) which.
Proof.
  unfold cylinder_contraction_endpoint_type, at_end. cbv zeta.
  rewrite subst_eqq, !CylinderEndpointSpanComputation.endpoint_substitution.
  change (sub f (Iend which)) with (Iend which).
  unfold ap. rewrite CylinderEndpointSpanComputation.equation_substitution.
  rewrite to_center_substitution.
  now destruct s, which.
Qed.

Definition cylinder_contraction_endpoint s W0 X0 a0 b0 z0 m l r h which :=
  (template s which)[! [h; r; l; m; z0; b0; a0; X0; W0]].

Theorem cylinder_contraction_endpoint_typed Sigma Gamma s W0 X0 a0 b0 z0 m l r h which :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W0 star) -> derivable Sigma (j_tm Gamma X0 star) ->
  derivable Sigma (j_tm Gamma a0 (mapT W0 X0)) ->
  derivable Sigma (j_tm Gamma b0 (mapT W0 X0)) ->
  derivable Sigma (j_tm Gamma z0 (cellT s W0 X0 a0 b0)) ->
  derivable Sigma (j_tm Gamma m (maps (cylinder_inputs s W0) X0)) ->
  derivable Sigma (j_tm Gamma l (eqm W0 X0 (pullback_cylinder_end s W0 X0 m false) a0)) ->
  derivable Sigma (j_tm Gamma r (eqm W0 X0 (pullback_cylinder_end s W0 X0 m true) b0)) ->
  derivable Sigma (j_tm Gamma h (eqT (cellT s W0 X0 a0 b0) (unary_cylinder_move s W0 X0 m a0 b0 l r) z0)) ->
  derivable Sigma (j_tm Gamma (cylinder_contraction_endpoint s W0 X0 a0 b0 z0 m l r h which)
    (cylinder_contraction_endpoint_type s W0 X0 a0 b0 z0 m l r h which)).
Proof.
  intros registry W_type X_type a_type b_type z_type m_type l_type r_type h_type.
  pose proof (derivable_registry_extension [] Sigma _ (generic_typed s which)) as typed.
  assert (actual : derivable Sigma (j_sub Gamma [h; r; l; m; z0; b0; a0; X0; W0] (frame s))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ typed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ actual typed) as result.
  rewrite endpoint_type_substitution in result.
  exact result.
Qed.

(* The displayed data can be recovered when the contraction path has already been checked. *)
Theorem checked_cylinder_contraction_endpoint_typed Sigma Gamma s W0 X0 a0 b0 z0 m l r h which :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W0 star) -> derivable Sigma (j_tm Gamma X0 star) ->
  derivable Sigma (j_tm Gamma (unary_cylinder_to_center s W0 X0 a0 b0 z0 m l r h)
    (eqT (maps (cylinder_inputs s W0) X0) (center s W0 X0 a0 b0 z0) m)) ->
  derivable Sigma (j_tm Gamma (cylinder_contraction_endpoint s W0 X0 a0 b0 z0 m l r h which)
    (cylinder_contraction_endpoint_type s W0 X0 a0 b0 z0 m l r h which)).
Proof.
  intros registry W_type X_type typed.
  apply term_derivation_iff in typed as (ps & computed & derived).
  unfold unary_cylinder_to_center, cylinder_to_center in computed.
  destruct (con_uses_telescope_contraction _ _ _ _ _ _ _ _ computed) as (K & row & ordinary).
  pose proof (Logic.proj1 ordinary derived) as [contracted data].
  apply (computed_telescope_contracts_iff Sigma Gamma _ K row) in contracted.
  change (contracts_to Gamma (eArr (L s W0) (R s W0) X0 [] a0 b0 z0) = Some K) in row.
  injection row as <-.
  pose proof (Forall_inv (Forall_inv_tail contracted)) as a_type.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail contracted))) as b_type.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail contracted)))) as z_type.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail data)))) as args.
  change (derivable Sigma (j_args Gamma [h; r; l; m] (T s W0 X0 a0 b0 z0))) in args.
  unfold T, CylinderUniqueness.cylinder_telescope in args. cbn [map] in args.
  apply arguments_ext_iff in args as [args h_type].
  apply arguments_ext_iff in args as [args r_type].
  apply arguments_ext_iff in args as [args l_type].
  apply arguments_ext_iff in args as [args m_type].
  unfold ArrowTelescopeContext.arrow_entry in m_type, l_type, r_type, h_type.
  rewrite ArrowTelescopeContext.arrow_point_part in m_type, l_type, r_type, h_type.
  destruct s; apply cylinder_contraction_endpoint_typed; assumption.
Qed.
