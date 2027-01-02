(* The reflexive canonical-cylinder endpoint comparison computes its specified center. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderArrowPath CanonicalCylinderArrowPathEndpoint CompleteSubstitution ConeSubstitution
  CylinderEndpointSpanComputation EqualityActionComputation NamedTermSubstitution SubstitutionContractions
  EqualityPointElimination PasteSubstitution Presupposition RunSound ScopeReflection StructureSourceSubstitution SourceSubstitution
  SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition params s :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); cellT s (v 0) (v 1) (v 2) (v 3)].
Local Definition id s W X a b z := reflT (cellT s W X a b) z.
Local Definition endpoint_beta s W X a b z which :=
  conb (ordinary_motive (ePt true (gap_at s) (cellT s W X a b) z))
    (CanonicalCylinderArrowPathEndpoint.motive s W X a b z which)
    (CanonicalCylinderArrowPathEndpoint.at_center s W X a b z which).
Definition canonical_cylinder_arrow_path_endpoint_beta s W X a b z which :=
  (endpoint_beta s (v 4) (v 3) (v 2) (v 1) (v 0) which)[! [z;b;a;X;W]].
Definition canonical_cylinder_arrow_path_endpoint_beta_type s W X a b z which :=
  eqT (canonical_cylinder_arrow_path_endpoint_type s W X a b z which z (id s W X a b z))
    (canonical_cylinder_arrow_path_endpoint s W X a b z which z (id s W X a b z))
    (CanonicalCylinderArrowPathEndpoint.at_center s W X a b z which).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma generic_typed s which :
  derivable [] (j_tm (tel_ctx (params s)) (endpoint_beta s (v 4) (v 3) (v 2) (v 1) (v 0) which)
    (canonical_cylinder_arrow_path_endpoint_beta_type s (v 4) (v 3) (v 2) (v 1) (v 0) which)).
Proof.
  apply (run_sound [] 80 [] _ empty_context).
  destruct s, which.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.


Local Lemma delta_sub rho s W X a b z :
  sub rho (CanonicalCylinderArrowPathEndpoint.delta s W X a b z) =
  CanonicalCylinderArrowPathEndpoint.delta s (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho z).
Proof.
  unfold CanonicalCylinderArrowPathEndpoint.delta, CanonicalCylinderArrowPathEndpoint.T,
    CanonicalCylinderArrowPathEndpoint.B, CanonicalCylinderArrowPathEndpoint.F, CanonicalCylinderArrowPathEndpoint.g,
    constant_result_congruence_beta.
  rewrite SubstitutionContractions.substitute_conb_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel tr_motive tr_tel].
  rewrite subst_eqT, subst_reflT, subst_wk_ty, sub_wk_ambient.
  rewrite (SourceSubstitution.sub_agree (wk 1 (CanonicalCylinderArrowPath.body s W X a b))
    (up_sub 2 rho) (up_sub 1 (up_sub 1 rho)))
    by (intro i; symmetry; apply StructureSourceSubstitution.up_sub_nested).
  rewrite sub_wk_ambient, !subst_instantiated_source.
  unfold CanonicalCylinderArrowPath.body.
  rewrite !CanonicalCylinderArrowPathEndpoint.part_sub, !sub_wk_ambient.
  destruct s; reflexivity.
Qed.

Local Lemma center_sub rho s W X a b z which :
  sub rho (CanonicalCylinderArrowPathEndpoint.at_center s W X a b z which) =
  CanonicalCylinderArrowPathEndpoint.at_center s (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho z) which.
Proof.
  unfold CanonicalCylinderArrowPathEndpoint.at_center, CanonicalCylinderArrowPathEndpoint.after_beta,
    CanonicalCylinderArrowPathEndpoint.target, CanonicalCylinderArrowPathEndpoint.compare_unit,
    CanonicalCylinderArrowPathEndpoint.comparison, CanonicalCylinderArrowPathEndpoint.anchor,
    CanonicalCylinderArrowPathEndpoint.path0, CanonicalCylinderArrowPathEndpoint.rho,
    CanonicalCylinderArrowPathEndpoint.leaf, CanonicalCylinderArrowPathEndpoint.beta,
    CanonicalCylinderArrowPathEndpoint.base, CanonicalCylinderArrowPathEndpoint.value,
    CanonicalCylinderArrowPathEndpoint.eval, CanonicalCylinderArrowPathEndpoint.ap.
  pose proof (fun W X a b p q r h k => eq_refl :
    sub rho (PullbackConeComparison.square_chain W X a b p q r h k) =
    PullbackConeComparison.square_chain (sub rho W) (sub rho X) (sub rho a) (sub rho b)
      (sub rho p) (sub rho q) (sub rho r) (sub rho h) (sub rho k)) as chain_sub.
  assert (higher_sub : forall J m n p q d i,
    sub rho (CylinderEndpointSpanComputation.ap_higher s W J X m n p q d i) =
    CylinderEndpointSpanComputation.ap_higher s (sub rho W) (sub rho J) (sub rho X)
      (sub rho m) (sub rho n) (sub rho p) (sub rho q) (sub rho d) (sub rho i)) by reflexivity.
  rewrite !chain_sub, higher_sub, !CylinderEndpointSpanComputation.equation_substitution, !delta_sub.
  unfold canonical_cylinder_arrow_path, CanonicalCylinderArrowPathEndpoint.id.
  rewrite !constant_result_congruence_substitution.
  unfold CanonicalCylinderArrowPath.body.
  rewrite !CanonicalCylinderArrowPathEndpoint.part_sub, !sub_wk_ambient.
  destruct s, which; reflexivity.
Qed.

Theorem canonical_cylinder_arrow_path_endpoint_beta_typed Σ Γ s W X a b z which :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) ->
  derivable Σ (j_tm Γ (canonical_cylinder_arrow_path_endpoint_beta s W X a b z which)
    (canonical_cylinder_arrow_path_endpoint_beta_type s W X a b z which)).
Proof.
  intros registry Wt Xt atype btype zt.
  pose proof (derivable_registry_extension [] Σ _ (generic_typed s which)) as typed.
  assert (args : derivable Σ (j_sub Γ [z;b;a;X;W] (tel_ctx (params s)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ typed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args typed) as result.
  unfold canonical_cylinder_arrow_path_endpoint_beta.
  unfold canonical_cylinder_arrow_path_endpoint_beta_type in result |- *.
  change (sub_ty _ (eqT _ _ _)) with (sub_ty (at_ [z;b;a;X;W])
    (eqT (canonical_cylinder_arrow_path_endpoint_type s (v 4) (v 3) (v 2) (v 1) (v 0) which (v 0)
      (id s (v 4) (v 3) (v 2) (v 1) (v 0)))
      (canonical_cylinder_arrow_path_endpoint s (v 4) (v 3) (v 2) (v 1) (v 0) which (v 0)
        (id s (v 4) (v 3) (v 2) (v 1) (v 0)))
      (CanonicalCylinderArrowPathEndpoint.at_center s (v 4) (v 3) (v 2) (v 1) (v 0) which))) in result.
  rewrite subst_eqT, CanonicalCylinderArrowPathEndpoint.type_substitution, center_sub in result.
  unfold canonical_cylinder_arrow_path_endpoint, id in *.
  rewrite SourceSubstitution.subst_scoped_macro in result
    by (apply check_tm_scope_sound; destruct s, which; vm_compute; reflexivity).
  rewrite !subst_reflT in result.
  destruct s; exact result.
Qed.
