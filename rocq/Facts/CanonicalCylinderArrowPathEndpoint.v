(* A canonical cylinder arrow path follows the canonical endpoint βs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderArrowPath CanonicalCylinderEndpointNormalization CoherenceSound
  ContractionReflexivityTyping CylinderEndpointProjection CylinderEndpointSpanComputation
  CylinderEvaluationPostcomposition CylinderEquationAnchoredReconstruction EqualityActionComputation EqualityPointElimination
  PullbackConeComparison RunSound UnaryArrowTransport UnaryCanonicalCylinder DirectedPullbackCylinder.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution PasteSubstitution Presupposition SourceSubstitution
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Section Endpoint.
Context (s : side) (W X a b z : tm) (which : bool).
Local Definition eval m := CylinderEndpointProjection.evaluate s W I_ X m (Iend which).
Local Definition ap m n p := CylinderEndpointProjection.evaluated_equation s W I_ X m n p (Iend which).
Local Definition value u := unary_cylinder_part s W X a b u 0.
Local Definition path := canonical_cylinder_arrow_path s W X a b z.
Local Definition leaf := if which then b else a.
Local Definition beta u := unary_cylinder_part s W X a b u (if which then 2 else 1).
Local Definition target u :=
  cylinder_endpoint_chain W X (eval (value z)) leaf (eval (value u))
    (beta z) (reverse_map_equality W X (eval (value u)) leaf (beta u)).
Definition canonical_cylinder_arrow_path_endpoint_type u h :=
  eqq W X (eval (value z)) (eval (value u)) (ap (value z) (value u) (path u h)) (target u).
End Endpoint.

Local Definition center_params :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3)].
Local Definition center_type W X a b p := eqq W X a a (reflT (mapT W X) a)
  (cylinder_endpoint_chain W X a b a p (reverse_map_equality W X a b p)).
Local Definition center_fill W X a b p :=
  gencoh center_params (center_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W;X;a;b;p].

Section Compute.
Context (s : side) (W X a b z : tm) (which : bool).
Local Definition T := cellT s W X a b.
Local Definition B := maps (cylinder_inputs s W) X.
Local Definition g := gap_at s.
Local Definition id := refl (inverse_hom g T) z.
Local Definition F := CanonicalCylinderArrowPath.body s W X a b.
Local Definition base := value s W X a b z.
Local Definition rho := reflT B base.
Local Definition path0 := canonical_cylinder_arrow_path s W X a b z z id.
Local Definition delta := constant_result_congruence_beta g T B F z.
Local Definition anchor := eval s W X which base.
Local Definition after_beta := ap s W X which base base rho.
Local Definition comparison :=
  CylinderEndpointSpanComputation.ap_higher s W I_ X base base path0 rho delta (Iend which).
Local Definition compare_unit :=
  CanonicalCylinderEndpointNormalization.ap_refl s W I_ X base (Iend which).
Local Definition at_center :=
  PullbackConeComparison.square_chain W X anchor anchor (ap s W X which base base path0) after_beta
    (target s W X a b z which z) comparison
    (PullbackConeComparison.square_chain W X anchor anchor after_beta (reflT (mapT W X) anchor)
      (target s W X a b z which z) compare_unit
      (center_fill W X anchor (leaf a b which) (beta s W X a b which z))).
Local Definition motive :=
  canonical_cylinder_arrow_path_endpoint_type s (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b) (wk 2 z)
    which (v 1) (v 0).
Local Definition endpoint_template u h :=
  con (ordinary_motive (ePt true g T z)) motive at_center [h;u].
End Compute.

Local Definition params s :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);cellT s (v 0) (v 1) (v 2) (v 3);
   cellT s (v 0) (v 1) (v 2) (v 3);
   eqT (cellT s (v 0) (v 1) (v 2) (v 3)) (v 4) (v 5)].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.
Local Lemma endpoint_template_typed s which :
  derivable [] (j_tm (tel_ctx (params s))
    (endpoint_template s (v 6) (v 5) (v 4) (v 3) (v 2) which (v 1) (v 0))
    (canonical_cylinder_arrow_path_endpoint_type s (v 6) (v 5) (v 4) (v 3) (v 2) which (v 1) (v 0))).
Proof.
  apply (run_sound [] 80 [] _ empty_context).
  destruct s, which.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Local Lemma part_sub rho s W X a b z k :
  sub rho (unary_cylinder_part s W X a b z k) =
  unary_cylinder_part s (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho z) k.
Proof. now destruct s. Qed.

Local Lemma type_substitution rho s W X a b z which u h :
  sub_ty rho (canonical_cylinder_arrow_path_endpoint_type s W X a b z which u h) =
  canonical_cylinder_arrow_path_endpoint_type s (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho z) which (sub rho u) (sub rho h).
Proof.
  unfold canonical_cylinder_arrow_path_endpoint_type, eval, ap, value, target, leaf, beta, path,
    canonical_cylinder_arrow_path.
  rewrite subst_eqq.
  rewrite CylinderEndpointSpanComputation.equation_substitution, constant_result_congruence_substitution.
  rewrite CylinderEquationAnchoredReconstruction.chain_sub, reverse_map_equality_substitution.
  rewrite !CylinderEndpointSpanComputation.endpoint_substitution, !part_sub.
  unfold CanonicalCylinderArrowPath.body. rewrite part_sub, !sub_wk_ambient.
  destruct s, which; reflexivity.
Qed.

Definition canonical_cylinder_arrow_path_endpoint s W X a b z which u h :=
  (endpoint_template s (v 6) (v 5) (v 4) (v 3) (v 2) which (v 1) (v 0))[! [h;u;z;b;a;X;W]].

Theorem canonical_cylinder_arrow_path_endpoint_typed Σ Γ s W X a b z which u h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ z (cellT s W X a b)) ->
  derivable Σ (j_tm Γ u (cellT s W X a b)) ->
  derivable Σ (j_tm Γ h (eqT (cellT s W X a b) z u)) ->
  derivable Σ (j_tm Γ (canonical_cylinder_arrow_path_endpoint s W X a b z which u h)
    (canonical_cylinder_arrow_path_endpoint_type s W X a b z which u h)).
Proof.
  intros registry Wt Xt atype bt zt ut ht.
  pose proof (derivable_registry_extension [] Σ _ (endpoint_template_typed s which)) as typed.
  assert (args : derivable Σ (j_sub Γ [h;u;z;b;a;X;W] (tel_ctx (params s)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ typed)|].
    destruct s; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt). }
  pose proof (substitute_complete_term Σ registry _ _ _ _ _ args typed) as result.
  unfold canonical_cylinder_arrow_path_endpoint.
  now rewrite type_substitution in result.
Qed.
