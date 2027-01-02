From CaTTExp.Facts Require Import CylinderEquationWhiskReadoutModel.
From CaTTExp.Facts Require Import CylinderEquationWhiskReadoutCheck.
(* The directed observation of the specified binary square, in the posted S frame. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound DirectedPostcompositionEquality FibrationUnaryWhiskering
  CylinderMoveForwardConverse CylinderEndpointPostcompositionCoherences CylinderEndpointProjection CylinderEquationEvaluation CylinderEvaluationComparison
  CylinderEvaluationPostcomposition CylinderPostcomposition CylinderMoveLaws CylinderEndpointConjugationCancellation DirectedArrowEquality
  DirectedPullbackCylinder EqualityTelescopeFormation ProductProjectionTyping ContractionReflexivityTyping Presupposition ResultTypeFormation RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Import ListNotations.
Local Abbreviation v := var.
Module M := CylinderEquationWhiskReadoutModel.
Local Lemma model_typed s : derivable [] (j_ty (tel_ctx (M.parameters s)) (M.template s)).
Proof.
  unfold M.template, M.visible_type.
  apply equality_type_formation_at_last_gap; [|apply M.model_native|apply CylinderEquationWhiskReadoutCheck.model_comparison].
  exact (Logic.proj2 (term_presupposition _ _ _ _ ltac:(constructor) (M.model_native s))).
Qed.
Definition cylinder_equation_whisk_readout_type s W J U X m p q h i j arrow :=
  (M.template s)[^ [arrow; j; i; h; q; p; m; X; U; J; W]].
Theorem cylinder_equation_whisk_readout_typed Σ Γ s W J U X m p q h i j arrow :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ J star) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps (CylinderEndpointProjection.shape s W J) U)) ->
  derivable Σ (j_tm Γ p (mapT U X)) -> derivable Σ (j_tm Γ q (mapT U X)) ->
  derivable Σ (j_tm Γ h (eqm U X p q)) ->
  derivable Σ (j_tm Γ i (maps [] J)) -> derivable Σ (j_tm Γ j (maps [] J)) ->
  derivable Σ (j_tm Γ arrow (cell To 0 (maps [] J) i j)) ->
  derivable Σ (j_tm Γ (M.cylinder_equation_whisk_readout s W J U X m p q h i j arrow)
    (cylinder_equation_whisk_readout_type s W J U X m p q h i j arrow)).
Proof.
  intros Wt Jt Ut Xt mt pt qt ht it jt arrow_t.
  unfold M.cylinder_equation_whisk_readout, cylinder_equation_whisk_readout_type.
  apply reflexivity_apply_coherence.
  - exact (derivable_registry_extension [] Σ _ (model_typed s)).
  - exact (M.model_coherence s).
  - apply substitution_iff. split; [exact (type_context _ _ _ (derivable_registry_extension [] Σ _ (model_typed s)))|].
    apply arguments_ext_iff; split; [|exact arrow_t].
    apply arguments_ext_iff; split; [|exact jt].
    apply arguments_ext_iff; split; [|exact it].
    apply arguments_ext_iff; split; [|exact ht].
    apply arguments_ext_iff; split; [|exact qt].
    apply arguments_ext_iff; split; [|exact pt].
    apply arguments_ext_iff; split; [|destruct s; exact mt].
    apply arguments_ext_iff; split; [|exact Xt].
    apply arguments_ext_iff; split; [|exact Ut].
    apply arguments_ext_iff; split; [|exact Jt].
    apply arguments_ext_iff; split; [|exact Wt].
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).

Qed.
