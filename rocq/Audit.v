(* Compiled by make audit. Each term must have the corresponding statement
   as its type, and the current statements must have no global assumptions. *)
From CaTTExp Require Import Statements.
From CaTTExp.Kernel Require Import Limits.
From CaTTExp.Checker Require Import CoherenceChoices.
From CaTTExp.Facts Require Import CoherenceDecision InterchangerRefusal KernelDecidable NestedGeometricSC.
From CaTTExp.Derived Require Import ChiPullbackComparisons GroupoidFibrationStructure.
Import ChiPullbackMapComparison ChiPullbackObjectEquality GroupoidFibration GroupoidFibrationData.
From CaTTExp.Facts Require Import FreenessStatementProofs StructuralStatementAudit UniqueTypes.
From CaTTExp.Facts Require Import NamedCoherenceProofs.
From CaTTExp.Facts Require Import StandaloneJudgmentDecision.
From CaTTExp.Facts Require Import ArrowEndpointRules ArrowFormation ArrowMoveZero ArrowTelescopeContext.
From CaTTExp.Facts Require Import BinaryProductEquations BinaryProductFormation FillSymbolFormation ImageSymbolFormation KernelSymbolFormation OpaqueConservativity.
From CaTTExp.Facts Require Import PastingReflexivityReindexing PastingReindexedTyping.
From CaTTExp.Facts Require Import DisplayedPresupposition LiteralPresupposition OrdinaryLastLiftFormation ResultTypeFormation TermFormation.

Definition proof_Thm1 : Statements.Thm1 := StructuralStatementAudit.renaming_and_weakening.
Print Assumptions proof_Thm1.

Definition proof_Thm2 : Statements.Thm2 := StructuralStatementAudit.finite_substitution_laws.
Print Assumptions proof_Thm2.

Definition proof_Thm3 : Statements.Thm3 := StructuralStatementAudit.complete_substitution.
Print Assumptions proof_Thm3.

Definition proof_Thm5 : Statements.Thm5 := UniqueTypes.unique_types.
Print Assumptions proof_Thm5.

Definition proof_Thm6_1 : Statements.Thm6_1 :=
  conj TermFormation.generator_rule_formation ResultTypeFormation.lift_rule_formation.
Print Assumptions proof_Thm6_1.

Definition proof_Thm6_2 : Statements.Thm6_2 :=
  OrdinaryLastLiftFormation.morphism_component_type_formation.
Print Assumptions proof_Thm6_2.

Definition proof_Thm6_3 : Statements.Thm6_3 :=
  conj ResultTypeFormation.morphism_identity_formation OrdinaryLastLiftFormation.lift_points_formation.
Print Assumptions proof_Thm6_3.

Definition proof_Thm6_4 : Statements.Thm6_4 := ResultTypeFormation.telescope_formation.
Print Assumptions proof_Thm6_4.

Definition proof_Thm6_result_types : Statements.Thm6_result_types := ResultTypeFormation.term_rule_formation.
Print Assumptions proof_Thm6_result_types.

Definition proof_Thm4 : Statements.Thm4 :=
  conj ResultTypeFormation.term_presupposition
    (conj
      (conj DisplayedPresupposition.displayed_part_formed DisplayedPresupposition.judgment_part_formed)
      LiteralPresupposition.term_literal_part_formed).
Print Assumptions proof_Thm4.

Definition proof_Thm6_arrow : Statements.Thm6_arrow :=
  conj ArrowFormation.arrow_tensor_formation
  (conj ArrowEndpointRules.arrow_at_end_typed
  (conj ArrowFormation.arrow_at_arrow_typed
  (conj ArrowMoveZero.arrow_move_zero_typed
  (conj ArrowFormation.arrow_higher_move_typed
  (conj ArrowFormation.arrow_move_typed
  (conj ArrowFormation.arrow_rule_formation
  (conj ArrowFormation.arrow_telescope_formation
  (conj ArrowTelescopeContext.arrow_contraction_point_typing
        ArrowTelescopeContext.arrow_contraction_beta_formation)))))))).
Print Assumptions proof_Thm6_arrow.

Definition proof_Thm6_prod : Statements.Thm6_prod :=
  conj BinaryProductFormation.product_symbols_formation
       BinaryProductFormation.product_rule_formation.
Print Assumptions proof_Thm6_prod.

Definition proof_Def20_binary_product_equations : Statements.Def20_binary_product_equations :=
  BinaryProductEquations.binary_product_projection_equations_iff.
Print Assumptions proof_Def20_binary_product_equations.

Definition proof_Thm6_img : Statements.Thm6_img :=
  conj ImageSymbolFormation.image_symbols_formation
       ImageSymbolFormation.image_rule_formation.
Print Assumptions proof_Thm6_img.

Definition proof_Thm6_fill : Statements.Thm6_fill :=
  conj FillSymbolFormation.fill_symbols_formation
       FillSymbolFormation.fill_rule_formation.
Print Assumptions proof_Thm6_fill.

Definition proof_Thm6_6 : Statements.Thm6_6 := KernelSymbolFormation.kernel_symbols_formation.
Print Assumptions proof_Thm6_6.

Definition proof_Thm6 : Statements.Thm6 :=
  conj proof_Thm6_result_types
  (conj proof_Thm6_1
  (conj proof_Thm6_2
  (conj proof_Thm6_3
  (conj proof_Thm6_4
  (conj proof_Thm6_arrow proof_Thm6_6))))).
Print Assumptions proof_Thm6.

Definition proof_Thm7 : Statements.Thm7 := StructuralStatementAudit.contraction_no_choices.
Print Assumptions proof_Thm7.

Definition proof_Thm8 : Statements.Thm8 :=
  conj FreenessStatementProofs.planar_diagram_extension FreenessStatementProofs.recursive_substitution.
Print Assumptions proof_Thm8.

Definition proof_Thm9 : Statements.Thm9 := FreenessStatementProofs.contracted_nested_value.
Print Assumptions proof_Thm9.

Definition proof_Thm10_1_geometric : Statements.Thm10_1_geometric :=
  conj named_object_identity (conj named_piece_identity (conj named_nested_piece_identity
    (conj named_shapeless_total_map (conj named_positive_total_cell named_total_cell_gap_classification)))).
Print Assumptions proof_Thm10_1_geometric.

Definition proof_Thm10_2 : Statements.Thm10_2 := reverse_interchanger_underivable.
Print Assumptions proof_Thm10_2.

Definition proof_Thm11_kernel : Statements.Thm11_kernel :=
  exist _ CoherenceChoices.raw_sc_b CoherenceDecision.raw_sc_b_spec.
Print Assumptions proof_Thm11_kernel.

Definition proof_Thm11_geometric : Statements.Thm11_geometric :=
  exist _ proof_Thm11_kernel NestedGeometricSC.nested_geometric_sc_b_spec.
Print Assumptions proof_Thm11_geometric.

Definition proof_Thm12 : Statements.Thm12 :=
  existT _ KernelDecidable.check_kernel_b
    (exist _ KernelDecidable.infer_kernel
      (conj KernelDecidable.check_kernel_b_spec KernelDecidable.infer_kernel_spec)).
Print Assumptions proof_Thm12.

Definition proof_Thm12_standalone : Statements.Thm12_standalone :=
  existT _ check_pasting_b
    (existT _ check_context_contraction_b
      (existT _ check_telescope_contraction_b
        (existT _ check_multimap_b
          (exist _ check_signature_b
            (conj check_pasting_b_spec
              (conj check_context_contraction_b_spec
                (conj check_telescope_contraction_b_spec
                  (conj check_multimap_b_spec check_signature_b_spec)))))))).
Print Assumptions proof_Thm12_standalone.

Definition proof_Thm13 : Statements.Thm13 := OpaqueConservativity.opaque_definitions_add_no_power.
Print Assumptions proof_Thm13.

Definition proof_Thm14_current : Statements.Thm14_current :=
  (conj proof_Thm1 (conj proof_Thm2 (conj proof_Thm3 (conj proof_Thm4
    (conj proof_Thm5 (conj proof_Thm6 (conj proof_Thm7 (conj proof_Thm8
    (conj proof_Thm9 (conj proof_Thm10_1_geometric proof_Thm10_2))))))))),
   (proof_Thm11_geometric, (proof_Thm12, (proof_Thm12_standalone, proof_Thm13)))).
Print Assumptions proof_Thm14_current.

Local Lemma proof_operation_free_orientation sym :
  Orientation.operation_free_orientation_preservation sym.
Proof.
  repeat split.
  - intros Σ J checked derived. exact (orient_reindexed_derivation Σ sym J checked derived).
  - apply orient_reindexed_term_substitution.
  - apply orient_reindexed_type_substitution.
Qed.

Definition proof_Thm15_operation_free : Statements.Thm15_operation_free :=
  proof_operation_free_orientation Orientation.TotalDual.
Print Assumptions proof_Thm15_operation_free.

Definition proof_Thm16_operation_free : Statements.Thm16_operation_free :=
  proof_operation_free_orientation Orientation.Mirror.
Print Assumptions proof_Thm16_operation_free.

Definition proof_Thm15_opaque : Statements.Thm15_opaque :=
  orient_opaque_preservation Orientation.TotalDual.
Print Assumptions proof_Thm15_opaque.

Definition proof_Thm16_opaque : Statements.Thm16_opaque :=
  orient_opaque_preservation Orientation.Mirror.
Print Assumptions proof_Thm16_opaque.

Definition proof_Thm25_ordinary_chi_pullback : Statements.Thm25_ordinary_chi_pullback :=
  ltac:(exists chosen_chi_pullback_object_equality, chosen_chi_pullback_map_comparison;
    intros Σ Γ v s X G S h registry X_type family S_type;
    cbv zeta; intro h_type;
    exact (conj
      (chosen_chi_pullback_object_equality_typed v s X G Σ Γ S h
        registry X_type family S_type h_type)
      (chosen_chi_pullback_map_comparison_typed v s X G Σ Γ S h
        registry X_type family S_type h_type))).
Print Assumptions proof_Thm25_ordinary_chi_pullback.

Definition proof_Thm25_groupoid_after : Statements.Thm25_groupoid_after :=
  existT _ (fun v => groupoid_fibration_projection v After)
    (existT _ (fun v => groupoid_fibration_over v After)
      (existT _ (fun v => groupoid_fibration_chi_inverse v After)
        (exist _ (fun v => groupoid_fibration_chi_inverse_comparison v After)
          groupoid_fibration_after_fields_typed))).
Print Assumptions proof_Thm25_groupoid_after.
