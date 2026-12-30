(* Compiled by make audit. Each term must have the corresponding statement
   as its type, and the current statements must have no global assumptions. *)
From CaTTExp Require Import Statements.
From CaTTExp.Kernel Require Import Limits.
From CaTTExp.Derived Require Import GroupoidFibration GroupoidFibrationData.
From CaTTExp.Facts Require Import StructuralStatementProofs UniqueTypes.
From CaTTExp.Facts Require Import ArrowEndpointRules ArrowFormation ArrowMoveZero ArrowTelescopeFormation.
From CaTTExp.Facts Require Import BinaryProductFormation FillSymbolFormation ImageSymbolFormation KernelSymbolFormation OpaqueConservativity.

Definition proof_Thm1 : Statements.Thm1 := StructuralStatementProofs.renaming_and_weakening.
Print Assumptions proof_Thm1.

Definition proof_Thm2 : Statements.Thm2 := StructuralStatementProofs.finite_substitution_laws.
Print Assumptions proof_Thm2.

Definition proof_Thm3 : Statements.Thm3 := StructuralStatementProofs.complete_substitution.
Print Assumptions proof_Thm3.

Definition proof_Thm5 : Statements.Thm5 := UniqueTypes.unique_types.
Print Assumptions proof_Thm5.

Definition proof_Thm6_arrow : Statements.Thm6_arrow :=
  conj ArrowFormation.arrow_tensor_formation
  (conj ArrowEndpointRules.arrow_at_end_typed
  (conj ArrowFormation.arrow_at_arrow_typed
  (conj ArrowMoveZero.arrow_move_zero_typed
  (conj ArrowFormation.arrow_higher_move_typed
  (conj ArrowFormation.arrow_move_typed
  (conj ArrowFormation.arrow_rule_formation
  (conj ArrowFormation.arrow_telescope_formation
  (conj ArrowTelescopeFormation.arrow_contraction_point_typing
        ArrowTelescopeFormation.arrow_contraction_beta_formation)))))))).
Print Assumptions proof_Thm6_arrow.

Definition proof_Thm6_prod : Statements.Thm6_prod :=
  conj BinaryProductFormation.product_symbols_formation
       BinaryProductFormation.product_rule_formation.
Print Assumptions proof_Thm6_prod.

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

Definition proof_Thm7 : Statements.Thm7 := StructuralStatementProofs.contraction_no_choices.
Print Assumptions proof_Thm7.

Definition proof_Thm13 : Statements.Thm13 := OpaqueConservativity.opaque_definitions_add_no_power.
Print Assumptions proof_Thm13.

Definition proof_Thm25_groupoid_after : Statements.Thm25_groupoid_after :=
  existT _ (fun v => groupoid_fibration_projection v After)
    (existT _ (fun v => groupoid_fibration_over v After)
      (existT _ (fun v => groupoid_fibration_chi_inverse v After)
        (exist _ (fun v => groupoid_fibration_chi_inverse_comparison v After)
          groupoid_fibration_after_fields_typed))).
Print Assumptions proof_Thm25_groupoid_after.
