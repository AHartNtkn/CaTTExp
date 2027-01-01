(* Check the original context judgment using its proved, prepared list of
   declaration types. The executable judgment checker is unchanged. *)
From CaTTExp.Facts Require Import SharedTermSubstitution PreparedOverCellTypes.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19FillerClassifier Def19RecordedTensor Def19FillerRegistry Def19GenericFirstComparison Def19FillerParameters.
From CaTTExp.Facts Require Import KernelDecidable PreparedDeclarationParts
  SharedPullbackSignature.

Local Definition fixture_arguments := Def19FillerRegistry.opaque_filler_arguments.
Local Definition generic_first_w (_ : unit) :=
  compact_filler_first (Def19FillerParameters.f 13) (Def19FillerParameters.x 13)
    (var 12) (var 11) (var 10) (var 9) (var 8) (var 7) (var 6)
    (var 5) (var 4) (var 3) (var 1).

Local Definition prepared_first_type es (w c : prepared_argument) :=
  let '(A, _, i) := declared es in
  let H := view A in
  match target_fam es A with
  | Fam variance s G =>
      let T := PreparedOverCellTypes.over_cell_generic_transport (dim H) variance s H G in
      let V := PreparedOverCellTypes.over_cell_generic_value H G T in
      let args := map prepare_argument (var 0 :: TransportBoundaryRank.transport_boundary_arguments H G (var i)) ++ [w; c] in
      PreparedOverCellTypes.prepared_argument_sub_ty 0 args (eq_fst T V)
  | Val _ => part_ty es (over_cell (original_argument w) (original_argument c) [] None) 0
  end.

Local Lemma prepared_first_type_exact es w c :
  prepared_first_type es w c = nth 1 (prepared_cell_declaration_types_with_arguments es w c) star.
Proof.
  unfold prepared_first_type, prepared_cell_declaration_types_with_arguments.
  destruct (declared es) as [[A annotations] i]. destruct (target_fam es A); reflexivity.
Qed.

Definition prepared_e_stage (_ : unit) stage :=
  let Γ := sg_ctx Def19FillerClassifier.fullness_e ++ Def19TensorShape.terminal_family_context in
  match stage with 0 => j_ctx Γ | _ =>
  let w := prepare_instantiated_argument fixture_arguments (generic_first_w tt) in
  let c := prepare_argument (op (S symbol_count) fixture_arguments) in
  match stage with
  | 1 => j_ty Γ (prepared_first_type Def19FillerClassifier.fullness_e w c)
  | _ =>
    let types := prepared_cell_declaration_types_with_arguments Def19FillerClassifier.fullness_e w c in
    j_ty (nth 1 types star :: Γ) (nth 0 types star)
  end end.

Definition prepared_e_type_premise (_ : unit) stage which :=
  let J := prepared_e_stage tt stage in
  match J with
  | j_ty Γ (cell k g B t u) =>
    match which with
    | 0 => j_ty Γ B
    | 1 => j_tm Γ t B
    | 2 => j_tm Γ u B
    | _ => j_side (s_gap k g B)
    end
  | _ => J
  end.
