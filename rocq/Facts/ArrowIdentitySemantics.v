(* The arrow of an operation-free equality has the geometric identity value. *)
From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import CellChecks ContractedSemanticValues
  ContractionReflexivityTyping IdentityCoherence NestedGeometricSC
  NestedGeometricSCDefinitions ObjectArrowTyping OperationFreeTyping PieceFillers
  PlanarImageFunctor PlanarImageRows PlanarMapSubstitution PlanarMapValues
  PlanarSemanticAction PlanarSemanticDiagram RepresentedValueRows ResultTypeFormation
  TypedAssignedValues TypedEqualityTowers TypedPieceCertificate TypedPieceFrames
  TypedPlanarAssignment TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Section Identities.
Context (Σ : list opaque) (Γ : list ty) (T : tree)
  (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (names : Permutation (tree_vars T) xs) (checked : definitions_ok Σ).

Local Lemma pasted : pasting D xs.
Proof. now exists T. Qed.

Local Lemma directed_identity_top g B l r t :
  SC D xs (cell Eq g B l r) ->
  derivable Σ (j_tm Γ t (cell To g B l r)) -> operation_free t ->
  operation_free l -> operation_free r ->
  value_of D xs t [].
Proof.
  intros [identity equal] typed free free_l free_r.
  destruct (typed_operation_free_assigned_value Σ Γ t _ checked pasted typed free)
    as (z & assigned & ins & out & a & b & _ & left & right & (_ & _ & allowed & balance)).
  destruct (reflexivity_cell_premises Σ Γ To g B l r
    (Logic.proj2 (term_presupposition Σ Γ t _ checked typed))) as (_ & typed_l & typed_r & _).
  assert (same : Permutation a b).
  { inversion equal as [| |? ? ? ? ? ? u v va vb equivalent]; subst.
    transitivity u.
    - exact (typed_operation_free_value_unique Σ Γ l B D xs a u checked typed_l free_l left va).
    - etransitivity; [exact equivalent|].
      exact (typed_operation_free_value_unique Σ Γ r B D xs v b checked typed_r free_r vb right). }
  assert (zero : Permutation (part D false z) (part D true z)).
  { eapply Permutation_app_inv_r with (l := b).
    etransitivity; [|exact balance]. apply Permutation_app_head. now symmetry. }
  pose proof (positive_chain_zero_boundary D xs g ins out _ z (seq_NoDup _ _) pasted allowed zero) as ->.
  now apply assigned_value_is_value.
Qed.

Local Lemma identity_piece_nested_rows g B l r t C cut bound
    (x y : connected_piece_cells D T ambient C cut g bound (levels B)) :
  derivable Σ (j_tm Γ t (cell To g B l r)) -> operation_free t ->
  operation_free_ty (cell To g B l r) ->
  base_of (view B) = Some (map var (tree_inputs C), var (root C)) ->
  value_of D xs l (PlanarRowReadout.kernel_top D T C ambient cut g bound _ x) ->
  value_of D xs r (PlanarRowReadout.kernel_top D T C ambient cut g bound _ y) ->
  piece_lower_boundary Γ T C ambient cut g bound B x ->
  piece_lower_boundary Γ T C ambient cut g bound B y ->
  piece_cell_equal D C (Logic.proj1 (connected_subtree_properties D T C cut) ambient)
    g bound (levels B) x y ->
  value_of D xs t [] ->
  nested_endpoint Γ T ambient t
    (semantic_piece_row D T C ambient cut g bound (S (levels B))
      (planar_piece_identity D T C ambient cut g bound (levels B) x)).
Proof.
  intros typed free free_type profile left right lower_l lower_r equal raw.
  destruct (connected_piece_identity_the_cell D T C ambient cut xs names (seq_NoDup _ _) g bound
    (levels B) x y B l r equal profile eq_refl left right) as (fills & _ & empty & _).
  set (identity := planar_piece_identity D T C ambient cut g bound (levels B) x).
  change (PlanarRowReadout.kernel_top D T C ambient cut g bound (S (levels B)) identity = []) in empty.
  assert (certificate : certified_piece_value Γ T C ambient cut g bound (cell To g B l r) t identity).
  { split.
    - change (value_of D xs t (PlanarRowReadout.kernel_top D T C ambient cut g bound (S (levels B)) identity)).
      rewrite empty. exact raw.
    - split; [reflexivity|]. exists x, y. tauto. }
  eapply NestedGeometricSC.nested_endpoint_of_representation with
    (represented := represented_directed Γ T ambient t g B l r C cut bound identity profile certificate);
    try eassumption.
  apply represented_directed_rows. reflexivity.
Qed.

Definition directed_identity_rows g B l r t : Prop :=
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells D T ambient C cut g bound (levels B)),
    equality_piece_values Γ T C ambient cut g bound B l r (levels B) x y /\
    piece_cell_equal D C (Logic.proj1 (connected_subtree_properties D T C cut) ambient)
      g bound (levels B) x y /\
    nested_endpoint Γ T ambient t
      (semantic_piece_row D T C ambient cut g bound (S (levels B))
        (planar_piece_identity D T C ambient cut g bound (levels B) x)).

Local Lemma typed_directed_identity_nested_rows h g B l r c t :
  derivable Σ (j_tm Γ c (cell Eq h B l r)) -> operation_free c ->
  derivable Σ (j_tm Γ t (cell To g B l r)) -> operation_free t ->
  directed_identity_rows g B l r t.
Proof.
  intros typed_c free_c typed free.
  pose proof (ContractedSemanticValues.operation_free_typed_type Σ Γ t _
    (TypedPlanarAssignment.pasting_context_operation_free Γ pasted) typed free) as free_type.
  inversion free_type as [| |? ? ? ? ? free_B free_l free_r]; subst.
  destruct (reflexivity_cell_premises Σ Γ To g B l r
    (Logic.proj2 (term_presupposition Σ Γ t _ checked typed)))
    as (formed_B & typed_l & typed_r & directed_side & gap).
  assert (nonstar : B <> star).
  { intro shape. subst B. destruct gap as [impossible _]. discriminate. }
  assert (formed_eq : derivable Σ (j_ty Γ (cell Eq g B l r))).
  { apply reflexivity_cell_formation; try assumption.
    split; [discriminate|]. destruct B; [contradiction|exact gap|exact gap]. }
  assert (same : SC D xs (cell Eq g B l r)).
  { destruct (typed_equality_inhabitant_implies_SC Σ Γ h B l r c
      checked pasted typed_c free_c free_l) as [identity equal].
    inversion equal; subst. exists []. eapply one_eq; eassumption. }
  pose proof (directed_identity_top g B l r t same typed free free_l free_r) as raw.
  destruct (typed_equality_tower_piece_values Σ Γ T ambient names checked B nonstar g l r
    formed_eq (free_cell Eq g B l r free_B free_l free_r))
    as (C & cut & bound & n & x & y & values & comparison).
  pose proof (Logic.proj1 comparison same) as equal.
  clear comparison.
  remember B as A eqn:shape in values.
  pose proof values as endpoints.
  specialize (directed_side eq_refl).
  destruct values as
    [l' r' x' y' left right|
    B' a b l' r' x' y' profile lower_l lower_r left right|
    |]; subst B; try solve [cbn [directed] in directed_side; intuition discriminate].
  - exists C, cut, bound, x', y'. split; [exact endpoints|]. split; [exact equal|].
    eapply identity_piece_nested_rows; try eassumption; try reflexivity; exact I.
  - exists C, cut, bound, x', y'. split; [exact endpoints|]. split; [exact equal|].
    eapply identity_piece_nested_rows; eassumption.
Qed.

Theorem typed_arrow_in_directed_identity g H l r c :
  derivable Σ (j_tm Γ c (eq_ H l r)) -> operation_free c ->
  derivable Σ (j_tm Γ (arrow_in g H l r c) (cell To g (ty_of H) l r)) ->
  operation_free (arrow_in g H l r c) ->
  directed_identity_rows g (ty_of H) l r (arrow_in g H l r c).
Proof. exact (typed_directed_identity_nested_rows (gap_of H) g (ty_of H) l r c (arrow_in g H l r c)). Qed.

Corollary typed_arrow_of_directed_identity H l r c :
  derivable Σ (j_tm Γ c (eq_ H l r)) -> operation_free c ->
  derivable Σ (j_tm Γ (arrow_of H l r c) (to_ H l r)) ->
  operation_free (arrow_of H l r c) ->
  directed_identity_rows (gap_of H) (ty_of H) l r (arrow_of H l r c).
Proof. exact (typed_arrow_in_directed_identity (gap_of H) H l r c). Qed.

Theorem typed_object_arrow_in_identity g X Y c :
  derivable Σ (j_tm Γ c (cell Eq 0 star X Y)) -> operation_free c ->
  operation_free X -> operation_free Y ->
  exists x (cut : connected_subtree (Edge x) T),
    X = var x /\ Y = var x /\
    nested_endpoint Γ T ambient (arrow_in g (Hom None 0 []) X Y c)
      (point_rows (planar_map_chain D T [x] x (planar_edge_map D T x cut))).
Proof.
  intros typed_c free_c free_X free_Y.
  destruct (reflexivity_cell_premises Σ Γ Eq 0 star X Y
    (Logic.proj2 (term_presupposition Σ Γ c _ checked typed_c))) as (_ & left & right & _).
  destruct (typed_object_SC_iff_equal_names Σ Γ 0 X Y left right free_X free_Y)
    as (x & y & -> & -> & _ & _ & same).
  pose proof (typed_equality_inhabitant_implies_SC Σ Γ 0 star (var x) (var y) c
    checked pasted typed_c free_c free_X) as accepted.
  apply same in accepted. subst x.
  pose proof (object_arrow_typed Σ Γ (var y) (var y) c left right typed_c) as typed.
  change (derivable Σ (j_tm Γ (arrow_in g (Hom None 0 []) (var y) (var y) c) (maps [var y] (var y)))) in typed.
  set (t := arrow_in g (Hom None 0 []) (var y) (var y) c) in *.
  assert (free : operation_free t) by (unfold t, arrow_in, gencoh; cbn; repeat constructor; assumption).
  destruct (typed_operation_free_assigned_value Σ Γ t _ checked pasted typed free)
    as (z & assigned & ins & out & inputs & output & is_map_z).
  change (map var [y] = map var ins) in inputs.
  apply PlanarMapSubstitution.map_var_names_injective in inputs. subst ins.
  injection output as <-.
  destruct (typed_variable_lookup Σ Γ y star right) as (bound & object).
  assert (declared : In y xs) by (apply in_seq; lia).
  pose proof (planar_declared_object_edge D T xs y ambient names (seq_NoDup _ _) declared object) as cut.
  pose proof (object_identity_the_cell D xs y (seq_NoDup _ _) pasted declared object) as template.
  assert (reads : Permutation [GE y] z).
  { inversion template as [? ? inputs ? ? [_ unique]| |]; subst.
    match goal with
    | H : map var inputs = [var y] |- _ =>
        change (map var inputs = map var [y]) in H;
        apply PlanarMapSubstitution.map_var_names_injective in H; subst inputs
    end.
    now apply unique. }
  apply Permutation_length_1_inv in reads as ->.
  assert (evaluated : value_of D xs t (planar_map_chain D T [y] y (planar_edge_map D T y cut))).
  { now apply assigned_value_is_value. }
  exists y, cut. split; [reflexivity|]. split; [reflexivity|].
  eapply NestedGeometricSC.nested_endpoint_of_representation with
    (represented := represented_map Γ T ambient t [y] y (planar_edge_map D T y cut) evaluated);
    try eassumption.
  - repeat constructor.
  - apply represented_map_rows. reflexivity.
Qed.
Corollary typed_object_arrow_of_identity X Y c :
  derivable Σ (j_tm Γ c (cell Eq 0 star X Y)) -> operation_free c ->
  operation_free X -> operation_free Y ->
  exists x (cut : connected_subtree (Edge x) T),
    X = var x /\ Y = var x /\
    nested_endpoint Γ T ambient (arrow_of (Hom None 0 []) X Y c)
      (point_rows (planar_map_chain D T [x] x (planar_edge_map D T x cut))).
Proof. exact (typed_object_arrow_in_identity 0 X Y c). Qed.
End Identities.
