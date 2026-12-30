(* Read complete transported values, including the carriers of identities. *)
From Stdlib Require Import Arith.PeanoNat Arith.Peano_dec Lists.List Sorting.Permutation Logic.Eqdep_dec.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import NestedSemanticRowFacts.
From CaTTExp.Facts Require Export NestedSemanticValueDefinitions.
From CaTTExp.FreeStructure Require Import Nu NuStrictMaps PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import AssignmentSemanticDiagram CoherenceDomain ContractedSemanticValues ContractionValueAlignment ContractionValueExistence KernelPieces
  ImageAssociativity MapPreservingImageAssignment PieceFillers PlanarCellImage PlanarImageFunctor PlanarImageRows PlanarMapSubstitution
  PlanarMapValues PlanarRenamingAssignment PlanarSemanticAction PlanarSemanticDiagram PlanarStructureMaps
  PlanarStructureCorollaSeeds PlanarUniformAction PlanarTypingProofs RepresentedValueRows
  SemanticTemplateBoundary SemanticTemplateTransport SemanticTemplateValues SemanticValueSubstitution
  TypedAssignedValues TypedCoherenceBoundary TypedEqualityTowers TypedPieceCertificate TypedPieceFrames
  TypedSemanticCoherenceValue TypedTemplateBoundaryAssignment ValueImageSubstitution.
Import ListNotations.

Section RepresentedCut.
Context (Γ : list ty) (U : tree) (target : planar (tyat Γ) U).

Theorem represented_value_cut_exists t A z (represented : represented_term_value Γ U target t A z) :
  exists V, represented_value_cut Γ U target t A z represented V.
Proof. destruct represented; eexists; constructor. Qed.
End RepresentedCut.

Local Lemma generator_profiles D xs :
  (forall G ins out, piece D xs G ins out -> forall ins' out',
    piece D xs G ins' out' -> ins = ins' /\ out = out') /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> forall ins' outs',
    pieces D xs Gs ins' outs' -> ins = ins' /\ outs = outs').
Proof.
  apply piece_pieces_ind.
  - intros X _ _ ins out shape. inversion shape. auto.
  - intros c ins out Gs terms _ _ base _ shape IH ins' out' profile.
    inversion profile as [|? ins0 ? ? ? _ _ base' _ shape']; subst.
    rewrite base in base'. injection base' as same_i <-.
    apply PlanarMapSubstitution.map_var_names_injective in same_i. subst ins0.
    destruct (IH ins' ins shape') as [-> _]. auto.
  - intros ins outs shape. inversion shape. auto.
  - intros G Gs ins ins' out outs shape IH shapes IHs terms outputs other.
    inversion other as [|? ? tail rest head ys of_head of_tail]; subst.
    destruct (IH _ _ of_head) as [-> ->]. destruct (IHs _ _ of_tail) as [-> ->]. auto.
Qed.

Section Compare.
Context (Δ Γ : list ty) (T U : tree)
  (ambient : planar (tyat Δ) T) (target : planar (tyat Γ) U)
  (declared : Permutation (tree_vars T) (seq 0 (length Δ)))
  (names : Permutation (tree_vars U) (seq 0 (length Γ))) (rho : nat -> nat).
Local Abbreviation D := (tyat Δ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Δ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation distinct := (seq_NoDup _ 0).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names) distinct).
Context (F : planar_structure_map D E T U ambient target en rho).
Local Abbreviation transport := (semantic_template_transport Δ E T U ambient target ys names distinct rho F).
Local Abbreviation result_rows := (transported_template_result_rows Δ Γ T U ambient target names rho F).
Context (v : nat -> list gcell)
  (object_images : forall X, In X xs -> D X = star -> v X = [GE (rho X)])
  (graph_rows : forall S V cut cut' g bound bound' n x y,
    planar_cut_image U S V rho ->
    structure_map_pieces D E T U ambient target en rho F S V cut cut' g bound bound' n x y ->
    planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y).

(* A map chain determines its ordered profile. *)
Local Lemma same_map_profile ins out ins' out' a b :
  is_map E ys ins out a -> is_map E ys ins' out' b ->
  Permutation a b -> ins = ins' /\ out = out'.
Proof.
  intros (G & -> & G_piece & _) (H & -> & H_piece & _) same.
  apply Permutation_length_1_inv in same. injection same as <-.
  exact ((Logic.proj1 (generator_profiles E ys)) H ins out G_piece ins' out' H_piece).
Qed.

Local Lemma object_identity_readout R cut g bound A t u n
    (x y : connected_piece_cells E U target R cut g bound n) l r :
  equality_piece_values Γ U R target cut g bound A t u n x y ->
  A = cell Eq g star l r ->
  exists Y, l = var Y /\ r = var Y /\ R = Edge Y /\
    value_of E ys (var Y) [GE Y] /\
    forall i side, Permutation (semantic_piece_row E U R target cut g bound n x i side)
      (point_rows [GE Y] i side).
Proof.
  intros values. destruct values as [| |Y t u edge shape gap object edge_top left right|B a b t u n x y previous _ _ _];
    intro type; try discriminate.
  - inversion type; subst l r. exists Y. split; [reflexivity|]. split; [reflexivity|].
    split; [exact shape|]. split; [exact object|].
    intros [|i] side.
    + unfold point_rows. rewrite <- edge_top. apply piece_point_row_permutation.
    + unfold point_rows. now rewrite piece_point_positive_row_empty.
  - inversion type; subst B. inversion previous.
Qed.

Local Lemma higher_identity_readout R cut g bound A t u n
    (x y : connected_piece_cells E U target R cut g bound n) B l r :
  B <> star ->
  equality_piece_values Γ U R target cut g bound A t u n x y ->
  A = cell Eq g B l r ->
  exists m (a b : connected_piece_cells E U target R cut g bound m),
    equality_piece_values Γ U R target cut g bound B l r m a b /\
    forall i side, Permutation (semantic_piece_row E U R target cut g bound n x i side)
      (semantic_piece_row E U R target cut g bound (Datatypes.S m)
        (planar_piece_identity E U R target cut g bound m a) i side).
Proof.
  intros nonobject values.
  destruct values as [| |Y t u edge shape gap object edge_top left right|C a b t u m x y previous _ _ _];
    intro type; try discriminate.
  - inversion type; subst B; contradiction.
  - inversion type; subst C a b. exists m, x, y. split; [exact previous|].
    intros i side. reflexivity.
Qed.

Local Lemma target_zero_row_is_map R cut g bound n
    (x : connected_piece_cells E U target R cut g bound n) :
  is_map E ys (tree_inputs R) (root R)
    (semantic_piece_row E U R target cut g bound n x 0 false).
Proof.
  pose proof (piece_point_chain_sound E U R target cut ys names distinct g bound
    (planar_piece_face E U R target cut g bound n 0 false x)) as found.
  change (is_map E ys (tree_inputs R) (root R)
    (semantic_piece_row E U R target cut g bound 0
      (planar_piece_face E U R target cut g bound n 0 false x) 0 false)) in found.
  rewrite planar_piece_face_row in found. exact found.
Qed.

Local Lemma target_rows_determine_tree V R cut cut' g h bound bound' n m
    (y : connected_piece_cells E U target V cut g bound n)
    (a : connected_piece_cells E U target R cut' h bound' m) :
  Permutation (semantic_piece_row E U R target cut' h bound' m a 0 false)
    (semantic_piece_row E U V target cut g bound n y 0 false) ->
  V = R.
Proof.
  intro same.
  destruct (same_map_profile _ _ _ _ _ _ (target_zero_row_is_map R cut' h bound' m a)
    (target_zero_row_is_map V cut g bound n y) same) as [inputs output].
  apply (connected_subtree_inputs_unique U V R en cut cut'); congruence.
Qed.

Local Lemma equality_values_nonobject K P R (p : planar (tyat K) P) cut g bound A l r n x y :
  equality_piece_values K P R p cut g bound A l r n x y -> A <> star.
Proof. destruct 1; discriminate. Qed.

Local Lemma equality_values_cell_gap K P R (p : planar (tyat K) P) cut g bound A l r n x y k h B a b :
  equality_piece_values K P R p cut g bound A l r n x y ->
  A = cell k h B a b -> h = g.
Proof. destruct 1; congruence. Qed.

Local Lemma equality_values_map_degree K P R (p : planar (tyat K) P) cut g bound A l r n x y ins out :
  equality_piece_values K P R p cut g bound A l r n x y ->
  A = maps ins out -> n = 0.
Proof. destruct 1; congruence. Qed.

(* At degree zero a map does not depend on the gap used to read it. *)
Local Lemma template_map_endpoint_rows S R cut cut' g h bound bound' n m
    (x : connected_piece_cells D T ambient S cut g bound n)
    (a : connected_piece_cells E U target R cut' h bound' m) l l' :
  n = 0 -> m = 0 ->
  value_of D xs l (PlanarRowReadout.kernel_top D T S ambient cut g bound n x) ->
  value_of E ys l' (PlanarRowReadout.kernel_top E U R target cut' h bound' m a) ->
  template_value_image Δ Γ v l l' ->
  forall i side, Permutation (semantic_piece_row E U R target cut' h bound' m a i side)
    (flat_map (image v) (semantic_piece_row D T S ambient cut g bound n x i side)).
Proof.
  intros -> -> left right images [|i] side.
  - etransitivity; [apply piece_point_row_permutation|].
    etransitivity; [exact (images _ _ left right)|].
    apply Permutation_flat_map. symmetry. apply piece_point_row_permutation.
  - now rewrite !piece_point_positive_row_empty.
Qed.

Local Lemma template_identity_anchor_rows S R cut cut' g h bound bound' B C l r l' r' n m
    (x y : connected_piece_cells D T ambient S cut g bound n)
    (a b : connected_piece_cells E U target R cut' h bound' m) :
  equality_piece_values Δ T S ambient cut g bound B l r n x y ->
  equality_piece_values Γ U R target cut' h bound' C l' r' m a b ->
  template_annotation_image Δ Γ v B C ->
  template_value_image Δ Γ v l l' ->
  template_value_image Δ Γ v r r' ->
  m = n /\ forall i side, Permutation (semantic_piece_row E U R target cut' h bound' m a i side)
    (flat_map (image v) (semantic_piece_row D T S ambient cut g bound n x i side)).
Proof.
  intros source target_values image_type left right.
  destruct B as [|ins out|k gap B p q].
  - exfalso. eapply equality_values_nonobject; [exact source|reflexivity].
  - destruct C as [|ins' out'|]; try contradiction.
    assert (source_degree : n = 0) by (eapply equality_values_map_degree; [exact source|reflexivity]).
    assert (target_degree : m = 0) by (eapply equality_values_map_degree; [exact target_values|reflexivity]).
    destruct (equality_piece_values_raw Δ T S ambient cut g bound _ _ _ _ _ _ source) as [source_l _].
    destruct (equality_piece_values_raw Γ U R target cut' h bound' _ _ _ _ _ _ target_values) as [target_l _].
    split; [congruence|].
    exact (template_map_endpoint_rows S R cut cut' g h bound bound' n m x a l l'
      source_degree target_degree source_l target_l left).
  - destruct C as [| |k' gap' C p' q']; try contradiction.
    assert (same_gap : gap = gap') by exact (Logic.proj1 (Logic.proj2 image_type)).
    assert (source_gap : gap = g) by
      (eapply equality_values_cell_gap; [exact source|reflexivity]).
    assert (target_gap : gap' = h) by
      (eapply equality_values_cell_gap; [exact target_values|reflexivity]).
    subst gap gap' h.
    destruct (template_equality_rows Δ Γ v T U S R ambient target cut cut' g bound bound' _ _ _ _ _ _ source
        _ _ _ _ _ _ target_values image_type left right) as (dimension & rows & _).
    now split.
Qed.

Theorem fixed_transport_agrees_with_representation t A A' z w
    (selected : transport A z w) raw
    (represented : represented_term_value Γ U target t A' raw) V rows :
  result_rows A z w selected V rows ->
  template_annotation_image Δ Γ v A A' ->
  (forall q, value_of E ys t q -> Permutation q w) ->
  represented_value_cut Γ U target t A' raw represented V /\
    represented_value_rows Γ U target t A' raw represented rows.
Proof.
  intros exact_rows.
  destruct exact_rows as [ins out f h unique acted
    |B l r g S V cut cut' bound bound' left right x y chosen profile acted
    |g X cut cut' source_declared object acted
    |h B l r g S V cut cut' bound bound' n x right y equality equal profile acted];
  destruct represented as [Y target_declared Y_object
    |u input output f' value
    |u h' B' l' r' W other_cut other_bound y' target_profile certificate
    |u h' B' l' r' W other_cut other_bound m a b witness];
    intros annotation read; try contradiction;
    try solve [let impossible := fresh in pose proof (Logic.proj1 annotation) as impossible; discriminate].
  - pose proof (read _ value) as maps.
    destruct (same_map_profile _ _ _ _ _ _
      (planar_map_chain_sound E U target ys names _ _ f')
      (planar_map_chain_sound E U target ys names _ _ h) maps) as [same_input same_output].
    assert (same_tree : planar_map_tree h = planar_map_tree f').
    { apply (connected_subtree_inputs_unique U _ _ en (planar_map_connected h) (planar_map_connected f')).
      - rewrite !planar_map_output. congruence.
      - rewrite !planar_map_inputs. congruence. }
    split.
    + rewrite same_tree. apply represented_map_cut.
    + apply represented_map_rows. intros [|i] side; [exact maps|reflexivity].
  - assert (same_gap : g = h') by exact (Logic.proj1 (Logic.proj2 annotation)). subst h'.
    pose proof chosen as source_certificate.
    destruct source_certificate as (_ & left_value & right_value & lower_l & lower_r & filling & _).
    pose proof (Logic.proj1 certificate) as raw_value.
    pose proof (Logic.proj2 certificate) as faces.
    assert (source_faces : piece_lower_boundary Δ T S ambient cut g bound (cell To g B l r) x).
    { split; [reflexivity|]. exists left, right. tauto. }
    pose proof (graph_rows S V cut cut' g bound bound' _ x y profile acted) as mapped.
    assert (rows : forall i side, Permutation
      (semantic_piece_row E U W target other_cut g other_bound _ y' i side)
      (semantic_piece_row E U V target cut' g bound' _ y i side)).
    { intros i side. transitivity
        (flat_map (image v) (semantic_piece_row D T S ambient cut g bound _ x i side)).
      - apply (template_piece_boundary_rows Δ Γ v T U S W ambient target cut other_cut
          g bound other_bound (cell To g B l r) (cell To g B' l' r') x y'
          annotation source_faces faces).
        etransitivity; [apply read, raw_value|exact (mapped (Datatypes.S (levels B)) false)].
      - symmetry. apply mapped. }
    assert (same_tree : V = W) by (eapply (target_rows_determine_tree); apply rows).
    split.
    + rewrite same_tree. apply represented_directed_cut.
    + apply represented_directed_rows. exact rows.
  - destruct annotation as (_ & same_gap & shape & left & _). subst h'.
    destruct B'; try contradiction.
    destruct (object_identity_readout W other_cut g other_bound _ _ _ m a b l' r' witness eq_refl)
      as (Y & -> & -> & tree & Y_value & rows).
    assert (X_value : value_of D xs (var X) [GE X]) by now constructor.
    pose proof (left _ _ X_value Y_value) as image_top.
    cbn [flat_map image] in image_top. rewrite app_nil_r, object_images in image_top by assumption.
    apply Permutation_length_1_inv in image_top. injection image_top as anchor. subst Y.
    split.
    + rewrite <- tree. apply represented_equality_cut.
    + apply represented_equality_rows. exact rows.
  - destruct annotation as (_ & same_gap & shape & left & right_value). subst h'.
    assert (nonobject : B' <> star).
    { intros ->. destruct B; try contradiction.
      eapply equality_values_nonobject; [exact equality|reflexivity]. }
    destruct (higher_identity_readout W other_cut h other_bound _ _ _ m a b B' l' r' nonobject witness eq_refl)
      as (k & a' & b' & anchors & reads).
    destruct (template_identity_anchor_rows S W cut other_cut g h bound other_bound B B' l r l' r' n k
      x right a' b' equality anchors shape left right_value) as (dimension & anchor_rows).
    pose proof (graph_rows S V cut cut' g bound bound' _
      (planar_piece_identity D T S ambient cut g bound n x)
      (planar_piece_identity E U V target cut' g bound' n y) profile acted) as mapped.
    assert (rows : forall i side, Permutation
      (semantic_piece_row E U W target other_cut h other_bound _ a i side)
      (semantic_piece_row E U V target cut' g bound' _
        (planar_piece_identity E U V target cut' g bound' n y) i side)).
    { intros i side. transitivity
        (flat_map (image v) (semantic_piece_row D T S ambient cut g bound _
          (planar_piece_identity D T S ambient cut g bound n x) i side)).
      - etransitivity; [apply reads|].
        rewrite !planar_piece_identity_row. apply anchor_rows.
      - symmetry. apply mapped. }
    assert (same_tree : V = W) by (eapply (target_rows_determine_tree); apply rows).
    split.
    + rewrite same_tree. apply represented_equality_cut.
    + apply represented_equality_rows. exact rows.
Qed.

Theorem transported_template_agrees_with_representation t A A' z w
    (selected : transport A z w) raw
    (represented : represented_term_value Γ U target t A' raw) :
  template_annotation_image Δ Γ v A A' ->
  (forall q, value_of E ys t q -> Permutation q w) ->
  exists V rows, result_rows A z w selected V rows /\
    represented_value_cut Γ U target t A' raw represented V /\
    represented_value_rows Γ U target t A' raw represented rows.
Proof.
  intros annotation read.
  destruct (transported_template_result_rows_exists Δ Γ T U ambient target names rho F A z w selected)
    as (V & rows & actual).
  exists V, rows. split; [exact actual|].
  exact (fixed_transport_agrees_with_representation t A A' z w selected raw represented V rows actual annotation read).
Qed.
End Compare.

Section TypedCoherence.
Context (Σ : list opaque) (Γ Θ : list ty) (A : ty) (s : list tm)
  (U : tree) (target : planar (tyat Γ) U)
  (names : Permutation (tree_vars U) (seq 0 (length Γ))).
Local Abbreviation E := (tyat Γ).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation rho := (coherence_object_images s).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _)).
Local Abbreviation val Δ ρ v := (compose_image_assignment v (planar_renaming_values (tyat Δ) ρ)).
Local Abbreviation term := (coh Θ A s).
Local Abbreviation result := (sub_ty (at_ s) A).

Theorem typed_coherence_fixed_transport_readback st Δ B ρ T (ambient : planar (tyat Δ) T) z w v
    (F : planar_structure_map (tyat Δ) E T U ambient target en (fun i => rho (ρ i)))
    (transported : semantic_template_transport Δ E T U ambient target ys names (seq_NoDup _ _)
      (fun i => rho (ρ i)) F B z w) V rows :
  transported_template_result_rows Δ Γ T U ambient target names (fun i => rho (ρ i))
    F B z w transported V rows ->
  definitions_ok Σ -> derivable Σ (j_tm Γ term result) ->
  Forall operation_free_ty Θ -> operation_free_ty A -> Forall operation_free s ->
  ct Θ st -> Permutation (tree_vars T) (seq 0 (length Δ)) ->
  sub_ty (kappa st) A = ren_ty ρ B ->
  derivable Σ (j_ty Δ B) -> operation_free_ty B ->
  extends_planar_diagram (tyat Δ) E T U ambient target en (fun i => rho (ρ i))
    (assignment_diagram_rows (tyat Δ) (fun i => rho (ρ i)) (val Δ ρ v)) F ->
  Permutation (map ρ (seq 0 (length Δ))) (rest st) ->
  (forall i, In i (seq 0 (length Δ)) -> now Θ st (ρ i) = ren_ty ρ (tyat Δ i)) ->
  planar_assignment (now Θ st) E (rest st) ys rho v ->
  (forall c, In c (rest st) -> exists raw,
    value_of E ys (at_ s c) raw /\ Permutation (v c) raw) ->
  (forall q, value_of E ys term q -> Permutation q w) ->
  exists raw (represented : represented_term_value Γ U target term result raw),
    represented_value_cut Γ U target term result raw represented V /\
    represented_value_rows Γ U target term result raw represented rows /\ Permutation w raw.
Proof.
  intros actual checked typed free_context free_A free_s contracted declared renamed typed_B free_B
    extends_F domain lookup assignment arguments readback.
  destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ A s _ typed)
    as (_ & typed_A & _ & substitution).
  assert (pasted_source : pasting (tyat Δ) (seq 0 (length Δ))) by now exists T.
  assert (pasted_target : pasting E ys) by now exists U.
  pose proof (planar_renaming_assignment (tyat Δ) (now Θ st) (seq 0 (length Δ)) (rest st) ρ
    pasted_source (seq_NoDup _ _) lookup domain) as renamed_assignment.
  pose proof (certified_assignment_compose _ _ _ _ _ _ _ _ _ _ pasted_source renamed_assignment assignment)
    as composed.
  assert (free_result : operation_free_ty result).
  { apply ContractionValueExistence.operation_free_type_substitution; [|exact free_A].
    now apply ContractionValueAlignment.operation_free_declared_arguments. }
  destruct (typed_operation_free_represented_value Γ U target Σ term result checked names typed
    (free_coh Θ A s free_context free_A free_s) free_result) as (raw & represented).
  assert (objects : forall X, In X (seq 0 (length Δ)) -> tyat Δ X = star ->
    val Δ ρ v X = [GE (rho (ρ X))]).
  { intros X known object.
    exact (Logic.proj2 (Logic.proj2 (generator_object_image _ _ _ _ _ _
      (map_preserving_generators _ _ _ _ _ _ (planar_assignment_maps _ _ _ _ _ _ composed))
      X known object))). }
  pose proof (assignment_extension_piece_rows (tyat Δ) E T U ambient target (seq 0 (length Δ)) ys
    declared names (seq_NoDup _ _) (seq_NoDup _ _) _ _ composed F extends_F) as piece_rows.
  pose proof (compact_annotation_from_argument_rows Σ Θ Δ Γ s st ρ checked contracted free_context
    substitution free_s pasted_source pasted_target domain lookup v B A assignment arguments
    typed_B free_B typed_A free_A renamed) as image_type.
  destruct (fixed_transport_agrees_with_representation Δ Γ T U ambient target names _ F
    (val Δ ρ v) objects piece_rows term B result z w transported raw represented V rows actual image_type readback)
    as (same_cut & read_rows).
  exists raw, represented.
  split; [exact same_cut|]. split; [exact read_rows|].
  symmetry. apply readback. now apply (represented_term_kernel_value Γ U target term result raw).
Qed.

Theorem typed_coherence_transport_full_result st Δ B ρ T (ambient : planar (tyat Δ) T) z w v
    (F : planar_structure_map (tyat Δ) E T U ambient target en (fun i => rho (ρ i)))
    (transported : semantic_template_transport Δ E T U ambient target ys names (seq_NoDup _ _)
      (fun i => rho (ρ i)) F B z w) :
  definitions_ok Σ -> derivable Σ (j_tm Γ term result) ->
  Forall operation_free_ty Θ -> operation_free_ty A -> Forall operation_free s ->
  ct Θ st -> Permutation (tree_vars T) (seq 0 (length Δ)) ->
  sub_ty (kappa st) A = ren_ty ρ B ->
  derivable Σ (j_ty Δ B) -> operation_free_ty B ->
  extends_planar_diagram (tyat Δ) E T U ambient target en (fun i => rho (ρ i))
    (assignment_diagram_rows (tyat Δ) (fun i => rho (ρ i)) (val Δ ρ v)) F ->
  Permutation (map ρ (seq 0 (length Δ))) (rest st) ->
  (forall i, In i (seq 0 (length Δ)) -> now Θ st (ρ i) = ren_ty ρ (tyat Δ i)) ->
  planar_assignment (now Θ st) E (rest st) ys rho v ->
  (forall c, In c (rest st) -> assigned_value_of E ys (at_ s c) (v c)) ->
  (forall q, value_of E ys term q -> Permutation q w) ->
  exists V rows raw (represented : represented_term_value Γ U target term result raw),
    transported_template_result_rows Δ Γ T U ambient target names (fun i => rho (ρ i))
      F B z w transported V rows /\
    represented_value_cut Γ U target term result raw represented V /\
    represented_value_rows Γ U target term result raw represented rows /\ Permutation w raw.
Proof.
  intros checked typed free_context free_A free_s contracted declared renamed typed_B free_B
    extends_F domain lookup assignment arguments readback.
  destruct (transported_template_result_rows_exists Δ Γ T U ambient target names _ F B z w transported)
    as (V & rows & actual).
  assert (each : forall c, In c (rest st) -> exists raw,
    value_of E ys (at_ s c) raw /\ Permutation (v c) raw).
  { intros c known. exists (v c). split; [now apply assigned_value_is_value, arguments|reflexivity]. }
  destruct (typed_coherence_fixed_transport_readback st Δ B ρ T ambient z w v F transported V rows
    actual checked typed free_context free_A free_s contracted declared renamed typed_B free_B
    extends_F domain lookup assignment each readback) as (raw & represented & cut & represented_rows & top).
  exists V, rows, raw, represented. now split.
Qed.
End TypedCoherence.
