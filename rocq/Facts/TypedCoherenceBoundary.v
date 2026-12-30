(* The contracted template map transports the displayed annotation as well
   as the selected top chain of the coherence. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu NuStrictMaps PlanarPieces.
From CaTTExp.Facts Require Import AssignmentSemanticDiagram ImageAssociativity PlanarDiagramExtension
  PlanarImageFunctor PlanarMapSubstitution PlanarRenamingAssignment PlanarSemanticAction
  PlanarStructureMaps PlanarStructureCorollaSeeds PlanarUniformAction SemanticTemplateBoundary SemanticTemplateValues
  SemanticTemplateTransport SemanticValueSubstitution PieceFillers TypedAssignedValues TypedEqualityTowers
  TypedPieceCertificate TypedPlanarStructureMap TypedSemanticCoherenceValue
  TypedTemplateBoundaryAssignment TypedValueUniqueness ValueImageSubstitution.

Section Extensions.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U)
  (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys)
  (rho : nat -> nat) (v : nat -> list gcell).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation rows := (assignment_diagram_rows D rho v).
Context (assignment : planar_assignment D E xs ys rho v).

Theorem assignment_extension_piece_rows (F : planar_structure_map D E T U ambient target en rho) :
  extends_planar_diagram D E T U ambient target en rho rows F ->
  forall S V cut cut' g bound bound' n x y,
    planar_cut_image U S V rho ->
    structure_map_pieces D E T U ambient target en rho F S V cut cut' g bound bound' n x y ->
    planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y.
Proof.
  intros extends_F S V cut cut' g bound bound' n x y (_ & inputs & output) F_xy.
  destruct (certified_assignment_induces_unique_map D E T U ambient target xs ys names names'
    distinct distinct' rho v assignment) as (G & _ & unique & _ & reads).
  pose proof (structure_map_pieces_strict D E T U ambient target en rho G S V cut cut'
    inputs output g bound bound') as strict.
  destruct (rel_total strict n x) as (y' & G_xy).
  destruct (unique F extends_F) as [_ same].
  pose proof (same S V cut cut' g bound bound' n x y' y inputs output G_xy F_xy) as equal.
  eapply (planar_piece_action_extensional D E T U S V ambient target cut cut' g bound bound' v
    n x x y' y); [split; [reflexivity|apply table_eq_refl]|exact equal|].
  now apply reads.
Qed.
End Extensions.

Section CompareTransportedTemplate.
Context (Δ Γ : list ty) (T U S V : tree)
  (ambient : planar (tyat Δ) T) (target : planar (tyat Γ) U)
  (cut : connected_subtree S T) (cut' : connected_subtree V U)
  (declared : Permutation (tree_vars T) (seq 0 (length Δ)))
  (names : Permutation (tree_vars U) (seq 0 (length Γ))).
Local Abbreviation D := (tyat Δ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Δ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _)).
Context (rho : nat -> nat) (v : nat -> list gcell)
  (assignment : planar_assignment D E xs ys rho v)
  (F : planar_structure_map D E T U ambient target en rho)
  (extends_F : extends_planar_diagram D E T U ambient target en rho
    (assignment_diagram_rows D rho v) F)
  (profile : planar_cut_image U S V rho).
Context (g : nat) (bound : g <= length (tree_inputs S)) (bound' : g <= length (tree_inputs V)).
Local Abbreviation cells := (connected_piece_cells D T ambient S cut g bound).
Local Abbreviation cells' := (connected_piece_cells E U target V cut' g bound').
Local Abbreviation acted := (structure_map_pieces D E T U ambient target en rho F S V cut cut' g bound bound').
Local Abbreviation reads := (assignment_extension_piece_rows D E T U ambient target xs ys
  declared names (seq_NoDup _ _) (seq_NoDup _ _) rho v assignment F extends_F S V cut cut' g bound bound').
Local Abbreviation top' := (PlanarRowReadout.kernel_top E U V target cut' g bound').

Theorem typed_transported_template_filler_agrees B l r A' t left right
    (x : cells (Datatypes.S (levels B))) (y : cells' (Datatypes.S (levels B)))
    (target_value : cells' (levels A'))
    (image_type : template_annotation_image Δ Γ v (cell To g B l r) A') :
  selected_template_filler Δ T ambient g B l r S cut bound left right x ->
  acted _ x y ->
  (forall q, value_of E ys t q -> Permutation q (top' _ y)) ->
  certified_piece_value Γ U V target cut' g bound' A' t target_value ->
  component_equal y (reindex_piece E U V target cut' g bound' _ _
    (template_annotation_image_levels _ _ _ _ _ image_type) target_value).
Proof.
  intros (_ & value_l & value_r & lower_l & lower_r & fill & _) acts agrees [raw lower].
  eapply (template_transported_piece_agreement Δ Γ v T U S V ambient target cut cut'
    g bound bound' names (cell To g B l r) A' x y target_value image_type).
  - split; [reflexivity|]. exists left, right. tauto.
  - exact lower.
  - exact (reads _ _ _ profile acts).
  - now apply agrees.
Qed.

Theorem typed_transported_template_identity_agrees h B B' l r l' r' n
    (x x_right : cells n) (y : cells' n) n' (a b : cells' n') :
  equality_piece_values Δ T S ambient cut g bound B l r n x x_right ->
  component_equal x x_right ->
  equality_piece_values Γ U V target cut' g bound' B' l' r' n' a b ->
  template_annotation_image Δ Γ v (cell Eq h B l r) (cell Eq h B' l' r') ->
  acted (Datatypes.S n) (planar_piece_identity D T S ambient cut g bound n x)
    (planar_piece_identity E U V target cut' g bound' n y) ->
  exists same : n' = n,
    component_equal a b /\
    component_equal (planar_piece_identity E U V target cut' g bound' n y)
      (reindex_piece E U V target cut' g bound' _ _ (f_equal Datatypes.S same)
        (planar_piece_identity E U V target cut' g bound' n' a)).
Proof.
  intros source_values source_equal target_values (_ & _ & image_type & image_l & image_r) acts.
  exact (template_transported_identity_agreement Δ Γ v T U S V ambient target cut cut'
    g bound bound' names B B' l r l' r' n x x_right y n' a b
    source_values source_equal target_values image_type image_l image_r (reads _ _ _ profile acts)).
Qed.
End CompareTransportedTemplate.

Section Nested.
Context (Σ : list opaque) (Γ Θ : list ty) (A : ty) (s : list tm)
  (U : tree) (target : planar (tyat Γ) U)
  (names : Permutation (tree_vars U) (seq 0 (length Γ))).
Local Abbreviation E := (tyat Γ).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation rho := (coherence_object_images s).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names) (seq_NoDup _ _)).
Local Abbreviation val Δ ρ v := (compose_image_assignment v (planar_renaming_values (tyat Δ) ρ)).

Theorem typed_coherence_maps_selected_template_with_boundary :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ (coh Θ A s) (sub_ty (at_ s) A)) ->
  Forall operation_free_ty Θ -> operation_free_ty A -> Forall operation_free s ->
  exists st Δ B ρ T (ambient : planar (tyat Δ) T) z w w'
    (F : planar_structure_map (tyat Δ) E T U ambient target en (fun i => rho (ρ i))) v,
    ct Θ st /\
    Permutation (tree_vars T) (seq 0 (length Δ)) /\
    sub_ty (kappa st) A = ren_ty ρ B /\
    semantic_template_value Δ T ambient B z /\
    semantic_template_transport Δ E T U ambient target ys names (seq_NoDup _ _)
      (fun i => rho (ρ i)) F B z w /\
    assigned_value_of E ys (coh Θ A s) w' /\
    (forall q, value_of E ys (coh Θ A s) q -> Permutation q w) /\
    template_annotation_image Δ Γ (val Δ ρ v) B (sub_ty (at_ s) A) /\
    (forall ins out, base_of (view B) = Some (map var ins, var out) ->
      base_of (view (sub_ty (at_ s) A)) =
        Some (map var (map (fun i => rho (ρ i)) ins), var (rho (ρ out)))) /\
    (forall S V cut cut' g bound bound' n x y,
      planar_cut_image U S V (fun i => rho (ρ i)) ->
      structure_map_pieces (tyat Δ) E T U ambient target en (fun i => rho (ρ i)) F
        S V cut cut' g bound bound' n x y ->
      planar_piece_action (tyat Δ) E T U S V ambient target cut cut' g bound bound' (val Δ ρ v) n x y).
Proof.
  intros checked typed free_context free_A free_s.
  destruct (typed_coherence_maps_selected_template_with_arguments Σ Γ Θ A s U target names
    checked typed free_context free_A free_s)
    as (st & Δ & B & ρ & T & ambient & z & w & w' & F & v &
      contracted & declared & renamed & selected & transported & assigned & readback &
      typed_B & free_B & extends_F & domain & lookup & assignment & arguments & _).
  destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ A s _ typed)
    as (_ & typed_A & _ & substitution).
  assert (pasted_source : pasting (tyat Δ) (seq 0 (length Δ))) by now exists T.
  assert (pasted_target : pasting E ys) by now exists U.
  pose proof (planar_renaming_assignment (tyat Δ) (now Θ st) (seq 0 (length Δ)) (rest st) ρ
    pasted_source (seq_NoDup _ _) lookup domain) as renamed_assignment.
  pose proof (certified_assignment_compose _ _ _ _ _ _ _ _ _ _ pasted_source renamed_assignment assignment)
    as composed.
  exists st, Δ, B, ρ, T, ambient, z, w, w', F, v.
  split; [exact contracted|]. split; [exact declared|]. split; [exact renamed|].
  split; [exact selected|]. split; [exact transported|]. split; [exact assigned|].
  split.
  - intros q raw_q. transitivity w'; [|now symmetry].
    eapply typed_operation_free_value_unique; [exact checked|exact typed| |exact raw_q|].
    + now constructor.
    + now apply assigned_value_is_value.
  - split.
    + exact (compact_annotation_value_image Σ Θ Δ Γ s st ρ v checked contracted free_context
        substitution free_s pasted_source pasted_target domain lookup assignment arguments
        B A typed_B free_B typed_A free_A renamed).
    + split.
      * intros ins out base.
        eapply (compact_annotation_base_image Σ Θ Γ s st ρ); eassumption.
      * exact (assignment_extension_piece_rows (tyat Δ) E T U ambient target (seq 0 (length Δ)) ys
          declared names (seq_NoDup _ _) (seq_NoDup _ _) _ _ composed F extends_F).
Qed.
End Nested.
