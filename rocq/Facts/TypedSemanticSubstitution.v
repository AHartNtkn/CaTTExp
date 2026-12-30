(* The intrinsic map of a typed substitution acts on represented term values. *)
From CaTTExp.Facts Require Import CoherenceDimensions.
From Stdlib Require Import Lists.List Sorting.Permutation.
Import ListNotations.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarMaps.
From CaTTExp.Facts Require Import AssignmentSemanticDiagram CoherenceEvalRank PlanarMapSubstitution
  PlanarMapValues PlanarImageFunctor PlanarSemanticAction PlanarStructureMaps PlanarStructureCorollaSeeds PlanarDiagramExtension
  SemanticValueSubstitution SemanticEqualitySubstitution TypedEqualityTowers TypedPieceCertificate
  TypedPlanarStructureMap OperationFreeTyping ValueImageSubstitution.

Section Typed.
Context (Σ : list opaque) (Θ Γ : list ty) (s : list tm)
  (T U : tree) (ambient : planar (tyat Θ) T) (target : planar (tyat Γ) U).
Local Abbreviation D := (tyat Θ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Θ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Local Abbreviation f := (at_ s).
Local Abbreviation rho := (coherence_object_images s).
Context (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys).
Local Abbreviation distinct' := (seq_NoDup (length Γ) 0).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation structure_map := (planar_structure_map D E T U ambient target en rho).
Local Abbreviation map_graph := (structure_map_maps D E T U ambient target en rho).
Local Abbreviation pieces := (structure_map_pieces D E T U ambient target en rho).
Local Abbreviation extends v := (extends_planar_diagram D E T U ambient target en rho (assignment_diagram_rows D rho v)).

Definition represents_substitution_on_objects : Prop :=
  forall t X, derivable Σ (j_tm Θ t star) -> operation_free t ->
    value_of D xs t [GE X] -> value_of E ys (sub f t) [GE (rho X)].

Definition represents_substitution_on_maps (F : structure_map) : Prop :=
  forall ins out (x : planar_map D T ins out) t,
    derivable Σ (j_tm Θ t (maps (map var ins) (var out))) -> operation_free t ->
    value_of D xs t (planar_map_chain D T ins out x) ->
    exists y,
      map_graph F ins out x y /\ value_of E ys (sub f t) (planar_map_chain E U (map rho ins) (rho out) y).

Definition represents_substitution_on_pieces (F : structure_map) : Prop :=
  forall S V cut cut' g bound bound' A t
    (x : connected_piece_cells D T ambient S cut g bound (levels A))
    (y : connected_piece_cells E U target V cut' g bound' (levels (sub_ty f A))),
    derivable Σ (j_tm Θ t A) -> operation_free t -> operation_free_ty A ->
    certified_piece_value Θ T S ambient cut g bound A t x ->
    certified_piece_value Γ U V target cut' g bound' (sub_ty f A) (sub f t) y ->
    pieces F S V cut cut' g bound bound' (levels A) x
      (reindex_piece E U V target cut' g bound' _ _ (CoherenceDimensions.sub_levels f A) y).

Definition represents_substitution_on_equality_pieces (F : structure_map) : Prop :=
  forall S V cut cut' g bound bound' A l r n
    (x y : connected_piece_cells D T ambient S cut g bound n)
    n' (x' y' : connected_piece_cells E U target V cut' g bound' n'),
    tree_inputs V = map rho (tree_inputs S) ->
    equality_piece_values Θ T S ambient cut g bound A l r n x y ->
    derivable Σ (j_tm Θ l A) -> derivable Σ (j_tm Θ r A) ->
    operation_free l -> operation_free r -> operation_free_ty A ->
    equality_piece_values Γ U V target cut' g bound' (sub_ty f A) (sub f l) (sub f r) n' x' y' ->
    exists dimension : n' = n,
      pieces F S V cut cut' g bound bound' n x
        (reindex_piece E U V target cut' g bound' n' n dimension x') /\
      pieces F S V cut cut' g bound bound' n y
        (reindex_piece E U V target cut' g bound' n' n dimension y').

Lemma planar_assignment_preserves_represented_values v (F : structure_map) :
  definitions_ok Σ -> derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  (forall c, In c xs -> assigned_value_of E ys (f c) (v c)) ->
  planar_assignment D E xs ys rho v ->
  (forall ins out x y, map_graph F ins out x y <-> planar_map_action D E T U rho v ins out x y) ->
  (forall S V cut cut' g bound bound' n x y,
    pieces F S V cut cut' g bound bound' n x y <->
    planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y) ->
  represents_substitution_on_objects /\
  represents_substitution_on_maps F /\ represents_substitution_on_pieces F /\
  represents_substitution_on_equality_pieces F.
Proof.
  intros checked typed free_s arguments assignment map_action cell_action.
  assert (source : pasting D xs) by (exists T; now split).
  split.
  - intros t X term free evaluated.
    destruct (operation_free_object_variable Σ Θ t term free) as (i & ->).
    inversion evaluated; subst; try discriminate.
    apply assigned_value_is_value.
    eapply (semantic_object_value_substitution Θ Γ s rho v assignment arguments); eassumption.
  - split.
    + intros ins out x t term free evaluated.
      destruct (semantic_map_value_substitution_total Σ Θ Γ s checked typed free_s source rho v
        assignment arguments T U ambient target names names' ins out x t term free evaluated)
        as (y & acts & image_value).
      exists y. split; [now apply map_action|exact image_value].
    + split.
      * intros S V cut cut' g bound bound' A t x y term free free_type source_value target_value.
        apply cell_action.
        exact (semantic_piece_value_substitution Σ Θ Γ s checked typed free_s source rho v
          assignment arguments T U S V ambient target cut cut' g bound bound' A t x y
          term free free_type source_value target_value).
      * intros S V cut cut' g bound bound' A l r n x y n' x' y' inputs values typed_l typed_r free_l free_r
          free_type values'.
        destruct (semantic_equality_piece_value_substitution Σ Θ Γ s checked typed free_s source rho v
          assignment arguments T U S V ambient target cut cut' inputs g bound bound'
          A l r n x y values typed_l typed_r free_l free_r free_type n' x' y' values')
          as (dimension & acts_x & acts_y).
        exists dimension. split; now apply cell_action.
Qed.

Theorem typed_substitution_preserves_represented_values :
  definitions_ok Σ -> derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  exists v (F : structure_map),
    extends v F /\
    (forall G, extends v G -> diagram_structure_maps_equal D E T U ambient target ys names' distinct' rho F G) /\
    represents_substitution_on_objects /\
    represents_substitution_on_maps F /\ represents_substitution_on_pieces F /\
    represents_substitution_on_equality_pieces F.
Proof.
  intros checked typed free_s.
  destruct (typed_substitution_induces_unique_planar_map Σ Θ Γ s T U ambient target names names'
    checked typed free_s) as (v & F & arguments & assignment & extension & unique & map_action & cell_action & _).
  exists v, F. split; [exact extension|]. split; [exact unique|].
  exact (planar_assignment_preserves_represented_values v F
    checked typed free_s arguments assignment map_action cell_action).
Qed.
End Typed.
