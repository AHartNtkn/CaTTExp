(* A typed substitution induces the unique intrinsic map with its argument values. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarPieces PlanarMaps.
From CaTTExp.Facts Require Import CoherenceDomain PlanarMapValues PlanarMapSubstitution
  PlanarImageRows PlanarImageFunctor PlanarSemanticAction PlanarSemanticDiagram
  PlanarStructureMaps PlanarStructureCorollaSeeds PlanarDiagramExtension AssignmentSemanticDiagram TypedPlanarAssignment
  ValueImageSubstitution.
Import ListNotations.

Local Lemma image_respects_declared_values names v w G :
  supported names G ->
  (forall c, In c names -> v c = w c) ->
  image v G = image w G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intros support same.
  - inversion support. now apply same.
  - inversion support as [|? ? declared children]; subst.
    assert (mapped : map (image v) Gs = map (image w) Gs).
    { apply map_ext_in. intros G occurs.
      apply (Logic.proj1 (Forall_forall _ _) IH G occurs).
      - exact (Logic.proj1 (Forall_forall _ _) children G occurs).
      - exact same. }
    cbn [image]. now rewrite mapped, same by exact declared.
Qed.

Local Lemma image_rows_respect_declared_values names v w z :
  Forall (supported names) z ->
  (forall c, In c names -> v c = w c) ->
  flat_map (image v) z = flat_map (image w) z.
Proof.
  intros support same. induction support as [|G z known tail IH]; [reflexivity|].
  cbn [flat_map]. now rewrite (image_respects_declared_values names v w G known same), IH.
Qed.

Section FromAssignment.
Context (D E : look) (T U : tree) (ambient : planar D T) (target : planar E U)
  (xs ys : list nat) (names : Permutation (tree_vars T) xs)
  (names' : Permutation (tree_vars U) ys) (distinct : NoDup xs) (distinct' : NoDup ys)
  (rho : nat -> nat) (v : nat -> list gcell) (certified : planar_assignment D E xs ys rho v).
Local Abbreviation rows := (assignment_diagram_rows D rho v).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation G := (diagram_structure_map D E T U ambient target xs ys names names' distinct distinct'
  rho rows (assignment_gives_semantic_diagram D E T U ambient target xs ys names names'
    distinct distinct' rho v certified)).

Theorem certified_assignment_induces_unique_map :
  exists F : planar_structure_map D E T U ambient target en rho,
    extends_planar_diagram D E T U ambient target en rho rows F /\
    (forall H, extends_planar_diagram D E T U ambient target en rho rows H ->
      diagram_structure_maps_equal D E T U ambient target ys names' distinct' rho F H) /\
    (forall ins out f h,
      structure_map_maps D E T U ambient target en rho F ins out f h <->
      planar_map_action D E T U rho v ins out f h) /\
    (forall S V cut cut' g bound bound' n x y,
      structure_map_pieces D E T U ambient target en rho F S V cut cut' g bound bound' n x y <->
      planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y).
Proof.
  let diagram := constr:(assignment_gives_semantic_diagram D E T U ambient target xs ys names names'
    distinct distinct' rho v certified) in
  pose proof (diagram_structure_map_extends D E T U ambient target xs ys names names' distinct distinct'
    rho rows diagram) as extension.
  exists G. split; [exact extension|].
  split.
  - intros H extends_H.
    exact (planar_diagram_extension_unique D E T U ambient target xs ys names names' distinct distinct'
      rho rows G H extension extends_H).
  - assert (same : forall c, In c xs -> diagram_top D rows c = v c).
    { intros c declared. eapply assignment_diagram_preserves_given_values; eassumption. }
    split.
    + intros ins out f h.
      change (planar_map_action D E T U rho (diagram_top D rows) ins out f h <->
        planar_map_action D E T U rho v ins out f h).
      unfold planar_map_action.
      assert (formed : is_map D xs ins out (planar_map_chain D T ins out f)).
      { exact (planar_map_chain_sound D T ambient xs names ins out f). }
      destruct formed as (J & chain & piece_J & _).
      rewrite (image_rows_respect_declared_values xs (diagram_top D rows) v
        (planar_map_chain D T ins out f)); [reflexivity| |exact same].
      rewrite chain. constructor; [eapply (Logic.proj1 (pieces_supported D xs)); exact piece_J|constructor].
    + intros S V cut cut' g bound bound' n x y.
      change (planar_piece_action D E T U S V ambient target cut cut' g bound bound'
        (diagram_top D rows) n x y <->
        planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y).
      unfold planar_piece_action.
      assert (same_row : forall i side, flat_map (image (diagram_top D rows))
          (semantic_piece_row D T S ambient cut g bound n x i side) =
        flat_map (image v) (semantic_piece_row D T S ambient cut g bound n x i side)).
      { intros i side. apply (image_rows_respect_declared_values xs); [|exact same].
        pose proof (semantic_piece_row_is_formed D T S ambient cut xs names distinct g bound n x i side) as formed.
        eapply Forall_impl; [|exact formed]. intros J piece_J.
        eapply (Logic.proj1 (pieces_supported D xs)); exact piece_J. }
      split; intros acts i side; [rewrite <- same_row|rewrite same_row]; apply acts.
Qed.
End FromAssignment.

Section Typed.
Context (Σ : list opaque) (Θ Γ : list ty) (s : list tm).
Context (T U : tree) (ambient : planar (tyat Θ) T) (target : planar (tyat Γ) U).
Local Abbreviation D := (tyat Θ).
Local Abbreviation E := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Θ)).
Local Abbreviation ys := (seq 0 (length Γ)).
Context (names : Permutation (tree_vars T) xs) (names' : Permutation (tree_vars U) ys).
Local Abbreviation rho := (coherence_object_images s).
Local Abbreviation distinct := (seq_NoDup (length Θ) 0).
Local Abbreviation distinct' := (seq_NoDup (length Γ) 0).
Local Abbreviation en := (Permutation_NoDup (Permutation_sym names') distinct').
Local Abbreviation structure_map := (planar_structure_map D E T U ambient target en rho).

Theorem typed_substitution_induces_unique_planar_map :
  definitions_ok Σ -> derivable Σ (j_sub Γ s Θ) -> Forall operation_free s ->
  exists v (F : structure_map),
    (forall c, In c xs -> assigned_value_of E ys (at_ s c) (v c)) /\
    planar_assignment D E xs ys rho v /\
    extends_planar_diagram D E T U ambient target en rho (assignment_diagram_rows D rho v) F /\
    (forall H, extends_planar_diagram D E T U ambient target en rho (assignment_diagram_rows D rho v) H ->
      diagram_structure_maps_equal D E T U ambient target ys names' distinct' rho F H) /\
    (forall ins out f h,
      structure_map_maps D E T U ambient target en rho F ins out f h <->
      planar_map_action D E T U rho v ins out f h) /\
    (forall S V cut cut' g bound bound' n x y,
      structure_map_pieces D E T U ambient target en rho F S V cut cut' g bound bound' n x y <->
      planar_piece_action D E T U S V ambient target cut cut' g bound bound' v n x y) /\
    (forall t z, assigned_value_of D xs t z ->
      exists w, assigned_value_of E ys (sub (at_ s) t) w /\ Permutation (flat_map (image v) z) w).
Proof.
  intros checked typed free.
  assert (source_pasted : pasting D xs) by (exists T; now split).
  assert (target_pasted : pasting E ys) by (exists U; now split).
  destruct (typed_operation_free_planar_assignment Σ Θ Γ s checked source_pasted target_pasted typed free)
    as (v & assigned & certification).
  destruct (certified_assignment_induces_unique_map D E T U ambient target xs ys names names'
    distinct distinct' rho v certification) as (F & extends & unique & maps & cells).
  exists v, F.
  split; [exact assigned|]. split; [exact certification|]. split; [exact extends|].
  split; [exact unique|]. split; [exact maps|]. split; [exact cells|].
  intros t z evaluated.
  eapply (assigned_value_image_substitution_closed D E xs ys rho v);
    [exact source_pasted| |exact assigned|exact evaluated].
  exact (MapPreservingImageAssignment.map_preserving_generators _ _ _ _ _ _
    (planar_assignment_maps _ _ _ _ _ _ certification)).
Qed.
End Typed.
