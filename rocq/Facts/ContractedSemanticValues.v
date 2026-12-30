(* Full geometric representatives for the kernel values of contracted terms. *)
From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import CompactContext PastingDeclarations Rules.
From CaTTExp.FreeStructure Require Import PlanarMaps PlanarPieces.
From CaTTExp.Facts Require Import ContractionCompactContext ContractionCompactPresentation
  ContractionCompactSC ContractionPastingOrder ContractionReflexivityTyping
  ContractionValueAlignment ContractionValueExistence OperationFreeTyping PieceFillers
  PlanarMapValues Presupposition ResultTypeFormation StructuralStatementProofs TypedAssignedValues TypedEqualityTowers
  TypedPieceCertificate TypedPieceFrames TypedPlanarMapValues TypingScope ValueImageSubstitution.
Import ListNotations.

Section Representatives.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).

Inductive represented_term_value : tm -> ty -> list gcell -> Prop :=
| represented_object X :
    In X xs -> D X = star ->
    represented_term_value (var X) star [GE X]
| represented_map t ins out (f : planar_map D T ins out) :
    value_of D xs t (planar_map_chain D T ins out f) ->
    represented_term_value t (maps (map var ins) (var out)) (planar_map_chain D T ins out f)
| represented_directed t g B l r S (cut : connected_subtree S T)
    (bound : g <= length (tree_inputs S))
    (x : connected_piece_cells D T ambient S cut g bound (levels (cell To g B l r))) :
    base_of (view B) = Some (map var (tree_inputs S), var (root S)) ->
    certified_piece_value Γ T S ambient cut g bound (cell To g B l r) t x ->
    represented_term_value t (cell To g B l r) (PieceFillers.kernel_top D T S ambient cut g bound _ x)
| represented_equality t h B l r S (cut : connected_subtree S T)
    (bound : h <= length (tree_inputs S)) n
    (x y : connected_piece_cells D T ambient S cut h bound n) :
    equality_piece_values Γ T S ambient cut h bound (cell Eq h B l r) t t n x y ->
    represented_term_value t (cell Eq h B l r) [].

Lemma represented_term_kernel_value t A z :
  represented_term_value t A z -> value_of D xs t z.
Proof.
  intros [X declared object|u ins out f value|u g B l r S cut bound x profile [top _]|
    u h B l r S cut bound n x y identity].
  - now apply value_ob.
  - exact value.
  - exact top.
  - remember (cell Eq h B l r) as equality_type eqn:shape in identity.
    destruct identity; try discriminate; assumption.
Qed.

Theorem typed_operation_free_represented_value Σ t A :
  definitions_ok Σ -> Permutation (tree_vars T) xs ->
  derivable Σ (j_tm Γ t A) -> operation_free t -> operation_free_ty A ->
  exists z, represented_term_value t A z.
Proof.
  intros checked names typed free free_A.
  destruct A as [|inputs output|k g B l r].
  - destruct (operation_free_object_variable Σ Γ t typed free) as (X & ->).
    destruct (typed_variable_lookup Σ Γ X star typed) as [inside object].
    exists [GE X]. constructor; [apply in_seq; lia|exact object].
  - destruct (typed_operation_free_planar_map_has_named_value Σ Γ T t inputs output
      ambient names typed free) as (ins & out & -> & -> & f & value).
    eexists. exact (represented_map t ins out f value).
  - destruct k.
    + destruct (typed_directed_value_in_connected_piece Σ Γ T ambient names
        g B t l r checked typed free free_A)
        as (S & cut & bound & profile & a & b & value_a & value_b & lower_a & lower_b & _ & _ & frame).
      destruct (frame t (conj typed free)) as (x & fills & evaluated).
      eexists. apply (represented_directed t g B l r S cut bound x profile).
      split; [now apply assigned_value_is_value|].
      split; [reflexivity|]. exists a, b. exact (conj value_a (conj value_b (conj lower_a (conj lower_b fills)))).
    + assert (formed : derivable Σ (j_ty Γ (cell Eq g (cell Eq g B l r) t t))).
      { apply reflexivity_cell_formation; try exact typed.
        - exact (Logic.proj2 (term_presupposition Σ Γ t _ checked typed)).
        - split; [discriminate|reflexivity]. }
      assert (free_type : operation_free_ty (cell Eq g (cell Eq g B l r) t t))
        by now constructor.
      destruct (typed_equality_tower_piece_values Σ Γ T ambient names checked
        (cell Eq g B l r) ltac:(discriminate) g t t formed free_type)
        as (S & cut & bound & n & x & y & represented & _).
      exists []. exact (represented_equality t g B l r S cut bound n x y represented).
Qed.
End Representatives.

Local Lemma operation_free_typed_type Σ Γ t A :
  Forall operation_free_ty Γ -> derivable Σ (j_tm Γ t A) ->
  operation_free t -> operation_free_ty A.
Proof.
  intros context typed free. destruct free as [X|Θ B s free_context free_B free_s].
  - destruct (typed_variable_lookup Σ Γ X A typed) as [_ <-].
    now apply ContractionValueExistence.operation_free_lookup.
  - destruct (TypedAssignedValues.coherence_annotation Σ Γ Θ B s A typed) as (-> & _).
    apply ContractionValueExistence.operation_free_type_substitution; [|exact free_B].
    now apply ContractionValueAlignment.operation_free_declared_arguments.
Qed.

Theorem typed_contraction_has_represented_value Σ Θ st t A :
  definitions_ok Σ -> Forall operation_free_ty Θ -> ct Θ st ->
  derivable Σ (j_tm Θ t A) -> operation_free t ->
  exists Γ u B rho T (ambient : planar (tyat Γ) T) z,
    Permutation (tree_vars T) (seq 0 (length Γ)) /\
    Permutation (map rho (seq 0 (length Γ))) (rest st) /\
    (forall i, i < length Γ -> now Θ st (rho i) = ren_ty rho (tyat Γ i)) /\
    sub (kappa st) t = ren rho u /\
    sub_ty (kappa st) A = ren_ty rho B /\
    derivable Σ (j_tm Γ u B) /\
    represented_term_value Γ T ambient u B z.
Proof.
  intros checked free_context contracted typed free.
  destruct (Logic.proj2 contracted) as (S & tree & used).
  destruct (contraction_pasting_compact_order Θ st S tree used) as [reorder order].
  set (names := rev (tree_declarations S)) in *.
  set (Γ := compact_context Θ st names).
  set (rho := compact_survivor_renaming names).
  set (u := sub (compact_name names) (sub (kappa st) t)).
  set (B := sub_ty (compact_name names) (sub_ty (kappa st) A)).
  destruct (term_presupposition Σ Θ t A checked typed) as [formed formed_A].
  pose proof (typed_contracted_term_in_presentation Σ Θ st S t A
    checked (Logic.proj1 contracted) tree used typed) as typed_image.
  fold names Γ u B in typed_image.
  pose proof (formed_contraction_compact_pasting Σ Θ st names checked formed
    contracted reorder order) as pasted.
  fold Γ in pasted. destruct pasted as (T & ambient & declared).
  assert (free_name : forall i, operation_free (compact_name names i)).
  { intros i. unfold compact_name. destruct (surviving_name_index i names); constructor. }
  assert (free_u : operation_free u).
  { apply ContractionValueExistence.operation_free_term_substitution; [exact free_name|].
    exact (operation_free_contraction_image Θ st t free_context contracted free). }
  assert (free_B : operation_free_ty B).
  { apply ContractionValueExistence.operation_free_type_substitution; [exact free_name|].
    apply ContractionValueExistence.operation_free_type_substitution.
    - intros i. exact (operation_free_contraction_image Θ st (var i) free_context contracted (free_var i)).
    - exact (operation_free_typed_type Σ Θ t A free_context typed free). }
  destruct (typed_operation_free_represented_value Γ T ambient Σ u B
    checked declared typed_image free_u free_B) as (z & represented).
  destruct (formed_contraction_compact_presentation Σ Θ st names checked formed
    contracted reorder order) as [lookup recover_term].
  pose proof (Logic.proj2 (typed_compact_contracted_type Σ Θ st S A checked
    (Logic.proj1 contracted) tree used formed_A)) as recover_type.
  fold names B rho in recover_type.
  destruct (checked_term_scope Σ checked Θ t A typed) as [_ [term_scope _]].
  exists Γ, u, B, rho, T, ambient, z.
  split; [exact declared|].
  split.
  { unfold Γ, rho. rewrite compact_context_length, compact_survivor_renaming_enumerates.
    now symmetry. }
  split.
  { unfold Γ, rho. rewrite compact_context_length. exact lookup. }
  split; [exact (recover_term t term_scope)|].
  split; [exact recover_type|].
  now split.
Qed.
