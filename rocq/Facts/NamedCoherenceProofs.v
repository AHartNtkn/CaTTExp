(* Named witnesses for the geometric SC at an identity or total cell. *)
From Stdlib Require Import Lists.List Sorting.Permutation.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarMaps PlanarPieces TotalMap.
From CaTTExp.Facts Require Import ContractedSemanticValues ContractionReflexivityTyping IdentityCoherence
  KernelPieces NamedCoherenceStatements NestedGeometricSCDefinitions NestedSemanticValueDefinitions
  PieceFillers PlanarImageFunctor PlanarImageRows PlanarMapSubstitution PlanarMapValues PlanarSemanticAction
  PlanarSemanticDiagram PositiveTotalCell RepresentedValueRows SemanticCoherenceDecision
  SimultaneousWhiskCoherence TotalCellCoherence TypedEqualityTowers.
Import ListNotations.

Theorem named_object_identity : object_identity_case.
Proof.
  intros Γ T ambient D xs names X declared object.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (planar_declared_object_edge D T xs X ambient names distinct declared object) as cut.
  pose proof (object_identity_the_cell D xs X distinct (ex_intro _ T (conj ambient names)) declared object)
    as kernel.
  exists cut.
  assert (unique : forall f, planar_map_equal D T [X] X (planar_edge_map D T X cut) f).
  { intro f. split.
    - change (Edge X = planar_map_tree f).
      eapply connected_subtree_inputs_unique;
        [exact (Permutation_NoDup (Permutation_sym names) distinct)|exact cut|apply planar_map_connected| |].
      + symmetry. exact (planar_map_output f).
      + symmetry. exact (planar_map_inputs f).
    - intros V impossible. contradiction. }
  assert (identity : semantic_SC Γ T ambient (maps [var X] (var X))).
  { exists [X], X. split; [reflexivity|]. split; [reflexivity|].
    now exists (planar_edge_map D T X cut). }
  assert (evaluated : nested_endpoint Γ T ambient (var X) (point_rows [GE X])).
  { pose (represented := represented_object Γ T ambient X declared object).
    exists [GE X], (Edge X), (point_rows [GE X]). split; [|intros i side; reflexivity].
    assert (variable : forall A, A = tyat Γ X ->
      forall v : represented_term_value Γ T ambient (var X) A [GE X],
        represented_value_cut Γ T ambient (var X) A [GE X] v (Edge X) ->
        represented_value_rows Γ T ambient (var X) A [GE X] v (point_rows [GE X]) ->
        nested_semantic_value_at_rows Γ T ambient (var X) [GE X] (Edge X) (point_rows [GE X])).
    { intros A -> v. exact (nested_semantic_variable Γ T ambient X [GE X] (Edge X) (point_rows [GE X]) v). }
    apply (variable star (eq_sym object) represented).
    - apply represented_object_cut.
    - apply represented_object_rows. intros i side. reflexivity. }
  split; [reflexivity|]. split; [exact unique|]. split; [exact identity|].
  split; [exact kernel|]. split; [now exists X|]. split; [exact identity|].
  exists X. now split.
Qed.

Theorem named_piece_identity : piece_identity_case.
Proof.
  intros Γ T ambient D xs names C cut g bound A t u n x y typed values equal identity.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  destruct (connected_piece_identity D T C ambient cut xs names distinct g bound n x y equal)
    as [fills unique].
  split; [exact fills|]. split; [exact unique|].
  split.
  { exact (TypedEqualityTowers.piece_identity_top Γ T C ambient cut g bound n x). }
  assert (unique_filler : unique_piece_filler Γ C typed g bound n x y).
  { exists identity. split; [exact fills|].
    intros other filling. destruct (unique other filling) as [components rows].
    split; [now symmetry|now apply table_eq_sym]. }
  destruct values as
    [l r x y left right
    |B a b l r x y profile lower_l lower_r left right
    |X l r edge shape gap object top_edge left right
    |B a b l r n x y values same left right].
  - assert (boundary : forall (P : forall S (typed_S : planar D S) b,
        piece_cells D S typed_S g b 0 -> piece_cells D S typed_S g b 0 -> Prop),
      P C typed bound x y ->
      semantic_piece_boundary Γ T ambient g (maps (map var (tree_inputs C)) (var (root C))) l r P).
    { intros P property. exists C, cut, bound, x, y.
      exact (conj eq_refl (conj left (conj right (conj I (conj I property))))). }
    split.
    + now apply boundary.
    + split.
      * now apply boundary.
      * destruct (connected_piece_identity_the_cell D T C ambient cut xs names distinct g bound
          0 x y (maps (map var (tree_inputs C)) (var (root C))) l r equal eq_refl eq_refl left right)
          as (_ & _ & _ & kernel). exact kernel.
  - assert (boundary : forall (P : forall V (typed_V : planar D V) b,
        piece_cells D V typed_V g b (S (levels B)) -> piece_cells D V typed_V g b (S (levels B)) -> Prop),
      P C typed bound x y ->
      semantic_piece_boundary Γ T ambient g (cell To g B a b) l r P).
    { intros P property. exists C, cut, bound, x, y.
      exact (conj profile (conj left (conj right (conj lower_l (conj lower_r property))))). }
    split.
    + now apply boundary.
    + split.
      * now apply boundary.
      * destruct (connected_piece_identity_the_cell D T C ambient cut xs names distinct g bound
          (S (levels B)) x y (cell To g B a b) l r equal profile eq_refl left right)
          as (_ & _ & _ & kernel). exact kernel.
  - split; [|exact I].
    exists C, cut, bound, 0, edge, edge. split; [now apply equality_object_identities|exact equal].
  - split; [|exact I].
    exists C, cut, bound, (S n), (TypedEqualityTowers.piece_identity Γ T C ambient cut g bound n x),
      (TypedEqualityTowers.piece_identity Γ T C ambient cut g bound n y).
    split; [now apply equality_cell_identities|exact equal].
Qed.

Section NestedPieces.
Context (Γ : list ty) (T : tree) (ambient : planar (tyat Γ) T).
Local Abbreviation D := (tyat Γ).
Context (C : tree) (cut : connected_subtree C T) (g : nat) (bound : g <= length (tree_inputs C)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T C cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient C cut g bound).
Local Abbreviation read := (semantic_piece_row D T C ambient cut g bound).

Local Lemma nested_boundary_of_cells A t u (x y : cells (levels A))
    (P : forall S (typed_S : planar D S) (side : g <= length (tree_inputs S)),
      piece_cells D S typed_S g side (levels A) -> piece_cells D S typed_S g side (levels A) -> Prop) :
  base_of (view A) = Some (map var (tree_inputs C), var (root C)) ->
  nested_endpoint Γ T ambient t (read _ x) -> nested_endpoint Γ T ambient u (read _ y) ->
  P C typed bound x y -> nested_piece_boundary Γ T ambient g A t u P.
Proof.
  intros profile left right boundary.
  exists C, cut, bound, x, y. exact (conj profile (conj left (conj right boundary))).
Qed.

Local Lemma named_unique_piece_filler n (x y : cells n) (w : cells (S n)) :
  piece_cell_filler D C typed g bound n x y w ->
  (forall other, piece_cell_filler D C typed g bound n x y other ->
    piece_cell_equal D C typed g bound (S n) other w) ->
  unique_piece_filler Γ C typed g bound n x y.
Proof.
  intros fills unique. exists w. split; [exact fills|].
  intros other filling. destruct (unique other filling) as [component rows].
  split; [now symmetry|now apply table_eq_sym].
Qed.

Local Lemma nested_named_filler A t u n (x y : cells n) (w : cells (S n)) :
  base_of (view A) = Some (map var (tree_inputs C), var (root C)) ->
  levels A = n ->
  nested_endpoint Γ T ambient t (read _ x) -> nested_endpoint Γ T ambient u (read _ y) ->
  piece_cell_filler D C typed g bound n x y w ->
  (forall other, piece_cell_filler D C typed g bound n x y other ->
    piece_cell_equal D C typed g bound (S n) other w) ->
  nested_geometric_SC Γ T ambient (cell To g A t u).
Proof.
  intros profile <- left right fills unique.
  apply (nested_boundary_of_cells A t u x y); try assumption.
  exact (named_unique_piece_filler _ _ _ w fills unique).
Qed.
End NestedPieces.

Theorem named_nested_piece_identity : nested_piece_identity_case.
Proof.
  intros Σ Γ T ambient D xs checked names C cut g bound A t u n x y
    typed formed free profile left right equal identity.
  destruct (connected_piece_identity D T C ambient cut xs names (seq_NoDup _ _) g bound n x y equal)
    as [fills unique].
  split; [exact fills|]. split; [exact unique|].
  destruct A as [|ins out|[|] h B l r]; try contradiction.
  - destruct profile as [degree base]. subst n. split.
    + exact (nested_boundary_of_cells Γ T ambient C cut g bound _ t u x y _ base left right equal).
    + eapply (nested_named_filler Γ T ambient C cut g bound _ t u _ x y identity); eassumption || reflexivity.
  - destruct profile as [degree base]. subst n.
    destruct (reflexivity_cell_premises Σ Γ Eq g (cell To h B l r) t u formed) as (_ & _ & _ & [_ gap]).
    change (g = h) in gap. subst h.
    split.
    + exact (nested_boundary_of_cells Γ T ambient C cut g bound _ t u x y _ base left right equal).
    + eapply (nested_named_filler Γ T ambient C cut g bound _ t u _ x y identity); eassumption || reflexivity.
  - split; [|exact I].
    exists C, cut, bound, n, x, y. exact (conj left (conj right equal)).
Qed.

Theorem named_shapeless_total_map : shapeless_total_map_case.
Proof.
  intros Γ T ambient D xs names no_shapes ins out.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (shapeless_total_map_the_cell D T xs ambient names distinct no_shapes) as witness.
  assert (one : exactly_one (is_map D xs ins out) [total_map T]).
  { inversion witness; subst.
    match goal with
    | H : map var _ = map var _ |- _ => apply PlanarMapSubstitution.map_var_names_injective in H; subst
    end.
    assumption. }
  destruct one as [map_value unique_chain].
  destruct (planar_map_chain_complete D T ambient xs names distinct ins out _ map_value) as (tau & top).
  pose proof (connected_at_root T T (SimultaneousWhiskCoherence.rooted_cut_reflexive T)) as cut.
  assert (whole_tree : planar_map_tree tau = T).
  { eapply connected_subtree_inputs_unique;
      [exact (Permutation_NoDup (Permutation_sym names) distinct)|apply planar_map_connected|exact cut| |].
    - exact (planar_map_output tau).
    - exact (planar_map_inputs tau). }
  assert (unique : forall f, planar_map_equal D T ins out tau f).
  { intro f. apply (planar_map_chain_equal D T xs names distinct ins out).
    rewrite top.
    apply unique_chain, (planar_map_chain_sound D T ambient xs names ins out). }
  assert (accepted : semantic_SC Γ T ambient (maps (map var ins) (var out))).
  { exists ins, out. split; [reflexivity|]. split; [reflexivity|]. now exists tau. }
  exists tau. split; [exact whole_tree|]. split; [exact top|]. split; [exact unique|].
  split; [exact accepted|]. split; [exact witness|exact accepted].
Qed.

Theorem named_positive_total_cell : positive_total_cell_case.
Proof.
  intros Γ T ambient D xs names g shaped together factors n.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (positive_total_cell_the_cell D T ambient xs names distinct g shaped together) as total.
  cbv zeta in total.
  destruct total as (data & canonical & degree & tau & table & labels & faces & fills & unique & kernel).
  exists (connected_at_root T T (SimultaneousWhiskCoherence.rooted_cut_reflexive T)).
  exists (positive_total_gap_bound T g n (shaped_total_gap_dimension T g shaped together)).
  exists data. split; [exact canonical|]. split; [exact degree|]. exists tau.
  split; [exact table|]. split; [exact labels|]. split; [exact faces|].
  split; [exact fills|]. split; [exact unique|].
  split.
  - intros A t u profile dimension left_value right_value.
    pose proof (kernel A t u profile dimension left_value right_value) as named.
    split; [exact named|].
    intros Σ checked formed free.
    apply (Logic.proj1 (kernel_SC_iff_semantic_SC Γ T ambient Σ checked names (cell To g A t u) formed free)).
    exact (ex_intro _ _ named).
  - intros Σ A t u checked formed free profile dimension left right.
    eapply (nested_named_filler Γ T ambient T _ g _ A t u n _ _ tau); eassumption.
Qed.

Theorem named_total_cell_gap_classification : total_cell_gap_classification.
Proof. exact total_cell_classification. Qed.
