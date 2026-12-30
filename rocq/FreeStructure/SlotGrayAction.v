From Stdlib Require Import Lists.List ZArith.BinInt.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex BasisTransport BasisAtoms Nu TensorTables TensorComposition
  PlanarPieces PlanarMaps SlotGeometry SlotLabels SlotPlugging NuStrictMaps.

Local Definition basis_component_map A K B L
    (choose : A -> B * {f : dc_basis K -> dc_basis L | basis_map K L f}) :
    strict_component_map A K B L.
Proof.
  refine {| strict_action := fun n x =>
    let target := choose (fst x) in
    (fst target, transport_nu K L (proj1_sig (snd target)) (proj2_sig (snd target)) n (snd x)) |}.
  - intros n [a x] [a' y] [same equal]. cbn in same. subst a'. split; [reflexivity|].
    apply transport_nu_respects, equal.
  - intros n k s [a x] below. split; [reflexivity|]. apply map_table_face.
  - intros n [a x]. split; [reflexivity|]. intros i s test. reflexivity.
  - intros n k below a x y meeting. cbn [fst snd]. repeat split.
    + apply map_table_matches, meeting.
    + apply map_table_compose.
Defined.

Definition slot_gray_labels D insert old new ityped otyped ig og ib ob
    (slot : slot_context insert old new)
    (outer_distinct : NoDup (tree_vars old)) (inner_distinct : NoDup (tree_vars insert))
    (distinct : NoDup (tree_vars new))
    (outer : piece_components D old otyped og) (inner : piece_components D insert ityped ig) :
    {labels : nat -> nat | zero_vertex_labels D new labels} :=
  plug_piece_labels D insert old new ityped otyped ig og ib ob 0 0
    (piece_reference_point D old otyped og ob outer)
    (piece_reference_point D insert ityped ig ib inner)
    (slot_context_plug slot) outer_distinct inner_distinct distinct.

Definition slot_gray_left_neighbour D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ib ob outer_distinct inner_distinct distinct :
    let h := length (slot_inputs (slot_context_left slot)) in
    strict_component_map
      (piece_components D old otyped h * piece_components D insert ityped 0)%type
      (tensor_complex (piece_complex D old otyped h) (piece_complex D insert ityped 0))
      (piece_components D new ntyped h) (piece_complex D new ntyped h) :=
  let h := length (slot_inputs (slot_context_left slot)) in
  basis_component_map _ _ _ _ (fun parts =>
    let labels := slot_gray_labels D insert old new ityped otyped 0 h ib ob slot
      outer_distinct inner_distinct distinct (fst parts) (snd parts) in
    let choices := gap_shapes_use_zero_labels D new h _ (proj2_sig labels) in
    (piece_component_from_labels D new ntyped h _ (proj2 choices),
     vertex_slot_map D (proj1_sig labels) _ _ _
       (gap_factors_typed D old h otyped) (gap_factors_typed D insert 0 ityped)
       (gap_factors_typed D new h ntyped) (left_neighbour_vertex_layout insert old new slot)
       (proj1 choices))).

Definition slot_gray_right_neighbour D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ib ob outer_distinct inner_distinct distinct :
    let h := length (slot_inputs (slot_context_left slot)) in
    let a := length (tree_inputs insert) in
    strict_component_map
      (piece_components D insert ityped a * piece_components D old otyped (S h))%type
      (tensor_complex (piece_complex D insert ityped a) (piece_complex D old otyped (S h)))
      (piece_components D new ntyped (h+a)) (piece_complex D new ntyped (h+a)) :=
  let h := length (slot_inputs (slot_context_left slot)) in
  let a := length (tree_inputs insert) in
  basis_component_map _ _ _ _ (fun parts =>
    let labels := slot_gray_labels D insert old new ityped otyped a (S h) ib ob slot
      outer_distinct inner_distinct distinct (snd parts) (fst parts) in
    let choices := gap_shapes_use_zero_labels D new (h+a) _ (proj2_sig labels) in
    (piece_component_from_labels D new ntyped (h+a) _ (proj2 choices),
     vertex_slot_map D (proj1_sig labels) _ _ _
       (gap_factors_typed D insert a ityped) (gap_factors_typed D old (S h) otyped)
       (gap_factors_typed D new (h+a) ntyped) (right_neighbour_vertex_layout insert old new slot)
       (proj1 choices))).

Theorem slot_gray_left_pure D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ib ob nb n m outer_distinct inner_distinct distinct :
    let h := length (slot_inputs (slot_context_left slot)) in
    forall (x : piece_cells D old otyped h ob n) (y : piece_cells D insert ityped 0 ib m),
    strict_action (slot_gray_left_neighbour D insert old new ityped otyped ntyped slot ib ob
      outer_distinct inner_distinct distinct) (n+m) ((fst x, fst y), nu_tensor _ _ n m (snd x) (snd y)) =
    slot_plug_left_neighbour D insert old new ityped otyped ntyped slot ib ob nb n m
      x y outer_distinct inner_distinct distinct.
Proof. reflexivity. Qed.

Theorem slot_gray_right_pure D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ib ob nb n m outer_distinct inner_distinct distinct :
    let h := length (slot_inputs (slot_context_left slot)) in
    let a := length (tree_inputs insert) in
    forall (x : piece_cells D old otyped (S h) ob n) (y : piece_cells D insert ityped a ib m),
    strict_action (slot_gray_right_neighbour D insert old new ityped otyped ntyped slot ib ob
      outer_distinct inner_distinct distinct) (m+n) ((fst y, fst x), nu_tensor _ _ m n (snd y) (snd x)) =
    slot_plug_right_neighbour D insert old new ityped otyped ntyped slot ib ob nb n m
      x y outer_distinct inner_distinct distinct.
Proof. reflexivity. Qed.

Local Definition unary_slot_basis D labels source target
    (typed : Forall (vertex_globular D) source) (typed' : Forall (vertex_globular D) target)
    (layout : vertex_slot_layout source target)
    (zeroes : Forall (fun V => vertex_zero_at D (labels (root V)) V) target) :
    {f : dc_basis (tensor_product (vertex_complexes D source typed)) ->
         dc_basis (tensor_product (vertex_complexes D target typed')) |
       basis_map _ _ f} :=
  let K := tensor_product (vertex_complexes D source typed) in
  let selected := vertex_slot_map D labels nil source target (Forall_nil _) typed typed' layout zeroes in
  exist _ _ (basis_map_compose K (tensor_complex point_complex K) _ (fun a => (tt,a))
    (proj1_sig selected) (tensor_left_unit_inverse_basis K) (proj2_sig selected)).

Definition slot_whisker_outer D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob
    (y : piece_cells D insert ityped ig ib 0) outer_distinct inner_distinct distinct :
    strict_component_map (piece_components D old otyped og) (piece_complex D old otyped og)
      (piece_components D new ntyped (outer_image slot og))
      (piece_complex D new ntyped (outer_image slot og)) :=
  let ng := outer_image slot og in
  basis_component_map _ _ _ _ (fun component =>
    let labels := plug_piece_component_labels D insert old new ityped otyped ig og ib ob
      true false 0 0 (piece_reference_point D old otyped og ob component) y
      (slot_context_plug slot) outer_distinct inner_distinct distinct in
    let choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig labels) in
    (piece_component_from_labels D new ntyped ng _ (proj2 choices),
     unary_slot_basis D (proj1_sig labels) _ _ (gap_factors_typed D old og otyped)
       (gap_factors_typed D new ng ntyped) (outer_vertex_layout insert old new slot og) (proj1 choices))).

Definition slot_whisker_inner D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob
    (x : piece_cells D old otyped og ob 0) outer_distinct inner_distinct distinct :
    strict_component_map (piece_components D insert ityped ig) (piece_complex D insert ityped ig)
      (piece_components D new ntyped (inner_image slot ig))
      (piece_complex D new ntyped (inner_image slot ig)) :=
  let ng := inner_image slot ig in
  basis_component_map _ _ _ _ (fun component =>
    let labels := plug_piece_component_labels D insert old new ityped otyped ig og ib ob
      false true 0 0 x (piece_reference_point D insert ityped ig ib component)
      (slot_context_plug slot) outer_distinct inner_distinct distinct in
    let choices := gap_shapes_use_zero_labels D new ng _ (proj2_sig labels) in
    (piece_component_from_labels D new ntyped ng _ (proj2 choices),
     unary_slot_basis D (proj1_sig labels) _ _ (gap_factors_typed D insert ig ityped)
       (gap_factors_typed D new ng ntyped) (inner_vertex_layout insert old new slot ig) (proj1 choices))).

Local Lemma unary_slot_comparison D labels source target typed typed' layout zeroes
    n (x : nu (tensor_product (vertex_complexes D source typed)) n) :
    let action := unary_slot_basis D labels source target typed typed' layout zeroes in
    nu_equal (tensor_product (vertex_complexes D target typed')) n
      (transport_nu _ _ (proj1_sig action) (proj2_sig action) n x)
      (vertex_slot_tensor D labels nil source target (Forall_nil _) typed typed' layout zeroes
        0 n nu_tensor_unit x).
Proof.
  intros selected i s test.
  unfold vertex_slot_tensor, vertex_slot_nu, transport_nu, nu_tensor. cbn [proj1_sig].
  rewrite !row_map_table, tensor_row_left_zero by exact (proj2_sig nu_tensor_unit).
  assert (unit_row : forall f, row point_complex (proj1_sig nu_tensor_unit) 0 false f = f tt).
  { intro f. unfold row. change (evaluate (positive_chain (tt :: nil)) f = f tt).
    now rewrite evaluate_positive_cons, Z.add_0_r. }
  change (row _ (proj1_sig x) i s (fun b => test (proj1_sig selected b)) =
    row point_complex (proj1_sig nu_tensor_unit) 0 false
      (fun a => row _ (proj1_sig x) i s
        (fun b => test (proj1_sig (vertex_slot_map D labels nil source target
          (Forall_nil _) typed typed' layout zeroes) (a,b))))).
  now rewrite unit_row.
Qed.

Theorem slot_whisker_outer_pure D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob nb n
    (x : piece_cells D old otyped og ob n) (y : piece_cells D insert ityped ig ib 0)
    outer_distinct inner_distinct distinct :
    piece_cell_equal D new ntyped (outer_image slot og) nb n
      (strict_action (slot_whisker_outer D insert old new ityped otyped ntyped slot ig og ib ob
        y outer_distinct inner_distinct distinct) n x)
      (slot_plug_outer D insert old new ityped otyped ntyped slot ig og ib ob nb n
        x y outer_distinct inner_distinct distinct).
Proof. split; [reflexivity|apply unary_slot_comparison]. Qed.

Theorem slot_whisker_inner_pure D insert old new ityped otyped ntyped
    (slot : slot_context insert old new) ig og ib ob nb n
    (x : piece_cells D old otyped og ob 0) (y : piece_cells D insert ityped ig ib n)
    outer_distinct inner_distinct distinct :
    piece_cell_equal D new ntyped (inner_image slot ig) nb n
      (strict_action (slot_whisker_inner D insert old new ityped otyped ntyped slot ig og ib ob
        x outer_distinct inner_distinct distinct) n y)
      (slot_plug_inner D insert old new ityped otyped ntyped slot ig og ib ob nb n
        x y outer_distinct inner_distinct distinct).
Proof. split; [reflexivity|apply unary_slot_comparison]. Qed.
