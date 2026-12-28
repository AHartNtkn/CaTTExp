(* The binary interchanger in the actual unary planar piece, including the
   terminal point factor and the component of the piece. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu BasisTransport TensorComposition.
From CaTTExp.FreeStructure Require Import TensorInterchanger GlobeComplex GlobeInterchanger PlanarPieces.
Import ListNotations.

Local Lemma filler_respects K k (x x' y y' : nu K k) (z z' : nu K (S k)) :
  nu_equal K k x x' -> nu_equal K k y y' -> nu_equal K (S k) z z' ->
  nu_filler K k x y z -> nu_filler K k x' y' z'.
Proof.
  intros src dst middle [left right]. split.
  - eapply table_eq_trans; [apply face_respects, table_eq_sym; exact middle|].
    now eapply table_eq_trans; [exact left|exact src].
  - eapply table_eq_trans; [apply face_respects, table_eq_sym; exact middle|].
    now eapply table_eq_trans; [exact right|exact dst].
Qed.

Local Lemma transport_filler K L f (preserves : basis_map K L f) k (x y : nu K k) (z : nu K (S k)) :
  nu_filler K k x y z ->
  nu_filler L k (transport_nu K L f preserves k x) (transport_nu K L f preserves k y)
    (transport_nu K L f preserves (S k) z).
Proof.
  intros [left right]. split.
  - eapply table_eq_trans; [apply table_eq_sym, map_table_face|now apply map_table_respects].
  - eapply table_eq_trans; [apply table_eq_sym, map_table_face|now apply map_table_respects].
Qed.

Section PaddedTensor.
Context (K L : directed_complex).
Local Abbreviation M := (tensor_complex K L).
Local Abbreviation P := (tensor_complex K (tensor_complex L point_complex)).

Definition add_point_coordinate (p : dc_basis M) : dc_basis P :=
  tensor_associate K L point_complex (p,tt).

Definition drop_point_coordinate (p : dc_basis P) : dc_basis M :=
  fst (tensor_unassociate K L point_complex p).

Lemma add_point_basis : basis_map M P add_point_coordinate.
Proof.
  unfold add_point_coordinate. eapply basis_map_compose.
  - apply tensor_right_unit_inverse_basis.
  - apply tensor_associate_basis.
Qed.

Lemma drop_point_basis : basis_map P M drop_point_coordinate.
Proof.
  unfold drop_point_coordinate. eapply basis_map_compose.
  - apply tensor_unassociate_basis.
  - apply tensor_right_unit_basis.
Qed.

Definition pad_nu n : nu M n -> nu P n := transport_nu M P _ add_point_basis n.
Definition unpad_nu n : nu P n -> nu M n := transport_nu P M _ drop_point_basis n.

Local Lemma unpad_pad n (x : nu M n) : nu_equal M n (unpad_nu n (pad_nu n x)) x.
Proof. apply transport_nu_inverse. now intros [a b]. Qed.

Local Lemma pad_unpad n (y : nu P n) : nu_equal P n (pad_nu n (unpad_nu n y)) y.
Proof. apply transport_nu_inverse. now intros [a [b []]]. Qed.

Local Lemma unpad_filler k (x y : nu M k) (z : nu P (S k)) :
  nu_filler P k (pad_nu k x) (pad_nu k y) z ->
  nu_filler M k x y (unpad_nu (S k) z).
Proof.
  intro filling.
  eapply filler_respects; [apply unpad_pad|apply unpad_pad|apply table_eq_refl|].
  exact (transport_filler P M _ drop_point_basis k _ _ _ filling).
Qed.

Context (a : single_arrow_basis K) (b : single_arrow_basis L).

Definition padded_second_at_source := pad_nu 1
  (second_arrow_at K L b (arrow_source a) (source_degree_zero a) (source_augmentation_one a)).
Definition padded_first_at_target := pad_nu 1
  (first_arrow_at K L a (arrow_target b) (target_degree_zero b) (target_augmentation_one b)).
Definition padded_first_at_source := pad_nu 1
  (first_arrow_at K L a (arrow_source b) (source_degree_zero b) (source_augmentation_one b)).
Definition padded_second_at_target := pad_nu 1
  (second_arrow_at K L b (arrow_target a) (target_degree_zero a) (target_augmentation_one a)).

Lemma padded_second_first_match :
  matches P O (proj1_sig padded_second_at_source) (proj1_sig padded_first_at_target).
Proof. apply map_table_matches, second_first_match. Qed.

Lemma padded_first_second_match :
  matches P O (proj1_sig padded_first_at_source) (proj1_sig padded_second_at_target).
Proof. apply map_table_matches, first_second_match. Qed.

Definition padded_second_then_first : nu P 1 :=
  nu_compose P 1 O (Nat.lt_0_succ O) padded_second_at_source padded_first_at_target
    padded_second_first_match.
Definition padded_first_then_second : nu P 1 :=
  nu_compose P 1 O (Nat.lt_0_succ O) padded_first_at_source padded_second_at_target
    padded_first_second_match.

Local Lemma pad_second_then_first :
  nu_equal P 1 (pad_nu 1 (second_then_first K L a b)) padded_second_then_first.
Proof. apply transport_nu_compose. Qed.

Local Lemma pad_first_then_second :
  nu_equal P 1 (pad_nu 1 (first_then_second K L a b)) padded_first_then_second.
Proof. apply transport_nu_compose. Qed.

Definition padded_interchanger : nu P 2 :=
  pad_nu 2 (nu_tensor K L 1 1 (basis_arrow K a) (basis_arrow L b)).

Theorem padded_interchanger_faces :
  nu_filler P 1 padded_second_then_first padded_first_then_second padded_interchanger.
Proof.
  eapply filler_respects; [apply pad_second_then_first|apply pad_first_then_second| |].
  - apply transport_nu_respects, tensor_interchanger_is_tensor.
  - apply transport_filler, tensor_interchanger_faces.
Qed.

Theorem padded_interchanger_unique z :
  nu_filler P 1 padded_second_then_first padded_first_then_second z ->
  nu_equal P 2 z padded_interchanger.
Proof.
  intro forward.
  assert (base : nu_filler M 1 (second_then_first K L a b) (first_then_second K L a b) (unpad_nu 2 z)).
  { apply unpad_filler. eapply filler_respects;
    [apply table_eq_sym, pad_second_then_first|apply table_eq_sym, pad_first_then_second|
      apply table_eq_refl|exact forward]. }
  eapply table_eq_trans; [apply table_eq_sym, pad_unpad|].
  apply transport_nu_respects.
  eapply table_eq_trans with (y := proj1_sig (tensor_interchanger K L a b));
    [exact (tensor_interchanger_unique K L a b _ base)|apply tensor_interchanger_is_tensor].
Qed.

Theorem padded_interchanger_no_reverse z :
  ~ nu_filler P 1 padded_first_then_second padded_second_then_first z.
Proof.
  intro reverse. apply (tensor_interchanger_no_reverse K L a b (unpad_nu 2 z)).
  apply unpad_filler. eapply filler_respects;
    [apply table_eq_sym, pad_first_then_second|apply table_eq_sym, pad_second_then_first|
      apply table_eq_refl|exact reverse].
Qed.

End PaddedTensor.

Definition piece_cell_equal D T (typed : planar D T) g bound n
    (x y : piece_cells D T typed g bound n) : Prop :=
  fst x = fst y /\ nu_equal (piece_complex D T typed g) n (snd x) (snd y).

Definition piece_cell_filler D T (typed : planar D T) g bound k
    (x y : piece_cells D T typed g bound k)
    (z : piece_cells D T typed g bound (S k)) : Prop :=
  fst z = fst x /\ fst z = fst y /\
  nu_filler (piece_complex D T typed g) k (snd x) (snd y) (snd z).

Local Definition cast_complex K L n (same : K = L) (x : nu K n) : nu L n :=
  match same with eq_refl => x end.

Local Lemma cast_complex_roundtrip K L n (same : K = L) (x : nu L n) :
  cast_complex K L n same (cast_complex L K n (eq_sym same) x) = x.
Proof. now destruct same. Qed.

Local Lemma cast_complex_equal K L n (same : K = L) (x y : nu K n) :
  nu_equal L n (cast_complex K L n same x) (cast_complex K L n same y) <-> nu_equal K n x y.
Proof. now destruct same. Qed.

Local Lemma cast_complex_filler K L k (same : K = L) (x y : nu K k) (z : nu K (S k)) :
  nu_filler L k (cast_complex K L k same x) (cast_complex K L k same y)
    (cast_complex K L (S k) same z) <-> nu_filler K k x y z.
Proof. now destruct same. Qed.

Local Lemma cast_complex_matches K L n k (same : K = L) (x y : nu K n) :
  matches K k (proj1_sig x) (proj1_sig y) ->
  matches L k (proj1_sig (cast_complex K L n same x)) (proj1_sig (cast_complex K L n same y)).
Proof. now destruct same. Qed.

Local Lemma cast_complex_compose K L n k below (same : K = L) (x y : nu K n) matching :
  nu_equal L n (cast_complex K L n same (nu_compose K n k below x y matching))
    (nu_compose L n k below (cast_complex K L n same x) (cast_complex K L n same y)
      (cast_complex_matches K L n k same x y matching)).
Proof. destruct same. apply table_eq_refl. Qed.

Record ordered_arrow_piece D T (typed : planar D T) g := {
  ordered_left : directed_complex;
  ordered_right : directed_complex;
  ordered_left_arrow : single_arrow_basis ordered_left;
  ordered_right_arrow : single_arrow_basis ordered_right;
  ordered_piece_complex :
    tensor_complex ordered_left (tensor_complex ordered_right point_complex) =
      piece_complex D T typed g;
  ordered_piece_component : piece_components D T typed g
}.
Arguments ordered_left {D T typed g} _.
Arguments ordered_right {D T typed g} _.
Arguments ordered_left_arrow {D T typed g} _.
Arguments ordered_right_arrow {D T typed g} _.
Arguments ordered_piece_complex {D T typed g} _.
Arguments ordered_piece_component {D T typed g} _.

Section OrderedPiece.
Context D T (typed : planar D T) g (bound : g <= length (tree_inputs T)) (ordered : ordered_arrow_piece D T typed g).
Local Abbreviation K := (ordered_left ordered).
Local Abbreviation L := (ordered_right ordered).
Local Abbreviation a := (ordered_left_arrow ordered).
Local Abbreviation b := (ordered_right_arrow ordered).
Local Abbreviation P := (tensor_complex K (tensor_complex L point_complex)).
Local Abbreviation actual := (piece_complex D T typed g).
Local Abbreviation component := (ordered_piece_component ordered).
Local Abbreviation into n := (cast_complex P actual n (ordered_piece_complex ordered)).
Local Abbreviation out n := (cast_complex actual P n (eq_sym (ordered_piece_complex ordered))).
Local Abbreviation cells := (piece_cells D T typed g bound).

Definition ordered_piece_second_at_source := into 1 (padded_second_at_source K L a b).
Definition ordered_piece_first_at_target := into 1 (padded_first_at_target K L a b).
Definition ordered_piece_first_at_source := into 1 (padded_first_at_source K L a b).
Definition ordered_piece_second_at_target := into 1 (padded_second_at_target K L a b).

Lemma ordered_piece_second_first_match :
  matches actual O (proj1_sig ordered_piece_second_at_source) (proj1_sig ordered_piece_first_at_target).
Proof. apply cast_complex_matches, padded_second_first_match. Qed.

Lemma ordered_piece_first_second_match :
  matches actual O (proj1_sig ordered_piece_first_at_source) (proj1_sig ordered_piece_second_at_target).
Proof. apply cast_complex_matches, padded_first_second_match. Qed.

Definition ordered_piece_source : cells 1 :=
  (component, nu_compose actual 1 O (Nat.lt_0_succ O)
    ordered_piece_second_at_source ordered_piece_first_at_target ordered_piece_second_first_match).

Definition ordered_piece_target : cells 1 :=
  (component, nu_compose actual 1 O (Nat.lt_0_succ O)
    ordered_piece_first_at_source ordered_piece_second_at_target ordered_piece_first_second_match).

Definition ordered_piece_interchanger : cells 2 :=
  (component, into 2 (padded_interchanger K L a b)).

Local Lemma cast_source :
  nu_equal actual 1 (into 1 (padded_second_then_first K L a b)) (snd ordered_piece_source).
Proof. apply cast_complex_compose. Qed.

Local Lemma cast_target :
  nu_equal actual 1 (into 1 (padded_first_then_second K L a b)) (snd ordered_piece_target).
Proof. apply cast_complex_compose. Qed.

Theorem ordered_piece_interchanger_faces :
  piece_cell_filler D T typed g bound 1
    ordered_piece_source ordered_piece_target ordered_piece_interchanger.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  eapply filler_respects; [apply cast_source|apply cast_target|apply table_eq_refl|].
  apply cast_complex_filler, padded_interchanger_faces.
Qed.

Theorem ordered_piece_interchanger_unique z :
  piece_cell_filler D T typed g bound 1 ordered_piece_source ordered_piece_target z ->
  piece_cell_equal D T typed g bound 2 z ordered_piece_interchanger.
Proof.
  intros (component_z & _ & faces). split; [exact component_z|].
  assert (padded_faces :
    nu_filler P 1 (padded_second_then_first K L a b) (padded_first_then_second K L a b) (out 2 (snd z))).
  { apply (proj1 (cast_complex_filler P actual 1 (ordered_piece_complex ordered) _ _ _)).
    rewrite cast_complex_roundtrip.
    eapply filler_respects;
      [apply table_eq_sym, cast_source|apply table_eq_sym, cast_target|apply table_eq_refl|exact faces]. }
  change (nu_equal actual 2 (snd z) (into 2 (padded_interchanger K L a b))).
  rewrite <- (cast_complex_roundtrip P actual 2 (ordered_piece_complex ordered) (snd z)) at 1.
  apply cast_complex_equal. now apply padded_interchanger_unique.
Qed.

Theorem ordered_piece_interchanger_no_reverse z :
  ~ piece_cell_filler D T typed g bound 1 ordered_piece_target ordered_piece_source z.
Proof.
  intros (_ & _ & reverse). apply (padded_interchanger_no_reverse K L a b (out 2 (snd z))).
  apply (proj1 (cast_complex_filler P actual 1 (ordered_piece_complex ordered) _ _ _)).
  rewrite cast_complex_roundtrip.
  eapply filler_respects;
    [apply table_eq_sym, cast_target|apply table_eq_sym, cast_source|apply table_eq_refl|exact reverse].
Qed.

End OrderedPiece.

Section TwoArrowPiece.
Context (D : look) (first : bool) (X Y Z f alpha f' q beta q' : nat)
  (type_X : D X = star) (type_Y : D Y = star) (type_Z : D Z = star).
Local Abbreviation g := (if first then O else S O).
Local Abbreviation inner := (Vertex (single_arrow_globe f alpha f') g Y [Edge X]).
Local Abbreviation outer := (Vertex (single_arrow_globe q beta q') g Z [inner]).
Context (typed_alpha : globular D g (maps [var X] (var Y)) (single_arrow_globe f alpha f'))
  (typed_beta : globular D g (maps [var Y] (var Z)) (single_arrow_globe q beta q'))
  (distinct_alpha : NoDup (globe_vars (single_arrow_globe f alpha f')))
  (distinct_beta : NoDup (globe_vars (single_arrow_globe q beta q'))).

Local Abbreviation typed :=
  (two_arrow_tree_planar first X Y Z f alpha f' q beta q' D
    type_X type_Y type_Z typed_alpha typed_beta).
Local Abbreviation actual := (piece_complex D outer typed g).

Lemma two_arrow_piece_gap_bound : g <= length (tree_inputs outer).
Proof. destruct first; cbn; lia. Qed.

(* The list [gap_factors] is [outer; inner] in the first gap and
   [inner; outer] in the last gap. Both lists compute directly, as does
   the empty list of vertices outside the chosen gap. *)
Definition two_arrow_ordered_piece : ordered_arrow_piece D outer typed g.
Proof.
  pose (factors := gap_factors_typed D outer g typed).
  destruct first.
  - pose (v_inner := Vertex (single_arrow_globe f alpha f') O Y [Edge X]).
    pose (v_outer := Vertex (single_arrow_globe q beta q') O Z [v_inner]).
    refine {| ordered_left := vertex_complex D v_outer (Forall_inv factors);
              ordered_right := vertex_complex D v_inner (Forall_inv (Forall_inv_tail factors)) |}.
    + exact (lambda_arrow_basis D O (maps [var Y] (var Z)) q beta q' (Forall_inv factors) distinct_beta).
    + exact (lambda_arrow_basis D O (maps [var X] (var Y)) f alpha f'
        (Forall_inv (Forall_inv_tail factors)) distinct_alpha).
    + reflexivity.
    + exact tt.
  - pose (v_inner := Vertex (single_arrow_globe f alpha f') (S O) Y [Edge X]).
    pose (v_outer := Vertex (single_arrow_globe q beta q') (S O) Z [v_inner]).
    refine {| ordered_left := vertex_complex D v_inner (Forall_inv factors);
              ordered_right := vertex_complex D v_outer (Forall_inv (Forall_inv_tail factors)) |}.
    + exact (lambda_arrow_basis D (S O) (maps [var X] (var Y)) f alpha f' (Forall_inv factors) distinct_alpha).
    + exact (lambda_arrow_basis D (S O) (maps [var Y] (var Z)) q beta q'
        (Forall_inv (Forall_inv_tail factors)) distinct_beta).
    + reflexivity.
    + exact tt.
Defined.

Theorem two_arrow_piece_components_are_unit : piece_components D outer typed g = unit.
Proof. now destruct first. Qed.

Local Abbreviation cells := (piece_cells D outer typed g two_arrow_piece_gap_bound).

(* In the first gap the source composes alpha then beta. In the last gap
   it composes beta then alpha. The target is the other order. *)
Definition two_arrow_piece_source : cells 1 :=
  ordered_piece_source D outer typed g two_arrow_piece_gap_bound two_arrow_ordered_piece.
Definition two_arrow_piece_target : cells 1 :=
  ordered_piece_target D outer typed g two_arrow_piece_gap_bound two_arrow_ordered_piece.
Definition two_arrow_piece_interchanger : cells 2 :=
  ordered_piece_interchanger D outer typed g two_arrow_piece_gap_bound two_arrow_ordered_piece.

Theorem two_arrow_piece_interchanger_faces :
  piece_cell_filler D outer typed g two_arrow_piece_gap_bound 1
    two_arrow_piece_source two_arrow_piece_target two_arrow_piece_interchanger.
Proof. apply ordered_piece_interchanger_faces. Qed.

Theorem two_arrow_piece_interchanger_source_face :
  nu_equal actual 1 (nu_face actual 2 1 false (snd two_arrow_piece_interchanger))
    (nu_compose actual 1 O (Nat.lt_0_succ O)
      (ordered_piece_second_at_source D outer typed g two_arrow_ordered_piece)
      (ordered_piece_first_at_target D outer typed g two_arrow_ordered_piece)
      (ordered_piece_second_first_match D outer typed g two_arrow_ordered_piece)).
Proof. exact (proj1 (proj2 (proj2 two_arrow_piece_interchanger_faces))). Qed.

Theorem two_arrow_piece_interchanger_target_face :
  nu_equal actual 1 (nu_face actual 2 1 true (snd two_arrow_piece_interchanger))
    (nu_compose actual 1 O (Nat.lt_0_succ O)
      (ordered_piece_first_at_source D outer typed g two_arrow_ordered_piece)
      (ordered_piece_second_at_target D outer typed g two_arrow_ordered_piece)
      (ordered_piece_first_second_match D outer typed g two_arrow_ordered_piece)).
Proof. exact (proj2 (proj2 (proj2 two_arrow_piece_interchanger_faces))). Qed.

Theorem two_arrow_piece_interchanger_unique z :
  piece_cell_filler D outer typed g two_arrow_piece_gap_bound 1
    two_arrow_piece_source two_arrow_piece_target z ->
  piece_cell_equal D outer typed g two_arrow_piece_gap_bound 2 z two_arrow_piece_interchanger.
Proof. apply ordered_piece_interchanger_unique. Qed.

Theorem two_arrow_piece_interchanger_no_reverse z :
  ~ piece_cell_filler D outer typed g two_arrow_piece_gap_bound 1
    two_arrow_piece_target two_arrow_piece_source z.
Proof. apply ordered_piece_interchanger_no_reverse. Qed.

End TwoArrowPiece.
