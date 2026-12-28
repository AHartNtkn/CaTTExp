(* The orientation of the interchanger for two single-arrow bases. *)
From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.BinInt ZArith.Znat
  setoid_ring.ZArithRing Lia.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu TensorTables.
From CaTTExp.FreeStructure Require Import TensorComposition.
Import ListNotations.
Open Scope Z_scope.

Record single_arrow_basis (K : directed_complex) := {
  arrow_source : dc_basis K;
  arrow_target : dc_basis K;
  arrow_label : dc_basis K;
  source_degree_zero : dc_degree arrow_source = O;
  target_degree_zero : dc_degree arrow_target = O;
  arrow_degree_one : dc_degree arrow_label = 1%nat;
  source_augmentation_one : dc_augmentation arrow_source = 1;
  target_augmentation_one : dc_augmentation arrow_target = 1;
  arrow_faces : dc_boundary arrow_label = [(arrow_target, 1); (arrow_source, -1)];
  endpoints_distinct : arrow_source <> arrow_target;
  only_positive_label : forall c, (0 < dc_degree c)%nat -> c = arrow_label;
  single_arrow_eq_dec : forall a b : dc_basis K, {a = b} + {a <> b}
}.
Arguments arrow_source {K} _.
Arguments arrow_target {K} _.
Arguments arrow_label {K} _.
Arguments source_degree_zero {K} _.
Arguments target_degree_zero {K} _.
Arguments arrow_degree_one {K} _.
Arguments source_augmentation_one {K} _.
Arguments target_augmentation_one {K} _.
Arguments arrow_faces {K} _.
Arguments endpoints_distinct {K} _.
Arguments only_positive_label {K} _ _ _.
Arguments single_arrow_eq_dec {K} _ _ _.

Definition nu_filler K k (x y : nu K k) (z : nu K (S k)) : Prop :=
  nu_equal K k (nu_face K (S k) k false z) x /\
  nu_equal K k (nu_face K (S k) k true z) y.

Local Definition point_table K (p : dc_basis K) : table K :=
  fun i _ => match i with O => [p] | S _ => [] end.

Local Lemma point_table_cell K (p : dc_basis K) :
  dc_degree p = O -> dc_augmentation p = 1 -> nu_cell K 0 (point_table K p).
Proof.
  intros degree aug. constructor.
  - intros [|i] side; cbn [point_table]; constructor; [exact degree|constructor].
  - intros side. unfold row. cbn [point_table]. rewrite evaluate_positive_cons, aug. reflexivity.
  - intros [|i] side f; unfold row; cbn [point_table positive_chain map evaluate]; ring.
  - reflexivity.
  - intros [|i] side above; [lia|reflexivity].
Qed.

Local Definition arrow_table K (a : single_arrow_basis K) : table K :=
  fill K 0 (point_table K (arrow_source a)) (point_table K (arrow_target a)) [arrow_label a].

Local Lemma arrow_table_cell K (a : single_arrow_basis K) : nu_cell K 1 (arrow_table K a).
Proof.
  unfold arrow_table. apply fill_cell.
  - apply point_table_cell; [apply source_degree_zero|apply source_augmentation_one].
  - apply point_table_cell; [apply target_degree_zero|apply target_augmentation_one].
  - intros i side f lower. lia.
  - split; [constructor; [apply arrow_degree_one|constructor]|].
    intro f. unfold row, boundary_test.
    cbn [point_table positive_chain map evaluate]. rewrite arrow_faces. cbn [evaluate]. ring.
Qed.

Definition basis_point K (p : dc_basis K)
    (degree : dc_degree p = O) (augmentation : dc_augmentation p = 1) : nu K 0 :=
  exist _ (point_table K p) (point_table_cell K p degree augmentation).

Definition basis_arrow K (a : single_arrow_basis K) : nu K 1 :=
  exist _ (arrow_table K a) (arrow_table_cell K a).

Section TensorSquare.
Context (K L : directed_complex) (a : single_arrow_basis K) (b : single_arrow_basis L).
Local Abbreviation M := (tensor_complex K L).

Definition second_arrow_at x
    (degree : dc_degree (d := K) x = O) (aug : dc_augmentation x = 1) : nu M 1 :=
  nu_tensor K L 0 1 (basis_point K x degree aug) (basis_arrow L b).

Definition first_arrow_at y
    (degree : dc_degree (d := L) y = O) (aug : dc_augmentation y = 1) : nu M 1 :=
  nu_tensor K L 1 0 (basis_arrow K a) (basis_point L y degree aug).

Local Lemma second_arrow_zero x degree aug side :
  proj1_sig (second_arrow_at x degree aug) O side =
    [(x, if side then arrow_target b else arrow_source b)].
Proof. destruct side; reflexivity. Qed.

Local Lemma first_arrow_zero y degree aug side :
  proj1_sig (first_arrow_at y degree aug) O side =
    [(if side then arrow_target a else arrow_source a, y)].
Proof. destruct side; reflexivity. Qed.

Local Lemma second_arrow_top x degree aug side :
  proj1_sig (second_arrow_at x degree aug) (S O) side = [(x, arrow_label b)].
Proof. destruct side; reflexivity. Qed.

Local Lemma first_arrow_top y degree aug side :
  proj1_sig (first_arrow_at y degree aug) (S O) side = [(arrow_label a, y)].
Proof. destruct side; reflexivity. Qed.

Local Lemma match_zero (x y : nu M 1) :
  proj1_sig x O true = proj1_sig y O false ->
  matches M 0 (proj1_sig x) (proj1_sig y).
Proof.
  intros matching [|i] side f; unfold row.
  - now rewrite !face_at, matching.
  - now rewrite !face_above by lia.
Qed.

Lemma second_first_match :
  matches M 0
    (proj1_sig (second_arrow_at (arrow_source a) (source_degree_zero a) (source_augmentation_one a)))
    (proj1_sig (first_arrow_at (arrow_target b) (target_degree_zero b) (target_augmentation_one b))).
Proof. apply match_zero. now rewrite second_arrow_zero, first_arrow_zero. Qed.

Lemma first_second_match :
  matches M 0
    (proj1_sig (first_arrow_at (arrow_source b) (source_degree_zero b) (source_augmentation_one b)))
    (proj1_sig (second_arrow_at (arrow_target a) (target_degree_zero a) (target_augmentation_one a))).
Proof. apply match_zero. now rewrite second_arrow_zero, first_arrow_zero. Qed.

Definition second_then_first : nu M 1 :=
  nu_compose M 1 0 (Nat.lt_0_succ 0)
    (second_arrow_at (arrow_source a) (source_degree_zero a) (source_augmentation_one a))
    (first_arrow_at (arrow_target b) (target_degree_zero b) (target_augmentation_one b))
    second_first_match.

Definition first_then_second : nu M 1 :=
  nu_compose M 1 0 (Nat.lt_0_succ 0)
    (first_arrow_at (arrow_source b) (source_degree_zero b) (source_augmentation_one b))
    (second_arrow_at (arrow_target a) (target_degree_zero a) (target_augmentation_one a))
    first_second_match.

Local Lemma second_then_first_top side :
  proj1_sig second_then_first (S O) side =
    [(arrow_source a, arrow_label b); (arrow_label a, arrow_target b)].
Proof.
  unfold second_then_first. cbn [nu_compose proj1_sig compose Nat.compare].
  now rewrite second_arrow_top, first_arrow_top.
Qed.

Local Lemma first_then_second_top side :
  proj1_sig first_then_second (S O) side =
    [(arrow_label a, arrow_source b); (arrow_target a, arrow_label b)].
Proof.
  unfold first_then_second. cbn [nu_compose proj1_sig compose Nat.compare].
  now rewrite second_arrow_top, first_arrow_top.
Qed.

Local Lemma paths_parallel :
  parallel_below M 1 (proj1_sig second_then_first) (proj1_sig first_then_second).
Proof.
  intros i side f lower. assert (i = O) as -> by lia.
  unfold row, second_then_first, first_then_second. cbn [nu_compose proj1_sig compose Nat.compare].
  destruct side; now rewrite second_arrow_zero, first_arrow_zero.
Qed.

Local Definition square : dc_basis M := (arrow_label a, arrow_label b).

Local Lemma square_degree : dc_degree square = 2%nat.
Proof.
  change (dc_degree (arrow_label a) + dc_degree (arrow_label b) = 2)%nat.
  now rewrite !arrow_degree_one.
Qed.

Local Lemma only_square p : dc_degree (d := M) p = 2%nat -> p = square.
Proof.
  destruct p as [u v]. intros total. change (dc_degree u + dc_degree v = 2)%nat in total.
  assert (bounded : forall K' (c : single_arrow_basis K') (t : dc_basis K'), (dc_degree t <= 1)%nat).
  { intros K' c t. destruct (Nat.eq_dec (dc_degree t) O) as [zero|nonzero]; [lia|].
    rewrite (only_positive_label c t ltac:(lia)), arrow_degree_one. lia. }
  pose proof (bounded K a u) as left.
  pose proof (bounded L b v) as right.
  now rewrite (only_positive_label a u ltac:(lia)), (only_positive_label b v ltac:(lia)).
Qed.

Local Lemma square_admissible :
  admissible_top M 1 (proj1_sig second_then_first) (proj1_sig first_then_second) [square].
Proof.
  split; [constructor; [apply square_degree|constructor]|].
  intros f. unfold row. rewrite second_then_first_top, first_then_second_top.
  unfold boundary_test, square.
  repeat rewrite evaluate_positive_cons.
  cbn [positive_chain evaluate dc_boundary tensor_complex].
  rewrite !Z.add_0_r.
  etransitivity; [exact (evaluate_tensor_boundary K L (arrow_label a) (arrow_label b) f)|].
  rewrite !arrow_faces, arrow_degree_one. cbn [evaluate koszul_sign]. ring.
Qed.

Definition tensor_interchanger : nu M 2 :=
  exist _ (fill M 1 (proj1_sig second_then_first) (proj1_sig first_then_second) [square])
    (fill_cell M 1 _ _ _ (proj2_sig second_then_first) (proj2_sig first_then_second)
      paths_parallel square_admissible).

Theorem tensor_interchanger_is_tensor :
  nu_equal M 2 tensor_interchanger (nu_tensor K L 1 1 (basis_arrow K a) (basis_arrow L b)).
Proof.
  set (box := nu_tensor K L 1 1 (basis_arrow K a) (basis_arrow L b)).
  assert (middle : forall side, proj1_sig box 1%nat side =
    if side then [(arrow_target a, arrow_label b); (arrow_label a, arrow_source b)]
    else [(arrow_source a, arrow_label b); (arrow_label a, arrow_target b)])
    by (intros [|]; reflexivity).
  intros [|[|[|i]]] side test.
  - unfold tensor_interchanger. cbn [proj1_sig].
    rewrite fill_row_below, compose_below by lia.
    unfold row at 1. unfold second_then_first. cbn [nu_compose proj1_sig compose Nat.compare].
    destruct side; rewrite ?second_arrow_zero, ?first_arrow_zero; reflexivity.
  - unfold tensor_interchanger. cbn [proj1_sig].
    rewrite fill_row_below by lia. rewrite compose_at. unfold row.
    rewrite middle. destruct side.
    + rewrite first_then_second_top, !evaluate_positive_cons. ring.
    + now rewrite second_then_first_top.
  - unfold tensor_interchanger. cbn [proj1_sig]. unfold row. rewrite fill_at.
    destruct side; reflexivity.
  - pose proof (proj2_sig tensor_interchanger) as filled.
    pose proof (proj2_sig box) as tensor.
    unfold row. rewrite (nu_truncate _ _ _ filled) by lia.
    now rewrite (nu_truncate _ _ _ tensor) by lia.
Qed.

Lemma tensor_interchanger_faces :
  nu_filler M 1 second_then_first first_then_second tensor_interchanger.
Proof.
  unfold nu_filler, nu_equal, tensor_interchanger. cbn [nu_face proj1_sig].
  split; [apply (fill_face M 1 false)|apply (fill_face M 1 true)];
    try apply proj2_sig; apply paths_parallel.
Qed.

(* The coefficient of the positive edge (alpha, source beta) counts squares. *)
Local Definition test_coordinate (p : dc_basis M) : Z :=
  if (dc_degree (fst p) =? 1)%nat
  then if single_arrow_eq_dec b (snd p) (arrow_source b) then 1 else 0
  else 0.

Local Lemma test_coordinate_source :
  test_coordinate (arrow_label a, arrow_source b) = 1.
Proof.
  unfold test_coordinate. cbn [fst snd]. rewrite arrow_degree_one.
  destruct (single_arrow_eq_dec b (arrow_source b) (arrow_source b)); [reflexivity|contradiction].
Qed.

Local Lemma test_coordinate_target :
  test_coordinate (arrow_label a, arrow_target b) = 0.
Proof.
  unfold test_coordinate. cbn [fst snd]. rewrite arrow_degree_one.
  destruct (single_arrow_eq_dec b (arrow_target b) (arrow_source b)) as [same|]; [|reflexivity].
  exfalso. apply (endpoints_distinct b). now symmetry.
Qed.

Local Lemma test_coordinate_left_endpoint (x : dc_basis K) :
  dc_degree x = O -> test_coordinate (x, arrow_label b) = 0.
Proof. intros grade. unfold test_coordinate. cbn [fst snd]. now rewrite grade. Qed.

Local Lemma second_then_first_coordinate side :
  row M (proj1_sig second_then_first) 1 side test_coordinate = 0.
Proof.
  unfold row. rewrite second_then_first_top.
  cbn [positive_chain map evaluate].
  rewrite test_coordinate_left_endpoint, test_coordinate_target by apply source_degree_zero.
  ring.
Qed.

Local Lemma first_then_second_coordinate side :
  row M (proj1_sig first_then_second) 1 side test_coordinate = 1.
Proof.
  unfold row. rewrite first_then_second_top.
  cbn [positive_chain map evaluate].
  rewrite test_coordinate_left_endpoint, test_coordinate_source by apply target_degree_zero.
  ring.
Qed.

Local Lemma square_boundary_coordinate : boundary_test M test_coordinate square = 1.
Proof.
  unfold boundary_test, square. cbn [dc_boundary tensor_complex].
  etransitivity; [exact (evaluate_tensor_boundary K L (arrow_label a) (arrow_label b) test_coordinate)|].
  rewrite !arrow_faces, arrow_degree_one. cbn [evaluate koszul_sign].
  rewrite (test_coordinate_left_endpoint _ (target_degree_zero a)),
    (test_coordinate_left_endpoint _ (source_degree_zero a)), test_coordinate_target, test_coordinate_source.
  ring.
Qed.

Local Lemma count_squares c :
  Forall (fun p => dc_degree (d := M) p = 2%nat) c ->
  evaluate (positive_chain c) (boundary_test M test_coordinate) = Z.of_nat (length c).
Proof.
  induction 1 as [|p c grade _ IH]; [reflexivity|].
  apply only_square in grade. subst p.
  rewrite evaluate_positive_cons, square_boundary_coordinate, IH.
  cbn [length]. rewrite Nat2Z.inj_succ. lia.
Qed.

Local Lemma filler_has_admissible_top (x y : nu M 1) (z : nu M 2) :
  parallel_below M 1 (proj1_sig x) (proj1_sig y) ->
  nu_filler M 1 x y z ->
  admissible_top M 1 (proj1_sig x) (proj1_sig y) (proj1_sig z (S (S O)) false).
Proof.
  intros parallel [source target].
  apply (proj2 (filler_top_iff M 1 _ _ _ (proj2_sig x) (proj2_sig y) parallel)).
  exists (proj1_sig z). split; [apply proj2_sig|]. split; [exact source|].
  split; [exact target|reflexivity].
Qed.

Local Lemma forward_top (z : nu M 2) :
  nu_filler M 1 second_then_first first_then_second z ->
  proj1_sig z (S (S O)) false = [square].
Proof.
  intros between. apply (filler_has_admissible_top _ _ _ paths_parallel) in between.
  destruct between as [homogeneous balance].
  specialize (balance test_coordinate).
  rewrite count_squares, first_then_second_coordinate, second_then_first_coordinate in balance
    by exact homogeneous.
  assert ((length (proj1_sig z (S (S O)) false)) = 1%nat) as exactly_one by lia.
  destruct (proj1_sig z (S (S O)) false) as [|p [|p' rest]]; cbn [length] in exactly_one; try discriminate.
  apply Forall_inv in homogeneous. now rewrite (only_square p homogeneous).
Qed.

Theorem tensor_interchanger_unique (z : nu M 2) :
  nu_filler M 1 second_then_first first_then_second z ->
  nu_equal M 2 z tensor_interchanger.
Proof.
  intros forward. pose proof (forward_top z forward) as top.
  destruct forward as [source target].
  destruct tensor_interchanger_faces as [source' target'].
  apply (filler_eq_from_top M 1 (proj1_sig second_then_first) (proj1_sig first_then_second));
    try apply proj2_sig; try assumption.
  rewrite top. unfold tensor_interchanger. cbn [proj1_sig]. now rewrite fill_at.
Qed.

Theorem tensor_interchanger_no_reverse :
  forall z : nu M 2, ~ nu_filler M 1 first_then_second second_then_first z.
Proof.
  intros z reverse.
  assert (parallel : parallel_below M 1 (proj1_sig first_then_second) (proj1_sig second_then_first)).
  { intros i side f lower. symmetry. now apply paths_parallel. }
  apply (filler_has_admissible_top _ _ _ parallel) in reverse.
  destruct reverse as [homogeneous balance]. specialize (balance test_coordinate).
  rewrite count_squares, first_then_second_coordinate, second_then_first_coordinate in balance
    by exact homogeneous.
  lia.
Qed.

End TensorSquare.
