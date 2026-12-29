(* The actual symbols for the faces and endpoints of a generic arrow tensor. *)
From Stdlib Require Import Arith.Wf_nat.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowFuel ArrowSlotEvaluation
  ArrowTensorArgumentsValue ArrowTensorBoundaryRows ArrowTensorBoundarySyntax ArrowTensorLabels ArrowTensorMapShape
  ArrowTensorRecursiveValue ArrowTensorTemplate ArrowTensorTemplatePasting ArrowTensorTemplateTyping
  ArrowTensorTopCells WhiskScope CompositeBoundarySyntax CompositeEvaluation CompositeScope CompositeTemplate
  ConeSubstitution CompositionSubstitution ReflexivityTemplate.
Import ListNotations.

Lemma named_shape_upto names H i :
  Forall (named_term names) (shape_args H) -> Forall (named_term names) (shape_args (upto i H)).
Proof.
  rewrite !indexed_shape_arguments. intros [base named_faces].
  split; [exact base|]. intros j inside. rewrite upto_dimension in inside.
  unfold src, tgt, upto. cbn [faces]. rewrite !nth_firstn.
  rewrite (Logic.proj2 (Nat.ltb_lt j i) ltac:(lia)). apply named_faces. lia.
Qed.

Lemma directed_hom_faces H :
  all_to (ty_of H) -> Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces H).
Proof.
  intro directed. apply Forall_forall. intros f appears.
  destruct (In_nth _ _ dface appears) as (i & inside & <-). now apply composite_directed_kind.
Qed.

Definition tensor_actual_face_label H (last : bool) i :=
  3 + shape_size H - (if last then S (shape_size (upto i H)) else shape_size (upto i H)).

Lemma tensor_actual_face_term H last i :
  i < dim H ->
  term (face last i (arrow_tensor_template_local_hom H)) = var (tensor_actual_face_label H last i).
Proof.
  intro inside. unfold arrow_tensor_template_local_hom.
  rewrite <- selected_face_substitution by now rewrite generic_dimension.
  cbn [sub_cel term face]. unfold src, tgt. rewrite composite_generic_face by exact inside.
  unfold tensor_actual_face_label. now destruct last.
Qed.

Lemma tensor_actual_face_label_bounds H last i :
  i < dim H ->
  3 <= tensor_actual_face_label H last i < arrow_tensor_template_output H.
Proof.
  intro inside. pose proof (composite_upto_size H i ltac:(lia)) as width.
  unfold tensor_actual_face_label, arrow_tensor_template_output. destruct last; lia.
Qed.

Lemma tensor_actual_last_label H last :
  0 < dim H ->
  tensor_actual_face_label H last (pred (dim H)) = if last then 4 else 5.
Proof.
  intro positive. pose proof (composite_upto_size H (pred (dim H)) ltac:(lia)).
  unfold tensor_actual_face_label. destruct last; lia.
Qed.

Lemma tensor_actual_context_width left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  length (arrow_tensor_template_ctx H) = 4 + shape_size H.
Proof.
  pose proof (arrow_tensor_template_context_length left X right Z fs) as width.
  cbn zeta in *. rewrite width. unfold arrow_tensor_template_output, shape_size. cbn [base_of].
  rewrite length_app. cbn [length]. lia.
Qed.

Lemma tensor_actual_named left X right Z fs :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) fs in
  Forall (named_term (arrow_tensor_template_names H)) (shape_args (arrow_tensor_template_local_hom H)).
Proof.
  cbn zeta. set (H := Hom _ _ _).
  unfold arrow_tensor_template_local_hom. rewrite shape_args_substitution, reflexivity_generic_args.
  unfold vs, sub_args. rewrite map_map. apply Forall_map, Forall_forall. intros i possible.
  apply in_seq in possible. exists (4 + shape_size H - 1 - i). split; [reflexivity|].
  unfold arrow_tensor_template_names. apply in_seq.
  pose proof (tensor_actual_context_width left X right Z fs) as width.
  cbn zeta in width. fold H in width. rewrite width. lia.
Qed.

Section Ambient.
Context (left : list tm) (X : tm) (right : list tm) (Z : tm) (fs : list (kind * tm * tm)).
Context (directed : Forall (fun f : kind * tm * tm => fst (fst f) = To) fs).
Let H := Hom (Some (left ++ X :: right,Z)) (length left) fs.
Let K := arrow_tensor_template_local_hom H.
Let J := arrow_tensor_template_local_slot H.
Let o := arrow_tensor_template_output H.
Let l := length left.
Let r := length right.
Let L := arrow_map_left o l r.
Let R := arrow_map_right o r.
Let I := arrow_map_slot o r.
Let ns := arrow_tensor_template_names H.
Let J' := Slot (var I) (var 2) (var 1) (var 0) l.
Context (D : look) (lookup : forall c, D c = arrow_tensor_template_look H c).

Lemma tensor_ambient_slot_raw : J = J'.
Proof. apply arrow_tensor_template_local_slot_indices. Qed.

Lemma tensor_ambient_shape i :
  upto i K = Hom (Some (map var (L ++ I :: R), var o)) l (faces (upto i K)).
Proof.
  destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as (base & gap & _).
  fold H K o l r in base, gap. unfold arrow_map_sources in base. fold L R I in base.
  unfold upto. now rewrite base, gap.
Qed.

Lemma tensor_ambient_prefix_dimension i :
  i <= dim H -> dim (upto i K) = i.
Proof.
  intro inside. destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as (_ & _ & depth).
  fold H K in depth. now rewrite upto_dimension, depth, Nat.min_l.
Qed.

Lemma tensor_ambient_prefix_directed i :
  i <= dim H -> Forall (fun f : kind * tm * tm => fst (fst f) = To) (faces (upto i K)).
Proof.
  intro inside. apply directed_hom_faces, directed_hom_prefix.
  - destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as (_ & _ & depth). fold H K in depth. now rewrite depth.
  - apply directed_hom_from_faces.
    + destruct (arrow_tensor_template_local_hom_shape left X right Z fs) as (base & _).
      fold H K in base. now rewrite base.
    + intros j valid. unfold composite_face_kind.
      pose proof (arrow_tensor_template_local_directed H directed) as kinds.
      fold K in kinds. rewrite Forall_forall in kinds. apply kinds. now apply nth_In.
Qed.

Lemma tensor_ambient_prefix_named i : Forall (named_term ns) (shape_args (upto i K)).
Proof. apply named_shape_upto. apply tensor_actual_named. Qed.

Lemma tensor_ambient_prefix_face b i j :
  j < i -> i <= dim H ->
  face b j (upto i K) = Cel (upto j K) (var (tensor_actual_face_label H b j)).
Proof.
  intros below inside. rewrite arrow_tensor_nested_face by exact below.
  change (Cel (upto j K) (term (face b j K)) = Cel (upto j K) (var (tensor_actual_face_label H b j))).
  unfold K. now rewrite tensor_actual_face_term by lia.
Qed.

Lemma tensor_ambient_end_term i c side :
  i <= dim H -> 3 <= c < o ->
  value_of D ns (term (at_end J side (Cel (upto i K) (var c))))
    [arrow_tensor_generator L R c (if side then 1 else 2)].
Proof.
  intros inside vertex. pose proof (tensor_ambient_prefix_named i) as named.
  rewrite tensor_ambient_slot_raw.
  rewrite (tensor_ambient_shape i) in named |- *.
  eapply tensor_at_end_value; try eassumption.
  now apply tensor_ambient_prefix_directed.
Qed.

Lemma tensor_ambient_end_base i side :
  base_of (end_hom J side (upto i K)) = Some (map var (L++R), var o).
Proof.
  rewrite tensor_ambient_shape, !map_app. cbn [map].
  apply arrow_tensor_end_base_at_slot.
  rewrite length_map. unfold L, arrow_map_left. rewrite length_rev, length_seq.
  now rewrite tensor_ambient_slot_raw.
Qed.

Lemma tensor_ambient_endpoint_value i c side :
  i <= dim H -> 3 <= c < o ->
  tensor_value D ns (L ++ R) o l
    (arrow_tensor_endpoint J (upto i K) side (term (at_end J side (Cel (upto i K) (var c)))))
    [arrow_tensor_generator L R c (if side then 1 else 2)].
Proof.
  intros inside vertex.
  assert (end_base : base_of (end_hom J side (upto i K)) = Some (map var (L++R), var o)).
  { apply tensor_ambient_end_base. }
  constructor.
  - exact end_base.
  - change (I_at J = l). now rewrite tensor_ambient_slot_raw.
  - apply directed_hom_from_faces.
    + change (base_of (end_hom J side (upto i K)) <> None). now rewrite end_base.
    + intros j bound. unfold composite_face_kind.
      pose proof (arrow_tensor_endpoint_directed J (upto i K) side
        (term (at_end J side (Cel (upto i K) (var c)))) (tensor_ambient_prefix_directed i inside)) as kinds.
      unfold arrow_tensor_directed_faces in kinds. rewrite Forall_forall in kinds.
      apply kinds. now apply nth_In.
  - apply indexed_shape_arguments. split.
    + change (Forall (evaluable D ns)
        (match base_of (end_hom J side (upto i K)) with Some (Xs,Y) => Xs ++ [Y] | None => [] end)).
      rewrite end_base. apply Forall_app. split.
      * apply Forall_map, Forall_forall. intros x appears.
        pose proof (tensor_label_external left X right Z fs D lookup) as declared.
        fold H o l r L R ns in declared. apply Forall_forall with (x := x) in declared; [|exact appears].
        destruct declared as [present _]. eexists. eapply tensor_label_values; eassumption.
      * constructor; [|constructor]. eexists. apply tensor_label_values; try eassumption.
        apply (tensor_label_member left X right Z fs). fold H o l r. lia.
    + intros j lower.
      change (j < dim (hom_of (arrow_tensor_endpoint J (upto i K) side (var 0)))) in lower.
      rewrite arrow_tensor_endpoint_dimension, tensor_ambient_prefix_dimension in lower by exact inside.
      assert (face_value : forall last,
        evaluable D ns (term (at_end J side (face last j (upto i K))))).
      { intro last. rewrite tensor_ambient_prefix_face by assumption.
        eexists. apply tensor_ambient_end_term; [lia|].
        apply tensor_actual_face_label_bounds. lia. }
      split.
      * unfold arrow_tensor_endpoint. cbn [hom_of]. change (evaluable D ns (term (face false j (end_hom J side (upto i K))))).
        rewrite end_hom_face_term by (rewrite tensor_ambient_prefix_dimension; lia). apply face_value.
      * unfold arrow_tensor_endpoint. cbn [hom_of]. change (evaluable D ns (term (face true j (end_hom J side (upto i K))))).
        rewrite end_hom_face_term by (rewrite tensor_ambient_prefix_dimension; lia). apply face_value.
  - now apply tensor_ambient_end_term.
  - constructor; [|constructor]. eapply tensor_label_piece; try eassumption. destruct side; lia.
Qed.

Definition tensor_ambient_at_end i c side :=
  arrow_tensor_endpoint J (upto i K) side (term (at_end J side (Cel (upto i K) (var c)))).

Definition tensor_ambient_at_arrow i c := at_arrow J (Cel (upto i K) (var c)).

Definition tensor_ambient_cylinder_boundary i c :=
  arrow_tensor_boundary J (upto i K)
    (term (at_end J false (Cel (upto i K) (var c))))
    (term (at_end J true (Cel (upto i K) (var c)))) (pred i).

Lemma tensor_ambient_boundary_values i c :
  0 < i <= dim H -> 3 <= c < o ->
  (forall j x, j < i -> 3 <= x < o ->
    tensor_value D ns (L ++ R) o l (tensor_ambient_at_arrow j x) [arrow_tensor_generator L R x 0]) ->
  let '(s,t) := tensor_ambient_cylinder_boundary i c in
  tensor_value D ns (L ++ R) o l s
    [arrow_tensor_generator L R (tensor_actual_face_label H false (pred i)) 0;
     arrow_tensor_generator L R c (if Nat.even (pred i) then 1 else 2)] /\
  tensor_value D ns (L ++ R) o l t
    [arrow_tensor_generator L R c (if Nat.even (pred i) then 2 else 1);
     arrow_tensor_generator L R (tensor_actual_face_label H true (pred i)) 0].
Proof.
  intros [positive available] vertex lower. cbn zeta.
  set (j := pred i). assert (smaller : j < i) by (unfold j; lia).
  assert (dimension : dim (upto i K) = i) by now apply tensor_ambient_prefix_dimension.
  assert (arity : l <= length (L ++ R)).
  { rewrite length_app. unfold L, arrow_map_left. rewrite length_rev, length_seq. lia. }
  assert (objects : Forall (fun x => D x = star) (L ++ R)).
  { eapply Forall_impl; [|eapply tensor_label_external; eassumption].
    intros x [_ object]. exact object. }
  assert (side_values : forall last m, m < i ->
    tensor_value D ns (L ++ R) o l (at_arrow J (face last m (upto i K)))
      [arrow_tensor_generator L R (tensor_actual_face_label H last m) 0]).
  { intros last m before. rewrite tensor_ambient_prefix_face by assumption.
    apply lower; [exact before|]. apply tensor_actual_face_label_bounds. lia. }
  assert (side_dimension : forall last, dim (hom_of (at_arrow J (face last j (upto i K)))) = S j).
  { intros last. rewrite at_arrow_dimension. cbn [face hom_of].
    rewrite upto_dimension, dimension, Nat.min_l by lia. reflexivity. }
  assert (pad_values : forall after side,
    tensor_value D ns (L ++ R) o l (arrow_tensor_pad J (upto i K) after j (tensor_ambient_at_end i c side))
      [arrow_tensor_generator L R c (if side then 1 else 2)]).
  { intros after side. apply arrow_tensor_pad_value; try assumption.
    - unfold tensor_ambient_at_end. now rewrite arrow_tensor_endpoint_dimension, dimension.
    - lia.
    - now apply tensor_ambient_endpoint_value.
    - intros last m before. eexists. apply side_values. lia. }
  assert (pad_dimension : forall after side,
    dim (hom_of (arrow_tensor_pad J (upto i K) after j (tensor_ambient_at_end i c side))) = i).
  { intros after side. unfold tensor_ambient_at_end.
    rewrite arrow_tensor_pad_dimension.
    - now rewrite arrow_tensor_endpoint_dimension, dimension.
    - rewrite arrow_tensor_endpoint_dimension, dimension. lia.
    - rewrite dimension. lia. }
  assert (i_dimension : i = S j) by (unfold j; lia).
  assert (pick : forall side,
    arrow_tensor_endpoint J (upto i K) side
      (if side then term (at_end J true (Cel (upto i K) (var c)))
       else term (at_end J false (Cel (upto i K) (var c)))) = tensor_ambient_at_end i c side).
  { now destruct side. }
  unfold tensor_ambient_cylinder_boundary, arrow_tensor_boundary. fold j.
  cbn zeta. rewrite !pick. unfold arrow_tensor_endpoint_side.
  assert (pick_true : Bool.eqb true (Nat.even j) = Nat.even j) by now destruct (Nat.even j).
  assert (pick_false : Bool.eqb false (Nat.even j) = negb (Nat.even j)) by now destruct (Nat.even j).
  rewrite pick_true, pick_false.
  change (tensor_value D ns (L ++ R) o l
    (arrow_tensor_join true j (at_arrow J (face false j (upto i K)))
      (arrow_tensor_pad J (upto i K) true j (tensor_ambient_at_end i c (Nat.even j))))
    [arrow_tensor_generator L R (tensor_actual_face_label H false j) 0;
     arrow_tensor_generator L R c (if Nat.even j then 1 else 2)] /\
    tensor_value D ns (L ++ R) o l
    (arrow_tensor_join true j (arrow_tensor_pad J (upto i K) false j (tensor_ambient_at_end i c (negb (Nat.even j))))
      (at_arrow J (face true j (upto i K))))
    [arrow_tensor_generator L R c (if Nat.even j then 2 else 1);
     arrow_tensor_generator L R (tensor_actual_face_label H true j) 0]).
  split.
  - pose proof (arrow_tensor_join_value D ns (L ++ R) o l true j
      (at_arrow J (face false j (upto i K)))
      (arrow_tensor_pad J (upto i K) true j (tensor_ambient_at_end i c (Nat.even j)))
      _ _ arity objects ltac:(rewrite side_dimension; lia) (eq_trans (pad_dimension true (Nat.even j)) i_dimension)
      (or_introl eq_refl) (side_values false j smaller) (pad_values true (Nat.even j))) as comp.
    now rewrite side_dimension, Nat.eqb_refl in comp.
  - pose proof (arrow_tensor_join_value D ns (L ++ R) o l true j
      (arrow_tensor_pad J (upto i K) false j (tensor_ambient_at_end i c (negb (Nat.even j))))
      (at_arrow J (face true j (upto i K)))
      _ _ arity objects ltac:(rewrite pad_dimension; lia) (side_dimension true)
      (or_introl eq_refl) (pad_values false (negb (Nat.even j))) (side_values true j smaller)) as comp.
    assert (same : (dim (hom_of (arrow_tensor_pad J (upto i K) false j
      (tensor_ambient_at_end i c (negb (Nat.even j))))) =? S j) = true).
    { apply Nat.eqb_eq. now rewrite pad_dimension. }
    rewrite same in comp.
    assert (other : (if negb (Nat.even j) then 1 else 2) = (if Nat.even j then 2 else 1))
      by now destruct (Nat.even j).
    rewrite other in comp. exact comp.
Qed.

Definition tensor_ambient_schema_below :=
  forall left' X' right' Z' fs',
  length fs' < dim H ->
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs' ->
  let H' := Hom (Some (left' ++ X' :: right', Z')) (length left') fs' in
  let o' := arrow_tensor_template_output H' in
  the_cell (now (arrow_tensor_template_ctx H') (arrow_tensor_template_state H'))
    (arrow_tensor_template_names H') (arrow_tensor_template_result H')
    [arrow_tensor_generator (arrow_map_left o' (length left') (length right'))
      (arrow_map_right o' (length right')) 3 0].

Lemma tensor_ambient_cylinders :
  tensor_ambient_schema_below ->
  forall i c, i < dim H -> 3 <= c < o ->
  tensor_value D ns (L ++ R) o l (tensor_ambient_at_arrow i c) [arrow_tensor_generator L R c 0].
Proof.
  intros smaller. induction i as [i IH] using lt_wf_ind. intros c inside vertex.
  assert (shape : upto i K =
    Hom (Some (map var L ++ var I :: map var R, var o)) (length (map var L)) (faces (upto i K))).
  { rewrite tensor_ambient_shape at 1. rewrite map_app. cbn [map].
    unfold L, arrow_map_left. now rewrite !length_map, length_rev, length_seq. }
  assert (extent : length (faces (upto i K)) = i).
  { change (dim (upto i K) = i). apply tensor_ambient_prefix_dimension. lia. }
  assert (top : value_of D ns (term (tensor_ambient_at_arrow i c)) [arrow_tensor_generator L R c 0]).
  { pose proof (smaller (map var L) (var I) (map var R) (var o) (faces (upto i K))
      ltac:(lia) (tensor_ambient_prefix_directed i ltac:(lia))) as typed.
    cbn zeta in typed. rewrite <- shape in typed.
    unfold tensor_ambient_at_arrow.
    rewrite tensor_ambient_slot_raw.
    pose proof (tensor_ambient_prefix_named i) as args.
    rewrite (tensor_ambient_shape i) in args |- *.
    eapply tensor_at_arrow_value; try eassumption.
    - apply tensor_ambient_prefix_directed. lia.
    - rewrite tensor_ambient_shape in typed.
      unfold L, R, arrow_map_left, arrow_map_right in typed.
      now rewrite !length_map, !length_rev, !length_seq in typed. }
  assert (pieces : Forall (fun G => piece D ns G (L ++ R) o) [arrow_tensor_generator L R c 0]).
  { constructor; [|constructor]. eapply tensor_label_piece; try eassumption. lia. }
  assert (dimension : dim (upto i K) = i) by (apply tensor_ambient_prefix_dimension; lia).
  destruct i as [|i].
  - pose proof (tensor_ambient_endpoint_value 0 c false ltac:(lia) vertex) as s.
    pose proof (tensor_ambient_endpoint_value 0 c true ltac:(lia) vertex) as t.
    eapply tensor_value_with_face with (s := tensor_ambient_at_end 0 c false)
      (t := term (tensor_ambient_at_end 0 c true)); try eassumption.
    + unfold tensor_ambient_at_arrow. rewrite at_arrow_hom, arrow_tensor_tens_zero by exact dimension.
      reflexivity.
    + eexists. exact (tensor_value_top _ _ _ _ _ _ _ t).
  - destruct (tensor_ambient_cylinder_boundary (S i) c) as [s t] eqn:branch.
    pose proof (tensor_ambient_boundary_values (S i) c ltac:(lia) vertex
      (fun j x less which => IH j less x ltac:(lia) which)) as values.
    rewrite branch in values. destruct values as [s_value t_value].
    eapply tensor_value_with_face with (s := s) (t := term t); try eassumption.
    + unfold tensor_ambient_at_arrow. rewrite at_arrow_hom.
      pose proof (arrow_tensor_tens_step J (upto (S i) K)
        (term (at_end J false (Cel (upto (S i) K) (var c))))
        (term (at_end J true (Cel (upto (S i) K) (var c)))) i dimension) as syntax.
      change (tensor_ambient_cylinder_boundary (S i) c) with
        (arrow_tensor_boundary J (upto (S i) K)
          (term (at_end J false (Cel (upto (S i) K) (var c))))
          (term (at_end J true (Cel (upto (S i) K) (var c)))) i) in branch.
      now rewrite branch in syntax.
    + eexists. exact (tensor_value_top _ _ _ _ _ _ _ t_value).
Qed.
End Ambient.
