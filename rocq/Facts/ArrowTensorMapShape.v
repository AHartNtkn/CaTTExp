(* The indexed coherence for the free-arrow construction on a map. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowMapShape WhiskScope ReflexivityTemplate.
Import ListNotations.

(* Names in the context of a map at a slot, with [o] declarations above its output. *)
Definition arrow_map_left o l r := rev (seq (S (S (o + r))) l).
Definition arrow_map_right o r := rev (seq (S o) r).
Definition arrow_map_slot o r := S (o + r).
Definition arrow_map_sources o l r :=
  arrow_map_left o l r ++ arrow_map_slot o r :: arrow_map_right o r.
Definition arrow_map_external o l r :=
  arrow_map_left o l r ++ arrow_map_right o r.
Definition arrow_map_base o l r := maps (map var (arrow_map_sources o l r)) (var o).
Definition arrow_map_result o l r := maps (map var (arrow_map_external o l r)) (var o).
Definition arrow_map_object_ctx l r := repeat star (S (S (l + r))).
Definition arrow_map_end_ctx l r :=
  arrow_map_base 1 l r :: maps [] (var (arrow_map_slot 0 r)) :: arrow_map_object_ctx l r.

Lemma arrow_map_sources_seq o l r :
  arrow_map_sources o l r = rev (seq (S o) (l + S r)).
Proof.
  unfold arrow_map_sources, arrow_map_left, arrow_map_slot, arrow_map_right.
  replace (l + S r) with (r + S l) by lia.
  rewrite seq_app, rev_app_distr. cbn [seq rev].
  replace (S o + r) with (S (o+r)) by lia. now rewrite <- app_assoc.
Qed.

Lemma arrow_map_vars_split l r :
  vs 0 (l + S r) = vs 0 l ++ var l :: vs (S l) r.
Proof. unfold vs. now rewrite seq_app, map_app. Qed.

Local Lemma lower_variable_block o start n :
  map (lower (o + start + n)) (vs start n) = map var (rev (seq o n)).
Proof.
  apply nth_ext with (d := var 0) (d' := var 0).
  - unfold vs. now rewrite !length_map, length_rev, !length_seq.
  - unfold vs. rewrite !length_map, length_seq. intros i inside.
    rewrite (@nth_indep tm _ i (var 0) (lower (o + start + n) (var start)))
      by now rewrite !length_map, length_seq.
    rewrite (map_nth (lower (o + start + n)) _ (var start)).
    rewrite (map_nth var _ start), (map_nth var _ 0), seq_nth by assumption.
    rewrite rev_nth by now rewrite length_seq.
    rewrite length_seq, seq_nth by lia.
    unfold lower. cbn [ren tr_tm]. f_equal. lia.
Qed.

Lemma arrow_map_lower_end o l r :
  map (lower (o + S (l + S r))) (vs 0 l ++ vs (S l) r) =
    map var (arrow_map_external o l r).
Proof.
  unfold arrow_map_external, arrow_map_left, arrow_map_right.
  rewrite !map_app.
  rewrite (map_ext (lower (o + S (l + S r))) (lower (S (S (o+r)) + 0 + l))) by
    (intro t; now replace (S (S (o+r)) + 0 + l) with (o + S (l + S r)) by lia).
  rewrite lower_variable_block.
  replace (o + S (l + S r)) with (S o + S l + r) by lia.
  now rewrite lower_variable_block.
Qed.

Lemma arrow_map_lower_base o l r :
  lower_ty (o + S (l + S r)) (maps (vs 0 (l + S r)) (var (l + S r))) =
    arrow_map_base o l r.
Proof.
  unfold arrow_map_base. rewrite arrow_map_sources_seq.
  change (maps (map (lower (o + S (l + S r))) (vs 0 (l + S r)))
    (var (o + S (l + S r) - 1 - (l + S r))) = maps (map var (rev (seq (S o) (l + S r)))) (var o)).
  replace (o + S (l + S r)) with (S o + 0 + (l + S r)) at 1 by lia.
  rewrite lower_variable_block. now replace (o + S (l + S r) - 1 - (l + S r)) with o by lia.
Qed.

Local Lemma arrow_tel_stars n i acc :
  tel_ctx_from i (repeat star n) acc = repeat star n ++ acc.
Proof.
  revert i acc. induction n as [|n IH]; intros i acc; [reflexivity|].
  cbn [repeat tel_ctx_from lower_ty ren_ty tr_ty]. rewrite IH.
  change (repeat star n ++ [star] ++ acc = repeat star (S n) ++ acc).
  rewrite app_assoc. f_equal. change (repeat star n ++ repeat star 1 = repeat star (S n)).
  rewrite <- repeat_app. now replace (n+1) with (S n) by lia.
Qed.

Lemma arrow_map_object_tel l r :
  tel_ctx (repeat star (S (l + S r))) = arrow_map_object_ctx l r.
Proof.
  unfold tel_ctx, arrow_map_object_ctx. rewrite arrow_tel_stars, app_nil_r.
  now replace (S (l + S r)) with (S (S (l+r))) by lia.
Qed.


Lemma nullary_at_end_map_term I Xs X Ys Z (b : bool) m :
  I_at I = length Xs ->
  term (at_end I b (Cel (Hom (Some (Xs ++ X :: Ys,Z)) (length Xs) []) m)) =
    coh (arrow_map_end_ctx (length Xs) (length Ys))
      (arrow_map_result 2 (length Xs) (length Ys))
      (m :: (if b then I_1 I else I_0 I) :: rev (Xs ++ X :: Ys ++ [Z])).
Proof.
  intros slot. unfold at_end.
  cbn [hom_of inputs base_of]. rewrite slot, length_app.
  replace (length Xs + length (X :: Ys) - S (length Xs)) with (length Ys) by (cbn [length]; lia).
  etransitivity.
  { exact (nullary_whisk_as_coherence Xs X Ys Z [] (if b then I_1 I else I_0 I) m). }
  cbn zeta.
  set (l := length Xs). set (r := length Ys).
  set (H := Hom (Some (Xs ++ X :: Ys,Z)) l []).
  assert (width : length (inputs H) = l + S r)
    by (unfold H; cbn [inputs base_of]; now rewrite length_app).
  pose proof (nullary_template_base (Xs ++ X :: Ys) Z l) as [context _].
  fold H in context. change (length (Xs ++ X :: Ys)) with (length (inputs H)) in context.
  rewrite width in context. replace (l + S r - l) with (arrow_map_slot 0 r) in context
    by (unfold arrow_map_slot; lia).
  assert (A : nullary_template_A H = arrow_map_base 1 l r).
  { unfold nullary_template_A, nullary_template_depth, nullary_template_offset,
      nullary_template_generic. rewrite width.
    change (lower_ty (S (S (l + S r)) + 2 * 0)
      (maps (vs 0 (length (inputs H))) (var (length (inputs H)))) = arrow_map_base 1 l r).
    rewrite Nat.mul_0_r, Nat.add_0_r, width. exact (arrow_map_lower_base 1 l r). }
  assert (res : nullary_template_result H = arrow_map_result 2 l r).
  { unfold nullary_template_result, nullary_template_output.
    pose proof (nullary_end_hom_shape (nullary_template_left H) (var (gap_of H))
      (nullary_template_right H) (var (length (inputs H))) (faces (nullary_template_generic H))
      (var (S (length (inputs H))))) as [base_shape gap].
    assert (face_empty : faces (nullary_template_output H) = []).
    { unfold nullary_template_output, nullary_end_hom, whisk. cbn [hom_of Nat.add].
      rewrite whisk_one_step. reflexivity. }
    unfold nullary_template_output in face_empty.
    unfold ty_of. rewrite face_empty, base_shape. cbn [fold_left base_ty].
    unfold nullary_template_left, nullary_template_right, nullary_template_depth, nullary_template_offset.
    change (gap_of H) with l. change (dim H) with 0.
    rewrite Nat.mul_0_r, Nat.add_0_r, width.
    replace (l + S r - S l) with r by lia.
    change (maps (map (lower (2 + S (l + S r))) (vs 0 l ++ vs (S l) r))
      (var (2 + S (l + S r) - 1 - (l + S r))) = arrow_map_result 2 l r).
    rewrite arrow_map_lower_end. unfold arrow_map_result.
    now replace (2 + S (l + S r) - 1 - (l + S r)) with 2 by lia. }
  rewrite A, context, res.
  unfold H, nullary_template_s, arrow_map_end_ctx, arrow_map_object_ctx.
  cbn [face_args faces flat_map rev app output inputs base_of].
  replace (Xs ++ X :: Ys ++ [Z]) with ((Xs ++ X :: Ys) ++ [Z]) by now rewrite <- app_assoc.
  rewrite (rev_app_distr (Xs ++ X :: Ys) [Z]). cbn [rev app].
  now replace (S (l + S r)) with (S (S (l+r))) by lia.
Qed.

Definition arrow_map_nullary o r := maps [] (var (arrow_map_slot o r)).

Lemma arrow_map_sources_range o l r i :
  In i (arrow_map_sources o l r) -> o < i < o + S (S (l+r)).
Proof.
  rewrite arrow_map_sources_seq. intros inside. apply in_rev, in_seq in inside. lia.
Qed.

Lemma arrow_map_external_range o l r i :
  In i (arrow_map_external o l r) ->
  o < i < o + S (S (l+r)) /\ i <> arrow_map_slot o r.
Proof.
  unfold arrow_map_external, arrow_map_left, arrow_map_right, arrow_map_slot.
  rewrite in_app_iff. intros [inside|inside]; apply in_rev, in_seq in inside; lia.
Qed.

Local Lemma shift_seq k o n : map (Nat.add k) (seq o n) = seq (k + o) n.
Proof.
  revert o. induction n as [|n IH]; intro o; [reflexivity|].
  cbn [seq map]. rewrite IH. now rewrite Nat.add_succ_r.
Qed.

Lemma arrow_map_base_weaken k o l r :
  wk_ty k (arrow_map_base o l r) = arrow_map_base (k+o) l r.
Proof.
  unfold arrow_map_base. rewrite !arrow_map_sources_seq.
  change (maps (map (wk k) (map var (rev (seq (S o) (l + S r))))) (var (k+o)) =
    maps (map var (rev (seq (S (k+o)) (l+S r)))) (var (k+o))).
  rewrite map_map, <- (map_map (Nat.add k) var), map_rev, shift_seq.
  now rewrite Nat.add_succ_r.
Qed.

Lemma arrow_map_nullary_weaken k o r :
  wk_ty k (arrow_map_nullary o r) = arrow_map_nullary (k+o) r.
Proof.
  unfold arrow_map_nullary, arrow_map_slot, wk_ty. cbn [ren_ty tr_ty tr_tm].
  now rewrite Nat.add_succ_r, Nat.add_assoc.
Qed.

Lemma arrow_map_left_shift k o l r :
  map (Nat.add k) (arrow_map_left o l r) = arrow_map_left (k+o) l r.
Proof.
  unfold arrow_map_left. rewrite map_rev, shift_seq.
  now rewrite !Nat.add_succ_r, Nat.add_assoc.
Qed.

Lemma arrow_map_right_shift k o r :
  map (Nat.add k) (arrow_map_right o r) = arrow_map_right (k+o) r.
Proof. unfold arrow_map_right. now rewrite map_rev, shift_seq, Nat.add_succ_r. Qed.

Definition arrow_map_tensor_ctx l r :=
  cell To 0 (arrow_map_nullary 3 r) (var 1) (var 0) ::
  arrow_map_nullary 2 r :: arrow_map_nullary 1 r ::
  arrow_map_base 0 l r :: arrow_map_object_ctx l r.

Definition arrow_map_generic_endpoint l r (p : nat) :=
  coh (arrow_map_end_ctx l r) (arrow_map_result 2 l r)
    (var 3 :: var p :: var 4 :: rev (map var (arrow_map_sources 4 l r))).

Definition arrow_map_tensor_type l r :=
  cell To l (arrow_map_result 4 l r)
    (arrow_map_generic_endpoint l r 2) (arrow_map_generic_endpoint l r 1).

Lemma arrow_map_lower_nullary o l r :
  lower_ty (o + S (l + S r)) (maps [] (var l)) = arrow_map_nullary o r.
Proof.
  unfold lower_ty, arrow_map_nullary, arrow_map_slot.
  cbn [ren_ty tr_ty tr_tm]. repeat f_equal. lia.
Qed.

Lemma arrow_map_dim0_at_arrow I Xs X Ys Z t :
  I_at I = length Xs ->
  term (at_arrow I (Cel (Hom (Some (Xs ++ X :: Ys,Z)) (length Xs) []) t)) =
    coh (arrow_map_tensor_ctx (length Xs) (length Ys))
      (arrow_map_tensor_type (length Xs) (length Ys))
      (I_i I :: I_1 I :: I_0 I :: t :: rev (Xs ++ X :: Ys ++ [Z])).
Proof.
  intro slot.
  set (l := length Xs). set (r := length Ys). set (n := l + S r).
  set (H := Hom (Some (Xs ++ X :: Ys, Z)) l []).
  assert (width : length (inputs H) = n)
    by (unfold H, n; cbn [inputs base_of]; now rewrite length_app).
  assert (gen_shape : generic 0 H = Hom (Some (vs 0 n, var n)) l []).
  { unfold generic. rewrite width. reflexivity. }
  assert (ctx_shape : generic_ctx 0 H = repeat star (S n)).
  { change (repeat star (S (length (inputs H))) ++ [] = repeat star (S n)).
    now rewrite width, app_nil_r. }
  assert (size_shape : shape_size H = S n).
  { change (S (length (inputs H)) + 0 = S n). now rewrite width, Nat.add_0_r. }
  assert (args_shape : shape_args H = Xs ++ X :: Ys ++ [Z]).
  { change (((Xs ++ X :: Ys) ++ [Z]) ++ [] = Xs ++ X :: Ys ++ [Z]).
    now rewrite app_nil_r, <- app_assoc. }
  set (J := Slot (var l) (var (S (S n))) (var (S (S (S n)))) (var (S (S (S (S n))))) l).
  set (C := Cel (generic 0 H) (var (S n))).
  assert (whole_shape :
    ty_of (tens_ 2 J (generic 0 H) (term (at_end J false C)) (term (at_end J true C))) =
    cell To l (maps (vs 0 l ++ vs (S l) r) (var n))
      (term (at_end J false C)) (term (at_end J true C))).
  { change (ty_of (with_face (set_gap l (hom_of (at_end J false (Cel (generic 0 H) (var 0))))) To
      (term (at_end J false C)) (term (at_end J true C))) = cell To l (maps (vs 0 l ++ vs (S l) r) (var n)) (term (at_end J false C)) (term (at_end J true C))).
    assert (gen_split : generic 0 H = Hom (Some (vs 0 l ++ var l :: vs (S l) r, var n)) l []).
    { rewrite gen_shape. now rewrite <- arrow_map_vars_split. }
    rewrite gen_split, nullary_at_end_map_shape by exact (eq_sym (vs_length 0 l)).
    reflexivity. }
  unfold at_arrow. change (term (tens_cel 3 I (Cel H t)) = coh (arrow_map_tensor_ctx l r) (arrow_map_tensor_type l r)
    (I_i I :: I_1 I :: I_0 I :: t :: rev (Xs ++ X :: Ys ++ [Z]))).
  cbn [tens_cel term hom_of]. rewrite ctx_shape, args_shape, size_shape, slot.
  fold l. fold J C. rewrite whole_shape.
  unfold gencoh. rewrite tel_ctx_app, length_app, repeat_length, !rev_app_distr.
  assert (objects : tel_ctx (repeat star (S n)) = arrow_map_object_ctx l r)
    by exact (arrow_map_object_tel l r).
  rewrite objects.
  cbn [length tel_ctx_from rev app].
  change (I_ob J) with (var l). change (I_0 J) with (var (S (S n))).
  change (I_1 J) with (var (S (S (S n)))).
  replace (S n + 4) with (4 + S n) by lia.
  rewrite gen_shape.
  assert (C_shape : C = Cel (Hom (Some (vs 0 l ++ var l :: vs (S l) r, var n)) l []) (var (S n))).
  { unfold C. rewrite gen_shape. now rewrite <- arrow_map_vars_split. }
  rewrite C_shape.
  assert (end_shape : forall b,
    term (at_end J b (Cel (Hom (Some (vs 0 l ++ var l :: vs (S l) r,var n)) l []) (var (S n)))) =
    coh (arrow_map_end_ctx l r) (arrow_map_result 2 l r)
      (var (S n) :: (if b then I_1 J else I_0 J) :: rev (vs 0 n ++ [var n]))).
  { intro b.
    pose proof (nullary_at_end_map_term J (vs 0 l) (var l) (vs (S l) r) (var n) b (var (S n))) as endpoint.
    rewrite !vs_length in endpoint. rewrite (endpoint eq_refl).
    replace (vs 0 l ++ var l :: vs (S l) r ++ [var n]) with ((vs 0 l ++ var l :: vs (S l) r) ++ [var n])
      by now rewrite <- app_assoc.
    now rewrite <- arrow_map_vars_split. }
  rewrite !end_shape. cbn [J I_0 I_1].
  assert (context_shape :
    lower_ty (3 + S n) (cell To 0 (maps [] (var l)) (var (S (S n))) (var (S (S (S n))))) ::
    lower_ty (2 + S n) (maps [] (var l)) ::
    lower_ty (1 + S n) (maps [] (var l)) ::
    lower_ty (0 + S n) (maps (vs 0 n) (var n)) :: arrow_map_object_ctx l r =
    arrow_map_tensor_ctx l r).
  { unfold arrow_map_tensor_ctx.
    match goal with |- _ :: ?rest = ?body =>
      change (cell To 0 (lower_ty (3 + S n) (maps [] (var l)))
        (var (3 + S n - 1 - S (S n))) (var (3 + S n - 1 - S (S (S n)))) :: rest = body)
    end.
    unfold n. rewrite !(arrow_map_lower_nullary _ l r), (arrow_map_lower_base 0 l r).
    replace (3 + S (l + S r) - 1 - S (S (l + S r))) with 1 by lia.
    now replace (3 + S (l + S r) - 1 - S (S (S (l + S r)))) with 0 by lia. }
  f_equal; [exact context_shape|].
  assert (lower_word : map (lower (4 + S n)) (rev (vs 0 n ++ [var n])) =
    var 4 :: rev (map var (arrow_map_sources 4 l r))).
  { rewrite rev_app_distr. cbn [rev app map].
    rewrite (map_rev (lower (4 + S n)) (vs 0 n)), arrow_map_sources_seq.
    change (var (4 + S n - 1 - n) :: rev (map (lower (5 + 0 + n)) (vs 0 n)) = var 4 :: rev (map var (rev (seq 5 n)))).
    rewrite lower_variable_block. now replace (4 + S n - 1 - n) with 4 by lia. }
  assert (lower_base : lower_ty (4 + S n) (maps (vs 0 l ++ vs (S l) r) (var n)) = arrow_map_result 4 l r).
  { change (maps (map (lower (4 + S n)) (vs 0 l ++ vs (S l) r)) (var (4 + S n - 1 - n)) = arrow_map_result 4 l r).
    replace (4 + S n - 1 - n) with 4 by lia. unfold arrow_map_result, n.
    now rewrite (arrow_map_lower_end 4 l r). }
  assert (lower_endpoint : forall p j, 4 + S n - 1 - j = p ->
    lower (4 + S n) (coh (arrow_map_end_ctx l r) (arrow_map_result 2 l r)
      (var (S n) :: var j :: rev (vs 0 n ++ [var n]))) = arrow_map_generic_endpoint l r p).
  { intros p j index. unfold arrow_map_generic_endpoint.
    change (coh (arrow_map_end_ctx l r) (arrow_map_result 2 l r)
      (var (4 + S n - 1 - S n) :: var (4 + S n - 1 - j) ::
        map (lower (4 + S n)) (rev (vs 0 n ++ [var n]))) =
      coh (arrow_map_end_ctx l r) (arrow_map_result 2 l r)
        (var 3 :: var p :: var 4 :: rev (map var (arrow_map_sources 4 l r)))).
    rewrite lower_word, index. now replace (4 + S n - 1 - S n) with 3 by lia. }
  unfold arrow_map_tensor_type.
  match goal with |- lower_ty _ (cell To l ?A ?a ?b) = ?T =>
    change (cell To l (lower_ty (4 + S n) A) (lower (4 + S n) a) (lower (4 + S n) b) = T)
  end.
  rewrite lower_base, (lower_endpoint 2), (lower_endpoint 1) by lia. reflexivity.
Qed.
