(* The lower tensor and endpoint coherences evaluated in a tensor template. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ArrowEndpointFormation ArrowSlotEvaluation ArrowTensorLabels
  ArrowTensorMapCoherence ArrowTensorMapShape ArrowTensorTemplate ArrowTensorTemplatePasting
  ArrowTensorTopCells CompositeEvaluation NullaryWhiskTemplate NullaryWhiskTemplateSC WhiskScope.
Import ListNotations.

Lemma face_argument_width H : length (face_args H) = 2 * dim H.
Proof.
  unfold face_args, dim. generalize (faces H). induction l as [|[[k s] t] l IH]; [reflexivity|].
  cbn [flat_map app length]. lia.
Qed.

Lemma shape_arguments_reverse H Xs Z :
  base_of H = Some (Xs, Z) -> rev (shape_args H) = rev (face_args H) ++ Z :: rev Xs.
Proof. intro based. unfold shape_args. now rewrite based, !rev_app_distr. Qed.

Lemma arrow_tensor_zero_cell left X right Z :
  let H := Hom (Some (left ++ X :: right,Z)) (length left) [] in
  the_cell (now (arrow_tensor_template_ctx H) (arrow_tensor_template_state H))
    (arrow_tensor_template_names H) (arrow_tensor_template_result H)
    [arrow_tensor_generator (arrow_map_left 4 (length left) (length right))
      (arrow_map_right 4 (length right)) 3 0].
Proof.
  cbn zeta. set (H := Hom (Some (left ++ X :: right,Z)) (length left) []).
  pose proof (at_arrow_as_template (the_I (length left)) H (var 0) eq_refl) as generic.
  pose proof (arrow_map_dim0_at_arrow (the_I (length left)) left X right Z (var 0) eq_refl) as zero.
  fold H in zero. rewrite generic in zero.
  pose proof (f_equal (fun t => match t with coh D _ _ => D | _ => [] end) zero) as context.
  pose proof (f_equal (fun t => match t with coh _ A _ => A | _ => star end) zero) as result.
  change (arrow_tensor_template_ctx H =
    arrow_map_tensor_ctx (length left) (length right)) in context.
  change (arrow_tensor_template_result H =
    arrow_map_tensor_type (length left) (length right)) in result.
  unfold arrow_tensor_template_state, arrow_tensor_template_names. rewrite context, result.
  apply arrow_map_tensor_cell.
Qed.

Section Application.
Context (left : list tm) (X : tm) (right : list tm) (Z : tm) (fs : list (kind * tm * tm)).
Context (directed : Forall (fun f => fst (fst f) = To) fs).
Let H := Hom (Some (left ++ X :: right,Z)) (length left) fs.
Let o := arrow_tensor_template_output H.
Let l := length left.
Let r := length right.
Let L := arrow_map_left o l r.
Let R := arrow_map_right o r.
Let I := arrow_map_slot o r.
Let J := Slot (var I) (var 2) (var 1) (var 0) l.
Let ns := arrow_tensor_template_names H.
Context (D : look) (lookup : forall c, D c = arrow_tensor_template_look H c).

Let shell fs' := Hom (Some (map var (L ++ I :: R), var o)) l fs'.

Local Lemma tensor_left_width : length L = l.
Proof. unfold L, arrow_map_left. now rewrite length_rev, length_seq. Qed.

Local Lemma tensor_right_width : length R = r.
Proof. unfold R, arrow_map_right. now rewrite length_rev, length_seq. Qed.

Local Lemma tensor_shell_as_split fs' :
  shell fs' = Hom (Some (map var L ++ var I :: map var R, var o)) (length (map var L)) fs'.
Proof. unfold shell. now rewrite map_app, length_map, tensor_left_width. Qed.

Local Lemma tensor_shell_declared c :
  c < o -> In c ns.
Proof. intro inside. apply (tensor_label_member left X right Z fs). fold H o l r. lia. Qed.

Local Lemma tensor_shell_label_objects c :
  In c (L++R) -> tensor_label_value H l r c = [GE c].
Proof.
  intro present. apply tensor_label_object.
  pose proof (arrow_map_external_range o l r c present). fold o. lia.
Qed.

Local Lemma tensor_shell_named fs' pre :
  Forall (named_term ns) pre ->
  Forall (named_term ns) (shape_args (shell fs')) ->
  Forall (named_term ns) (pre ++ rev (face_args (shell fs')) ++ var o :: rev (map var (L++I::R))).
Proof.
  intros prefix shape. apply Forall_app. split; [exact prefix|].
  rewrite <- shape_arguments_reverse by reflexivity. now apply Forall_rev.
Qed.

Lemma tensor_at_arrow_value fs' c :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs' ->
  3 <= c < o -> Forall (named_term ns) (shape_args (shell fs')) ->
  let K := shell fs' in let o' := arrow_tensor_template_output K in
  the_cell (now (arrow_tensor_template_ctx K) (arrow_tensor_template_state K))
    (arrow_tensor_template_names K) (arrow_tensor_template_result K)
    [arrow_tensor_generator (arrow_map_left o' l r) (arrow_map_right o' r) 3 0] ->
  value_of D ns (term (at_arrow J (Cel K (var c)))) [arrow_tensor_generator L R c 0].
Proof.
  intros child_directed vertex named. cbn zeta. set (K := shell fs'). set (o' := arrow_tensor_template_output K).
  intros inner. rewrite at_arrow_as_template by reflexivity.
  rewrite (shape_arguments_reverse K (map var (L ++ I :: R)) (var o)) by reflexivity. cbn [J I_i I_0 I_1].
  replace (rev (face_args K) ++ var o :: rev (map var (L ++ I :: R))) with
    ((rev (face_args K) ++ [var o]) ++ rev (map var (L ++ I :: R))) by (rewrite <- app_assoc; reflexivity).
  set (pre := [var 0; var 1; var 2; var c] ++ rev (face_args K) ++ [var o]).
  change (value_of D ns
    (coh (arrow_tensor_template_ctx K) (arrow_tensor_template_result K) (pre ++ rev (map var (L ++ I :: R))))
    [arrow_tensor_generator L R c 0]).
  assert (width : length pre = S o').
  { unfold pre, o', arrow_tensor_template_output. rewrite !length_app, length_rev, face_argument_width. cbn [length]. lia. }
  eapply slot_value_application with (o := o') (pre := pre) (X := I) (j := 0) (k := 3)
    (label := tensor_label_value H l r).
  - exact width.
  - rewrite length_app, width, length_rev, length_map, length_app.
    cbn [length]. rewrite tensor_left_width, tensor_right_width.
    pose proof (arrow_tensor_template_context_length (map var L) (var I) (map var R) (var o) fs') as size.
    cbn zeta in size. rewrite <- tensor_shell_as_split in size. fold K o' in size.
    rewrite !length_map, tensor_left_width, tensor_right_width in size. lia.
  - unfold pre. rewrite <- !app_assoc. apply tensor_shell_named; [|exact named].
    assert (small : forall i, i < o -> named_term ns (var i)).
    { intros i lower. exists i. split; [reflexivity|now apply tensor_shell_declared]. }
    do 4 (constructor; [apply small; unfold o, arrow_tensor_template_output in *; lia|]). constructor.
  - now apply tensor_label_values.
  - exact tensor_shell_label_objects.
  - reflexivity.
  - rewrite tensor_label_outer by exact vertex. reflexivity.
  - reflexivity.
  - apply tensor_label_interval. lia.
  - change (ct (arrow_tensor_template_ctx K) (arrow_tensor_template_state K)).
    (* The same contraction is used once the directed shell is supplied. *)
    unfold K. rewrite tensor_shell_as_split. now apply arrow_tensor_template_ct.
  - rewrite tensor_left_width, tensor_right_width. exact inner.
Qed.

Local Lemma tensor_shell_whisk_parts fs' :
  let K := shell fs' in let o' := nullary_whisk_root K in
  nullary_whisk_left K = arrow_map_left o' l r /\ nullary_whisk_right K = arrow_map_right o' r.
Proof.
  cbn zeta. set (K := shell fs'). set (o' := nullary_whisk_root K).
  assert (word : nullary_whisk_inputs K = arrow_map_sources o' l r).
  { unfold nullary_whisk_inputs. rewrite arrow_map_sources_seq.
    assert (width : length (inputs K) = l + S r).
    { unfold K, shell. cbn [inputs base_of].
      rewrite length_map, length_app. cbn [length]. now rewrite tensor_left_width, tensor_right_width. }
    now rewrite width. }
  unfold nullary_whisk_left, nullary_whisk_right. rewrite word.
  change (gap_of K) with l. unfold arrow_map_sources.
  assert (left_width : length (arrow_map_left o' l r) = l).
  { unfold arrow_map_left. now rewrite length_rev, length_seq. }
  split.
  - rewrite firstn_app, left_width, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    now apply firstn_all2; rewrite left_width.
  - rewrite skipn_app, left_width. replace (S l - l) with 1 by lia.
    rewrite skipn_all2 by (rewrite left_width; lia). reflexivity.
Qed.

Lemma tensor_at_end_value fs' c side :
  Forall (fun f : kind * tm * tm => fst (fst f) = To) fs' ->
  3 <= c < o -> Forall (named_term ns) (shape_args (shell fs')) ->
  value_of D ns (term (at_end J side (Cel (shell fs') (var c))))
    [arrow_tensor_generator L R c (if side then 1 else 2)].
Proof.
  intros child_directed vertex named.
  set (K := shell fs') in *.
  set (e := if side then 1 else 2).
  set (o' := nullary_whisk_root K). set (p := nullary_whisk_plug K).
  assert (arity : length (inputs K) = l + S r).
  { unfold K, shell. cbn [inputs base_of].
    rewrite length_map, length_app. cbn [length]. now rewrite tensor_left_width, tensor_right_width. }
  assert (raw : term (at_end J side (Cel K (var c))) =
    coh (nullary_whisk_context K) (nullary_template_result K)
      (var c :: nullary_template_s K (var e))).
  { unfold at_end. cbn [J I_at I_1 I_0 hom_of].
    rewrite arity. replace (l + S r - S l) with r by lia.
    assert (chosen : (if side then var 1 else var 2) = var e) by now destruct side.
    rewrite chosen. unfold nullary_whisk_context, K. rewrite tensor_shell_as_split.
    pose proof (nullary_whisk_as_coherence (map var L) (var I) (map var R) (var o) fs' (var e) (var c))
      as whisked. cbn zeta in whisked.
    rewrite !length_map, tensor_left_width, tensor_right_width in whisked.
    rewrite length_map, tensor_left_width. exact whisked. }
  rewrite raw. unfold nullary_template_s.
  set (pre := var c :: rev (face_args K) ++ [var e; var o]).
  change (output K) with (var o). change (inputs K) with (map var (L ++ I :: R)).
  replace (var c :: rev (face_args K) ++ var e :: var o :: rev (map var (L ++ I :: R)))
    with (pre ++ rev (map var (L ++ I :: R))) by (unfold pre; cbn [app]; now rewrite <- app_assoc).
  assert (width : length pre = S o').
  { unfold pre, o', nullary_whisk_root, nullary_whisk_plug.
    rewrite length_cons, length_app, length_rev, face_argument_width. cbn [length]. lia. }
  eapply slot_value_application with (o := o') (pre := pre) (X := I) (j := p) (k := 0)
    (label := tensor_label_value H l r).
  - exact width.
  - rewrite length_app, width, length_rev, length_map, length_app.
    cbn [length]. rewrite tensor_left_width, tensor_right_width.
    pose proof (nullary_whisk_context_length (map var (L++I::R)) (var o) l fs') as size.
    cbn zeta in size. fold K o' in size. rewrite length_map, length_app in size.
    cbn [length] in size. rewrite tensor_left_width, tensor_right_width in size. exact (eq_sym size).
  - assert (small : forall i, i < o -> named_term ns (var i)).
    { intros i lower. exists i. split; [reflexivity|now apply tensor_shell_declared]. }
    unfold pre. cbn [app]. constructor; [apply small; lia|].
    rewrite <- app_assoc. apply Forall_app. split.
    + pose proof (shape_arguments_reverse K (map var (L++I::R)) (var o) eq_refl) as shape.
      apply Forall_rev in named. fold K in named. rewrite shape, Forall_app in named. exact (Logic.proj1 named).
    + constructor; [apply small; unfold e, o, arrow_tensor_template_output; destruct side; lia|].
      pose proof (shape_arguments_reverse K (map var (L++I::R)) (var o) eq_refl) as shape.
      apply Forall_rev in named. fold K in named. rewrite shape, Forall_app in named. exact (Logic.proj2 named).
  - now apply tensor_label_values.
  - exact tensor_shell_label_objects.
  - reflexivity.
  - now rewrite tensor_label_outer.
  - unfold p, pre, nullary_whisk_plug. cbn [app nth].
    rewrite <- app_assoc. cbn [app].
    assert (faces_width : length (rev (face_args K)) = 2 * dim K) by now rewrite length_rev, face_argument_width.
    rewrite app_nth2, faces_width, Nat.sub_diag by lia. reflexivity.
  - apply tensor_label_interval. unfold e. destruct side; lia.
  - change (ct (nullary_whisk_context K) (nullary_whisk_state K)).
    unfold K, shell. apply nullary_whisk_ct; [|exact child_directed].
    rewrite length_map, length_app. cbn [length]. rewrite tensor_left_width, tensor_right_width. lia.
  - rewrite tensor_left_width, tensor_right_width.
    destruct (tensor_shell_whisk_parts fs') as [before after]. fold K o' in before, after.
    rewrite <- before, <- after. unfold arrow_tensor_generator.
    unfold K. rewrite tensor_shell_as_split.
    apply nullary_whisk_template_cell; [exact child_directed|apply nullary_whisk_now].
Qed.
End Application.
