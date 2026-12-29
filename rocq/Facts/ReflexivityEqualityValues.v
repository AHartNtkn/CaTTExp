(* The arguments of a generic reflexivity term are the variables of its telescope. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ReflexivityTemplate ReflexivityEqualitySteps
  ConeSubstitution NamedScope RenamingSyntax ContractionTrace.

Local Lemma reflexivity_generic_size H :
  shape_size (generic 0 H) = shape_size H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|reflexivity].
    change (shape_size (Hom (Some (vs 0 (length Xs), var (length Xs))) g []) =
      shape_size (Hom (Some (Xs,Z)) g [])).
    unfold shape_size, dim, vs. cbn [base_of faces length].
    now rewrite length_map, length_seq.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    now rewrite reflexivity_generic_add_face, !reflexivity_generic_size_add_face, IH.
Qed.

Local Lemma reflexivity_generic_twice H :
  generic 0 (generic 0 H) = generic 0 H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|reflexivity].
    change (generic 0 (Hom (Some (vs 0 (length Xs), var (length Xs))) g []) =
      generic 0 (Hom (Some (Xs,Z)) g [])).
    unfold generic, inputs; cbn [base_of gap_of faces dim length seq combine map Nat.add].
    unfold vs. now rewrite length_map, length_seq.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_generic_add_face at 1.
    now rewrite !reflexivity_generic_add_face, IH, reflexivity_generic_size.
Qed.

Local Lemma reflexivity_generic_context_twice H :
  generic_ctx 0 (generic 0 H) = generic_ctx 0 H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|reflexivity].
    change (generic_ctx 0 (Hom (Some (vs 0 (length Xs), var (length Xs))) g []) =
      generic_ctx 0 (Hom (Some (Xs,Z)) g [])).
    unfold generic_ctx, generic_faces, dim, vs; cbn [base_of gap_of faces length seq flat_map].
    now rewrite length_map, length_seq.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_generic_add_face at 1.
    now rewrite !reflexivity_generic_context_add_face, IH, reflexivity_generic_twice.
Qed.

Local Lemma reflexivity_generic_args H :
  shape_args (generic 0 H) = vs 0 (shape_size H).
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; [|reflexivity].
    change ((vs 0 (length Xs) ++ [var (length Xs)]) ++ [] = vs 0 (S (length Xs)+0)).
    unfold vs. rewrite Nat.add_0_r, app_nil_r.
    now rewrite seq_S, map_app, Nat.add_0_l.
  - change (Hom base g (fs ++ [(k,t,u)])) with (with_face (Hom base g fs) k t u).
    rewrite reflexivity_generic_add_face, reflexivity_shape_args_add_face, IH, reflexivity_generic_size_add_face.
    unfold vs. replace (shape_size (Hom base g fs) + 2) with (S (S (shape_size (Hom base g fs)))) by lia.
    rewrite !seq_S, !map_app. cbn [map].
    replace (0 + shape_size (Hom base g fs) + 1) with (S (shape_size (Hom base g fs))) by lia.
    simpl Nat.add. now rewrite <- app_assoc.
Qed.

Local Lemma reflexivity_context_size H :
  length (reflexivity_context H) = S (shape_size H).
Proof.
  unfold reflexivity_context, reflexivity_shape_context. cbn [length].
  now rewrite tel_ctx_length, generic_ctx_length.
Qed.

Local Lemma reflexivity_view_of H :
  match faces (view (ty_of H)) with
  | [] => set_gap (gap_of H) (view (ty_of H))
  | _ => view (ty_of H)
  end = H.
Proof.
  destruct H as [base g fs]. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - destruct base as [[Xs Z]|]; reflexivity.
  - set (L := Hom base g fs) in *. change (Hom base g (fs ++ [(k,t,u)])) with (with_face L k t u).
    rewrite reflexivity_type_add_face. cbn [view gap_of] in *.
    destruct (view (ty_of L)) as [base' g' [|f more]]; cbn [base_of faces set_gap] in *;
      inversion IH; subst; reflexivity.
Qed.

Local Lemma reflexivity_reverse_variables o n :
  rev (map (fun i => var (o + (n - 1 - i))) (seq 0 n)) = map var (seq o n).
Proof.
  revert o. induction n as [|n IH]; intros o; [reflexivity|].

  rewrite seq_S, map_app, rev_app_distr. cbn [map rev app].
  replace (o + (S n - 1 - (0 + n))) with o by lia.
  cbn [seq map]. f_equal. change (rev (map (fun i => var (o + (S n - 1 - i))) (seq 0 n)) = map var (seq (S o) n)).
  rewrite <- IH. f_equal. apply map_ext_in. intros i inside.
  apply in_seq in inside. f_equal. lia.
Qed.

Lemma reflexivity_at_template_variables H o :
  refl_at (gap_of H) (wk_ty (S o) (reflexivity_shape_type H)) (var o) =
  coh (reflexivity_context H) (reflexivity_result H)
    (map var (seq o (length (reflexivity_context H)))).
Proof.
  set (f := fun i => var (S o + (shape_size H - 1 - i))).
  set (G := sub_hom f (generic 0 H)).
  assert (type_shape : wk_ty (S o) (reflexivity_shape_type H) = ty_of G).
  { unfold G, reflexivity_shape_type, lower_ty, wk_ty.
    rewrite ty_of_substitution. rewrite ren_ty_ren with (h := fun i => S o + (shape_size H - 1 - i)) by reflexivity.
    now rewrite ren_ty_as_sub. }
  assert (gap : gap_of G = gap_of H) by (destruct H as [[[Xs Z]|] g fs]; reflexivity).
  unfold refl_at at 1. rewrite type_shape. rewrite <- gap.
  rewrite reflexivity_view_of, reflexivity_template, gap.
  assert (generic_ty : reflexivity_shape_type G = reflexivity_shape_type H).
  { unfold G, reflexivity_shape_type.
    now rewrite shape_size_substitution, generic_substitution, reflexivity_generic_size, reflexivity_generic_twice. }
  unfold reflexivity_context, reflexivity_result at 1.
  change (coh (reflexivity_shape_type G :: reflexivity_shape_context G)
    (cell Eq (gap_of H) (wk_ty 1 (reflexivity_shape_type G)) (var 0) (var 0))
    (var o :: rev (shape_args G)) =
    coh (reflexivity_shape_type H :: reflexivity_shape_context H)
    (cell Eq (gap_of H) (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0))
    (map var (seq o (length (reflexivity_context H))))).
  rewrite generic_ty, reflexivity_context_size.
  assert (generic_ctx_equal : reflexivity_shape_context G = reflexivity_shape_context H).
  { unfold G, reflexivity_shape_context.
    now rewrite generic_ctx_substitution, reflexivity_generic_context_twice. }
  rewrite generic_ctx_equal. unfold G.
  rewrite shape_args_substitution, reflexivity_generic_args.
  f_equal. cbn [seq map]. f_equal.
  unfold sub_args, vs, f. rewrite map_map.
  change (rev (map (fun i => var (S o + (shape_size H - 1 - i))) (seq 0 (shape_size H))) =
    map var (seq (S o) (shape_size H))).
  apply reflexivity_reverse_variables.
Qed.
