(* The generic context and type used by the kernel definition of reflexivity.
   Context entries are stored in reverse order after lowering their levels. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import FiniteSubstitution NamedScope RenamingSyntax.

Lemma reflexivity_generic_size_add_face H k t u :
  shape_size (with_face H k t u) = shape_size H + 2.
Proof.
  unfold shape_size, dim, with_face. cbn [base_of faces].
  rewrite length_app. cbn [length]. lia.
Qed.

Local Lemma tel_ctx_from_app i D E acc :
  tel_ctx_from i (D ++ E) acc = tel_ctx_from (i + length D) E (tel_ctx_from i D acc).
Proof.
  revert i acc. induction D as [|A D IH]; intros i acc.
  - now rewrite Nat.add_0_r.
  - cbn [app tel_ctx_from length]. rewrite IH. f_equal. lia.
Qed.

Lemma tel_ctx_app D E : tel_ctx (D ++ E) = tel_ctx_from (length D) E (tel_ctx D).
Proof. unfold tel_ctx. now rewrite tel_ctx_from_app. Qed.

Local Lemma combine_add_last {X Y} (xs : list X) (ys : list Y) x y :
  length xs = length ys -> combine (xs ++ [x]) (ys ++ [y]) = combine xs ys ++ [(x,y)].
Proof.
  revert ys. induction xs as [|a xs IH]; intros [|b ys] same; try discriminate; [reflexivity|].
  cbn [app combine]. now rewrite IH by now injection same.
Qed.

Lemma reflexivity_generic_add_face H k t u :
  generic 0 (with_face H k t u) =
  with_face (generic 0 H) k (var (shape_size H)) (var (S (shape_size H))).
Proof.
  destruct H as [[[Xs Z]|] g fs].
  all: unfold generic, with_face, shape_size, dim;
    cbn [base_of gap_of faces inputs].
  all: rewrite length_app; cbn [length]; rewrite Nat.add_1_r, seq_S.
  all: rewrite combine_add_last by now rewrite length_seq.
  all: rewrite map_app; cbn [map fst snd]; f_equal; f_equal; f_equal.
  all: repeat f_equal; lia.
Qed.

Local Lemma generic_face_length H : length (faces (generic 0 H)) = dim H.
Proof.
  unfold generic, dim; cbn [faces]. rewrite length_map, length_combine, length_seq, Nat.min_id.
  reflexivity.
Qed.

Lemma reflexivity_generic_context_add_face H k t u :
  generic_ctx 0 (with_face H k t u) = generic_ctx 0 H ++ [ty_of (generic 0 H); ty_of (generic 0 H)].
Proof.
  unfold generic_ctx, generic_faces.
  change (base_of (with_face H k t u)) with (base_of H).
  unfold dim at 1. cbn [with_face faces]. rewrite length_app, Nat.add_1_r, seq_S.
  rewrite flat_map_app, app_assoc, reflexivity_generic_add_face. f_equal.
  - f_equal. rewrite !flat_map_concat_map. f_equal. apply map_ext_in.
    intros i inside. apply in_seq in inside.
    assert (same : upto i (with_face (generic 0 H) k (var (shape_size H)) (var (S (shape_size H)))) =
                   upto i (generic 0 H)).
    { unfold upto, with_face; cbn [base_of gap_of faces].
      rewrite firstn_app, generic_face_length.
      replace (i - dim H) with 0 by lia. now rewrite app_nil_r. }
    now rewrite same.
  - cbn [flat_map]. unfold upto, with_face; cbn [base_of gap_of faces].
    rewrite firstn_app, generic_face_length, Nat.sub_diag. cbn [firstn].
    repeat rewrite app_nil_r. rewrite !firstn_all2 by (rewrite generic_face_length; unfold dim; lia).
    now destruct (generic 0 H).
Qed.

Lemma reflexivity_shape_args_add_face H k t u :
  shape_args (with_face H k t u) = shape_args H ++ [t;u].
Proof.
  unfold shape_args, face_args, with_face. cbn [faces base_of].
  now rewrite flat_map_app, <- app_assoc.
Qed.

Lemma reflexivity_generic_size H :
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

Lemma reflexivity_generic_args H :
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

Lemma reflexivity_lower_ambient n k A :
  scoped_ty n A -> lower_ty (n+k) A = wk_ty k (lower_ty n A).
Proof.
  intros scoped. unfold lower_ty, wk_ty. rewrite (ren_ty_ren _ _ (fun i => k + (n - 1 - i))) by reflexivity.
  rewrite !ren_ty_as_sub. eapply sub_ty_agree; [exact scoped|].
  intros i inside. f_equal. lia.
Qed.

Lemma reflexivity_type_add_face H k t u :
  ty_of (with_face H k t u) = cell k (gap_of H) (ty_of H) t u.
Proof. unfold ty_of, with_face. cbn [gap_of faces base_of]. now rewrite fold_left_app. Qed.

(* The shape excludes the final binding for the term being compared. *)
Definition reflexivity_shape_context H := tel_ctx (generic_ctx 0 H).
Definition reflexivity_shape_type H := lower_ty (shape_size H) (ty_of (generic 0 H)).

Definition reflexivity_context H := reflexivity_shape_type H :: reflexivity_shape_context H.

Definition reflexivity_result H :=
  cell Eq (gap_of H) (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0).

Lemma reflexivity_shape_context_add_face H k t u :
  reflexivity_shape_context (with_face H k t u) =
  wk_ty 1 (reflexivity_shape_type H) :: reflexivity_shape_type H :: reflexivity_shape_context H.
Proof.
  unfold reflexivity_shape_context, reflexivity_shape_type.
  rewrite reflexivity_generic_context_add_face, tel_ctx_app, generic_ctx_length.
  cbn [tel_ctx_from]. f_equal. replace (S (shape_size H)) with (shape_size H + 1) by lia.
  apply reflexivity_lower_ambient. apply ty_of_scope, generic_hom_scope.
Qed.

Lemma reflexivity_shape_type_add_face H k t u :
  reflexivity_shape_type (with_face H k t u) =
  cell k (gap_of H) (wk_ty 2 (reflexivity_shape_type H)) (var 1) (var 0).
Proof.
  unfold reflexivity_shape_type. rewrite reflexivity_generic_size_add_face,
    reflexivity_generic_add_face, reflexivity_type_add_face.
  match goal with |- _ = ?result =>
    change (cell k (gap_of H) (lower_ty (shape_size H + 2) (ty_of (generic 0 H)))
      (var (shape_size H + 2 - 1 - shape_size H))
      (var (shape_size H + 2 - 1 - S (shape_size H))) = result)
  end.
  rewrite reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
  f_equal; f_equal; lia.
Qed.

Lemma reflexivity_context_add_face H k t u :
  reflexivity_context (with_face H k t u) =
    cell k (gap_of H) (wk_ty 2 (reflexivity_shape_type H)) (var 1) (var 0) ::
    wk_ty 1 (reflexivity_shape_type H) :: reflexivity_context H.
Proof.
  unfold reflexivity_context. now rewrite reflexivity_shape_context_add_face, reflexivity_shape_type_add_face.
Qed.

Lemma reflexivity_prefix_lookup Γ Δ i :
  tyat (Γ ++ Δ) (length Γ + i) = wk_ty (length Γ) (tyat Δ i).
Proof.
  unfold tyat. rewrite nth_error_app2 by lia.
  replace (length Γ + i - length Γ) with i by lia.
  destruct (nth_error Δ i); [|reflexivity]. rewrite wk_ty_plus. f_equal. lia.
Qed.

Lemma reflexivity_template H u :
  refl H u =
  coh (reflexivity_shape_type H :: reflexivity_shape_context H)
    (cell Eq (gap_of H) (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0))
    (u :: rev (shape_args H)).
Proof.
  unfold refl, over_generic, gencoh, reflexivity_shape_context, reflexivity_shape_type, eq_.
  rewrite tel_ctx_app, length_app, !generic_ctx_length, rev_app_distr.
  cbn [tel_ctx_from length rev app].
  match goal with |- _ = ?result =>
    change (coh (lower_ty (shape_size H) (ty_of (generic 0 H)) :: tel_ctx (generic_ctx 0 H))
      (cell Eq (gap_of H) (lower_ty (shape_size H + 1) (ty_of (generic 0 H)))
        (var (shape_size H + 1 - 1 - shape_size H)) (var (shape_size H + 1 - 1 - shape_size H)))
      (u :: rev (shape_args H)) = result)
  end.
  rewrite reflexivity_lower_ambient by apply ty_of_scope, generic_hom_scope.
  replace (shape_size H + 1 - 1 - shape_size H) with 0 by lia. reflexivity.
Qed.
