(* Named coherence templates retain their shape under opaque expansion. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingSubstitution.

Section Hom.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation Args := (unfold_args h b).

Definition unfold_face (p : kind * tm * tm) : kind * tm * tm :=
  let '(k, s, t) := p in (k, U s, U t).

Definition unfold_hom (H : hom) : hom :=
  Hom (option_map (fun '(Xs, Z) => (Args Xs, U Z)) (base_of H))
    (gap_of H) (map unfold_face (faces H)).

Lemma unfold_view A : unfold_hom (view A) = view (T A).
Proof.
  induction A as [|Xs Z|k g A IH t u]; try reflexivity.
  change (unfold_hom (set_gap g (with_face (view A) k t u)) =
    set_gap g (with_face (view (T A)) k (U t) (U u))).
  unfold unfold_hom, set_gap, with_face in *. cbn [base_of faces gap_of].
  rewrite map_app. rewrite <- IH. reflexivity.
Qed.

Lemma unfold_ty_of H : T (ty_of H) = ty_of (unfold_hom H).
Proof.
  destruct H as [base gap bs].
  unfold ty_of, unfold_hom. cbn [base_of gap_of faces].
  assert (fold_faces : forall A,
    T (fold_left (fun A '(k, s, t) => cell k gap A s t) bs A) =
    fold_left (fun A '(k, s, t) => cell k gap A s t) (map unfold_face bs) (T A)).
  { induction bs as [|[[k s] t] bs IH]; [reflexivity|].
    intros A. cbn [fold_left map unfold_face]. apply (IH (cell k gap A s t)). }
  rewrite fold_faces. destruct base as [[Xs Z]|]; reflexivity.
Qed.

Lemma unfold_eq H t u : T (eq_ H t u) = eq_ (unfold_hom H) (U t) (U u).
Proof.
  change (cell Eq (gap_of H) (T (ty_of H)) (U t) (U u) =
    cell Eq (gap_of H) (ty_of (unfold_hom H)) (U t) (U u)).
  now rewrite unfold_ty_of.
Qed.

Lemma unfold_set_gap H g :
  unfold_hom (set_gap g H) = set_gap g (unfold_hom H).
Proof. reflexivity. Qed.

Lemma unfold_last_gap H :
  unfold_hom (last_gap H) = last_gap (unfold_hom H).
Proof.
  destruct H as [[[Xs Z]|] gap [|face bs]]; try reflexivity.
  change (Hom (Some (Args Xs, U Z)) (length Xs) [] =
    Hom (Some (Args Xs, U Z)) (length (map U Xs)) []).
  now rewrite length_map.
Qed.

Lemma unfold_eqT A t u : T (eqT A t u) = eqT (T A) (U t) (U u).
Proof. unfold eqT. now rewrite unfold_eq, unfold_last_gap, unfold_view. Qed.

Lemma unfold_upto H i : unfold_hom (upto i H) = upto i (unfold_hom H).
Proof. unfold unfold_hom, upto. cbn [base_of gap_of faces]. now rewrite firstn_map. Qed.

Lemma unfold_dim H : dim (unfold_hom H) = dim H.
Proof. apply length_map. Qed.

Lemma unfold_inputs H : inputs (unfold_hom H) = Args (inputs H).
Proof. destruct H as [[[]|] ? ?]; reflexivity. Qed.

Lemma unfold_shape_size H : shape_size (unfold_hom H) = shape_size H.
Proof.
  unfold shape_size. rewrite unfold_dim.
  destruct H as [[[Xs Z]|] gap bs]; [|reflexivity].
  change (S (length (map U Xs)) + 2 * length bs = S (length Xs) + 2 * length bs).
  now rewrite length_map.
Qed.

Local Lemma combine_map_right {X Y Z : Type} (F : Y -> Z) (xs : list X) (ys : list Y) :
  combine xs (map F ys) = map (fun p => (fst p, F (snd p))) (combine xs ys).
Proof.
  induction xs as [|x xs IH] in ys |- *; destruct ys; cbn; [reflexivity|reflexivity|reflexivity|].
  now rewrite IH.
Qed.

Lemma unfold_generic_shape n H : generic n (unfold_hom H) = generic n H.
Proof.
  unfold generic. rewrite unfold_inputs, unfold_dim. unfold unfold_args. rewrite length_map.
  destruct H as [[ [Xs Z] | ] gap bs];
    cbn [unfold_hom base_of gap_of faces option_map];
    rewrite combine_map_right, map_map; f_equal;
    apply map_ext; intros [i [[k s] t]]; reflexivity.
Qed.

Lemma unfold_generic_fixed n H : unfold_hom (generic n H) = generic n H.
Proof.
  unfold generic, unfold_hom. cbn [base_of gap_of faces].
  f_equal.
  - destruct (base_of H) as [[Xs Z]|]; [|reflexivity].
    cbn [option_map]. unfold unfold_args, vs. rewrite map_map. reflexivity.
  - rewrite map_map. apply map_ext. now intros [i [[k s] t]].
Qed.

Lemma unfold_generic_context_fixed n H : Ctx (generic_ctx n H) = generic_ctx n H.
Proof.
  unfold generic_ctx, generic_faces, unfold_ctx. rewrite map_app. f_equal.
  - destruct (base_of H) as [[Xs Z]|]; [|reflexivity].
    induction (length Xs) as [|m IH]; [reflexivity|].
    change (star :: map T (repeat star (S m)) = star :: repeat star (S m)).
    now rewrite IH.
  - induction (seq 0 (dim H)) as [|i remaining IH]; [reflexivity|].
    cbn [flat_map map app].
    rewrite unfold_ty_of, unfold_upto, unfold_generic_fixed, IH. reflexivity.
Qed.

Lemma unfold_generic_context_shape n H : generic_ctx n (unfold_hom H) = generic_ctx n H.
Proof.
  unfold generic_ctx, generic_faces.
  rewrite unfold_generic_shape, unfold_dim. f_equal.
  destruct H as [[[Xs Z]|] gap bs]; [|reflexivity].
  change (repeat star (S (length (map U Xs))) = repeat star (S (length Xs))).
  now rewrite length_map.
Qed.

Lemma unfold_shape_args H : Args (shape_args H) = shape_args (unfold_hom H).
Proof.
  assert (face_list : forall bs : list (kind * tm * tm),
    map U (flat_map (fun '(_, s, t) => [s; t]) bs) =
    flat_map (fun '(_, s, t) => [s; t]) (map unfold_face bs)).
  { induction bs as [|[[k s] t] bs IH]; [reflexivity|].
    cbn [flat_map map app unfold_face]. now rewrite IH. }
  unfold shape_args, face_args, unfold_hom, unfold_args.
  destruct H as [[[Xs Z]|] gap bs]; cbn [base_of faces option_map];
    [rewrite !map_app; f_equal|]; apply face_list.
Qed.

Local Lemma unfold_levels D i acc :
  Ctx (tel_ctx_from i D acc) = tel_ctx_from i (Ctx D) (Ctx acc).
Proof.
  induction D as [|A D IH] in i, acc |- *; [reflexivity|].
  change (Ctx (tel_ctx_from (S i) D (lower_ty i A :: acc)) =
    tel_ctx_from (S i) (Ctx D) (lower_ty i (T A) :: Ctx acc)).
  rewrite IH.
  assert (head : Ctx (lower_ty i A :: acc) = lower_ty i (T A) :: Ctx acc).
  { change (T (lower_ty i A) :: Ctx acc = lower_ty i (T A) :: Ctx acc).
    unfold lower_ty. now rewrite unfold_ren_ty. }
  now rewrite head.
Qed.

Lemma unfold_gencoh D A s : U (gencoh D A s) = gencoh (Ctx D) (T A) (Args s).
Proof.
  unfold gencoh, tel_ctx, lower_ty.
  change (coh (Ctx (tel_ctx_from 0 D [])) (T (ren_ty (fun n => length D - 1 - n) A)) (Args (rev s)) =
    coh (tel_ctx_from 0 (Ctx D) []) (ren_ty (fun n => length (Ctx D) - 1 - n) (T A)) (rev (Args s))).
  rewrite unfold_levels, unfold_ren_ty.
  unfold unfold_ctx, unfold_args. now rewrite length_map, map_rev.
Qed.

Lemma unfold_refl H t : U (refl H t) = refl (unfold_hom H) (U t).
Proof.
  unfold refl, over_generic. rewrite unfold_gencoh.
  rewrite unfold_generic_shape, unfold_generic_context_shape, unfold_shape_size.
  rewrite unfold_eq, unfold_generic_fixed.
  unfold unfold_ctx, unfold_args. rewrite !map_app. fold (Ctx (generic_ctx 0 H)) (Args (shape_args H)).
  rewrite unfold_generic_context_fixed, unfold_shape_args.
  cbn [map]. now rewrite unfold_ty_of, unfold_generic_fixed.
Qed.

Lemma unfold_refl_at g A u : U (refl_at g A u) = refl_at g (T A) (U u).
Proof.
  unfold refl_at. rewrite unfold_refl, <- unfold_view.
  destruct (view A) as [base gap [|face bs]]; reflexivity.
Qed.
End Hom.
