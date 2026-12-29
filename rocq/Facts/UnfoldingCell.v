(* Named cells and face data under opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingHom.

Section Cell.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation H' := (unfold_hom h b).
Local Abbreviation B' := (unfold_face h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation Args := (unfold_args h b).

Definition unfold_cel c := Cel (H' (hom_of c)) (U (term c)).

Lemma unfold_with_face H k s t : H' (with_face H k s t) = with_face (H' H) k (U s) (U t).
Proof. unfold unfold_hom, with_face. cbn [base_of gap_of faces]. now rewrite map_app. Qed.

Lemma unfold_face_nth H i : nth i (faces (H' H)) dface = B' (nth i (faces H) dface).
Proof. exact (map_nth B' (faces H) dface i). Qed.

Lemma unfold_face_kind H i : fst (fst (nth i (faces (H' H)) dface)) = fst (fst (nth i (faces H) dface)).
Proof. rewrite unfold_face_nth. now destruct (nth i (faces H) dface) as [[k s] t]. Qed.

Lemma unfold_src H i : U (src H i) = src (H' H) i.
Proof. unfold src. rewrite unfold_face_nth. now destruct (nth i (faces H) dface) as [[k s] t]. Qed.

Lemma unfold_tgt H i : U (tgt H i) = tgt (H' H) i.
Proof. unfold tgt. rewrite unfold_face_nth. now destruct (nth i (faces H) dface) as [[k s] t]. Qed.

Lemma unfold_selected_face right i H : unfold_cel (face right i H) = face right i (H' H).
Proof. unfold face, unfold_cel. cbn [hom_of term]. rewrite unfold_upto. destruct right; now rewrite ?unfold_src, ?unfold_tgt. Qed.

Lemma unfold_to H t u : T (to_ H t u) = to_ (H' H) (U t) (U u).
Proof.
  change (cell To (gap_of H) (T (ty_of H)) (U t) (U u) =
    cell To (gap_of H) (ty_of (H' H)) (U t) (U u)).
  now rewrite unfold_ty_of.
Qed.

Lemma unfold_idt H x : U (idt H x) = idt (H' H) (U x).
Proof.
  unfold idt, over_generic. rewrite unfold_gencoh.
  rewrite unfold_generic_shape, unfold_generic_context_shape, unfold_shape_size.
  rewrite unfold_to, unfold_generic_fixed.
  unfold unfold_ctx, unfold_args. rewrite !map_app. fold (Ctx (generic_ctx 0 H)) (Args (shape_args H)).
  rewrite unfold_generic_context_fixed, unfold_shape_args.
  cbn [map]. now rewrite unfold_ty_of, unfold_generic_fixed.
Qed.

Lemma unfold_arrow_ty H x y : T (arrow_ty H x y) = arrow_ty (H' H) (U x) (U y).
Proof.
  destruct H as [[[Xs Z]|] gap [|B bs]]; cbn [arrow_ty base_of faces];
    try reflexivity; apply unfold_to.
Qed.

Lemma unfold_arrow_in g H x y c : U (arrow_in g H x y c) = arrow_in g (H' H) (U x) (U y) (U c).
Proof.
  unfold arrow_in. rewrite unfold_gencoh, unfold_generic_shape, unfold_generic_context_shape, unfold_shape_size.
  rewrite unfold_arrow_ty, unfold_set_gap, unfold_generic_fixed.
  unfold unfold_ctx, unfold_args. rewrite !map_app. fold (Ctx (generic_ctx 0 H)) (Args (shape_args H)).
  rewrite unfold_generic_context_fixed, unfold_shape_args.
  cbn [map]. now rewrite unfold_eq, unfold_ty_of, unfold_generic_fixed.
Qed.

Lemma unfold_arrow_of H x y c : U (arrow_of H x y c) = arrow_of (H' H) (U x) (U y) (U c).
Proof. apply unfold_arrow_in. Qed.

Lemma unfold_cong_T A x y c : U (cong_T A x y c) = cong_T (T A) (U x) (U y) (U c).
Proof. unfold cong_T. now rewrite unfold_arrow_of, unfold_last_gap, unfold_view. Qed.

Lemma unfold_inverse_hom g A : H' (inverse_hom g A) = inverse_hom g (T A).
Proof.
  unfold inverse_hom. rewrite <- unfold_view.
  destruct (view A) as [base gap [|B bs]]; reflexivity.
Qed.
End Cell.
