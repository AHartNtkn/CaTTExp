(* Opaque unfolding commutes with the recursive computation of a composite. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import CompositionSubstitution UnfoldingCell UnfoldingHom.

Section Composite.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation H' := (unfold_hom h b).
Local Abbreviation C' := (unfold_cel h b).
Local Abbreviation B' := (unfold_face h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation Args := (unfold_args h b).

Local Lemma unfold_replace_faces m H low up up' :
  (forall i t, U (up i t) = up' i (U t)) ->
  H' (replace_faces m H low up) = replace_faces m (H' H) (B' low) up'.
Proof.
  intros boundary. unfold replace_faces at 1 2. rewrite unfold_dim.
  unfold unfold_hom. cbn [base_of gap_of faces].
  apply (f_equal (Hom _ _)). rewrite combine_map_right, !map_map. apply map_ext.
  intros [i [[k t] u]]. cbn [fst snd unfold_face].
  destruct (i <? m), (i =? m); cbn [unfold_face]; now rewrite ?boundary.
Qed.

Theorem unfold_cmp_fuel fuel after m c a :
  C' (cmp_ fuel after m c a) = cmp_ fuel after m (C' c) (C' a).
Proof.
  revert after c a. induction fuel as [|fuel IH]; [reflexivity|].
  intros after [H t] [A u].
  set (ends := fun H F =>
    let k := fst (fst (nth m (faces H) dface)) in
    if after then (k, src H m, tgt F m) else (k, src F m, tgt H m)).
  set (whole := fun H a => replace_faces m H (ends H (hom_of a))
    (fun i s => term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) s) a))).
  assert (translate : forall H a, H' (whole H a) = whole (H' H) (C' a)).
  { intros G [F f]. unfold whole.
    rewrite unfold_replace_faces with
      (up' := fun i s => term (cmp_face (cmp_ fuel) after m i (Cel (upto i (H' G)) s) (Cel (H' F) (U f)))).
    - apply f_equal2 with (f := replace_faces m (H' G)); [|reflexivity].
      unfold ends. cbn [hom_of unfold_cel]. rewrite unfold_face_kind.
      destruct after; cbn [unfold_face]; now rewrite unfold_src, unfold_tgt.
    - intros i s. rewrite <- unfold_upto. unfold cmp_face.
      destruct after; [|destruct (i =? S m)].
      + exact (f_equal term (IH true (Cel (upto i G) s) (Cel F f))).
      + exact (f_equal term (IH true (Cel F f) (Cel (upto i G) s))).
      + exact (f_equal term (IH false (Cel (upto i G) s) (Cel F f))). }
  assert (kind : fst (fst (nth m (faces (H' H)) dface)) = fst (fst (nth m (faces H) dface)))
    by apply unfold_face_kind.
  cbn [unfold_cel cmp_ hom_of term]. fold ends whole.
  apply (f_equal2 Cel); [exact (translate H (Cel A u))|].
  cbn [term]. rewrite unfold_generic_shape, unfold_generic_context_shape, unfold_shape_size, kind.
  set (G := generic 0 H).
  set (F := with_face (upto m G) (fst (fst (nth m (faces H) dface)))
    (if after then tgt G m else var (S (shape_size H)))
    (if after then var (S (shape_size H)) else src G m)).
  assert (fixed_G : H' G = G) by apply unfold_generic_fixed.
  assert (fixed_F : H' F = F).
  { unfold F. rewrite unfold_with_face, unfold_upto, fixed_G.
    destruct after; now rewrite ?unfold_src, ?unfold_tgt, ?fixed_G. }
  rewrite unfold_gencoh. apply (f_equal3 gencoh).
  - unfold unfold_ctx. rewrite map_app. fold (Ctx (generic_ctx 0 H)).
    rewrite unfold_generic_context_fixed. cbn [map].
    now rewrite !unfold_ty_of, unfold_upto, fixed_G, fixed_F.
  - change (T (ty_of (whole G (Cel F (var (S (S (shape_size H))))))) =
      ty_of (whole G (Cel F (var (S (S (shape_size H))))))).
    rewrite unfold_ty_of, translate, fixed_G. unfold unfold_cel; cbn [hom_of term].
    now rewrite fixed_F.
  - unfold unfold_args. rewrite map_app. fold (Args (shape_args H)).
    rewrite unfold_shape_args. cbn [map]. destruct after; now rewrite ?unfold_src, ?unfold_tgt.
Qed.

Lemma unfold_cmp m t u : C' (cmp m t u) = cmp m (C' t) (C' u).
Proof.
  unfold cmp. change (S (dim (hom_of (C' t)))) with (S (dim (H' (hom_of t)))).
  rewrite unfold_dim. apply unfold_cmp_fuel.
Qed.

Lemma unfold_pcmp m t u : C' (pcmp m t u) = pcmp m (C' t) (C' u).
Proof.
  unfold pcmp. change (dim (hom_of (C' u))) with (dim (H' (hom_of u))).
  rewrite unfold_dim. destruct (dim (hom_of u) =? S m); [apply unfold_cmp|apply unfold_cmp_fuel].
Qed.

Lemma unfold_seqc t u : C' (seqc t u) = seqc (C' t) (C' u).
Proof.
  unfold seqc. change (dim (hom_of (C' t))) with (dim (H' (hom_of t))).
  rewrite unfold_dim. apply unfold_cmp.
Qed.
End Composite.
