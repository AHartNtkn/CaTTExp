(* Opaque unfolding of arrow endpoints, tensors, and the arrow row. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingCell UnfoldingComposite UnfoldingHom
  UnfoldingWhisk.

Section Arrow.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation H' := (unfold_hom h b).
Local Abbreviation C' := (unfold_cel h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).

Definition unfold_slot I := Slot (U (I_ob I)) (U (I_0 I)) (U (I_1 I)) (U (I_i I)) (I_at I).
Local Abbreviation I' := unfold_slot.

Lemma unfold_the_I n : I' (the_I n) = the_I n.
Proof. reflexivity. Qed.

Lemma unfold_at_end I end_ c : C' (at_end I end_ c) = at_end (I' I) end_ (C' c).
Proof.
  unfold at_end. rewrite unfold_whisk. unfold unfold_plugs.
  rewrite !map_app, !map_repeat. cbn [map option_map unfold_slot I_at I_0 I_1].
  change (hom_of (C' c)) with (H' (hom_of c)). rewrite unfold_inputs.
  unfold unfold_args. rewrite length_map. now destruct end_.
Qed.

Lemma unfold_end_hom I end_ H : H' (end_hom I end_ H) = end_hom (I' I) end_ (H' H).
Proof. exact (f_equal hom_of (unfold_at_end I end_ (Cel H (var 0)))). Qed.

Local Lemma unfold_end_term I end_ H t :
  U (term (at_end I end_ (Cel H t))) = term (at_end (I' I) end_ (Cel (H' H) (U t))).
Proof. exact (f_equal term (unfold_at_end I end_ (Cel H t))). Qed.

Local Lemma unfold_endpoint_cell I H t end_ :
  C' (Cel (set_gap (I_at I) (end_hom I end_ H)) t) =
  Cel (set_gap (I_at (I' I)) (end_hom (I' I) end_ (H' H))) (U t).
Proof.
  change (Cel (H' (set_gap (I_at I) (end_hom I end_ H))) (U t) =
    Cel (set_gap (I_at (I' I)) (end_hom (I' I) end_ (H' H))) (U t)).
  now rewrite unfold_set_gap, unfold_end_hom.
Qed.

Theorem unfold_tensor_fuel fuel :
  (forall I H p q, H' (tens_ fuel I H p q) = tens_ fuel (I' I) (H' H) (U p) (U q)) /\
  (forall I c, C' (tens_cel fuel I c) = tens_cel fuel (I' I) (C' c)).
Proof.
  induction fuel as [|fuel [IH_hom IH_cel]]; [now split|]. split.
  - intros I H p q.
    set (P := Cel (set_gap (I_at I) (end_hom I false H)) p).
    set (Q := Cel (set_gap (I_at I) (end_hom I true H)) q).
    pose proof (unfold_endpoint_cell I H p false) as P_image. fold P in P_image.
    pose proof (unfold_endpoint_cell I H q true) as Q_image. fold Q in Q_image.
    cbn [tens_]. rewrite unfold_dim. fold P Q.
    destruct (dim H) as [|d].
    + rewrite unfold_with_face. exact (f_equal (fun t => with_face (hom_of t) To (U p) (U q)) P_image).
    + set (boundary := fun I H => fix go (left : bool) (j : nat) (c : cel) : cel :=
        match j with
        | 0 => c
        | S i => if left then cmp i (go false i c) (tens_cel fuel I (face true i H))
                 else pcmp i (tens_cel fuel I (face false i H)) (go true i c)
        end).
      assert (edge : forall i end_, C' (tens_cel fuel I (face end_ i H)) =
        tens_cel fuel (I' I) (face end_ i (H' H))).
      { intros i end_. now rewrite IH_cel, unfold_selected_face. }
      assert (boundary_image : forall j left c,
        C' (boundary I H left j c) = boundary (I' I) (H' H) left j (C' c)).
      { induction j as [|i IH]; intros left c; [reflexivity|].
        destruct left.
        - change (C' (cmp i (boundary I H false i c) (tens_cel fuel I (face true i H))) =
            cmp i (boundary (I' I) (H' H) false i (C' c)) (tens_cel fuel (I' I) (face true i (H' H)))).
          now rewrite unfold_cmp, IH, edge.
        - change (C' (pcmp i (tens_cel fuel I (face false i H)) (boundary I H true i c)) =
            pcmp i (tens_cel fuel (I' I) (face false i (H' H))) (boundary (I' I) (H' H) true i (C' c))).
          now rewrite unfold_pcmp, IH, edge. }
      assert (combined : forall e e',
        let s := cmp d (tens_cel fuel I (face false d H)) (boundary I H true d e) in
        let t := cmp d (boundary I H false d e') (tens_cel fuel I (face true d H)) in
        let s' := cmp d (tens_cel fuel (I' I) (face false d (H' H))) (boundary (I' I) (H' H) true d (C' e)) in
        let t' := cmp d (boundary (I' I) (H' H) false d (C' e')) (tens_cel fuel (I' I) (face true d (H' H))) in
        H' (with_face (hom_of s) To (term s) (term t)) = with_face (hom_of s') To (term s') (term t')).
      { intros e e' s t s' t'.
        assert (same_s : C' s = s') by (unfold s, s'; now rewrite unfold_cmp, edge, boundary_image).
        assert (same_t : C' t = t') by (unfold t, t'; now rewrite unfold_cmp, edge, boundary_image).
        rewrite unfold_with_face.
        exact (f_equal2 (fun u v => with_face (hom_of u) To (term u) (term v)) same_s same_t). }
      destruct (Nat.even d); cbn zeta.
      * pose proof (combined Q P) as result. cbn zeta in result. now rewrite P_image, Q_image in result.
      * pose proof (combined P Q) as result. cbn zeta in result. now rewrite P_image, Q_image in result.
  - intros I [H t].
    set (whole := fun I c => tens_ fuel I (hom_of c) (term (at_end I false c)) (term (at_end I true c))).
    assert (whole_image : forall I H t, H' (whole I (Cel H t)) = whole (I' I) (Cel (H' H) (U t))).
    { intros J K u. unfold whole. cbn [hom_of]. now rewrite IH_hom, !unfold_end_term. }
    change (C' (tens_cel (S fuel) I (Cel H t)) = tens_cel (S fuel) (I' I) (Cel (H' H) (U t))).
    cbn [tens_cel hom_of term].
    lazymatch goal with |- C' (Cel ?L ?x) = Cel ?R ?y => change (Cel (H' L) (U x) = Cel R y) end.
    apply (f_equal2 Cel); [exact (whole_image I H t)|].
    rewrite unfold_generic_shape, unfold_generic_context_shape, unfold_shape_size.
    rewrite unfold_gencoh. apply (f_equal3 gencoh).
    + unfold unfold_ctx. rewrite map_app. fold (Ctx (generic_ctx 0 H)).
      rewrite unfold_generic_context_fixed. cbn [map]. now rewrite unfold_ty_of, unfold_generic_fixed.
    + set (G := generic 0 H). set (o := shape_size H).
      set (J := Slot (var (I_at I)) (var (S o)) (var (S (S o))) (var (S (S (S o)))) (I_at I)).
      change (T (ty_of (whole J (Cel G (var o)))) = ty_of (whole J (Cel G (var o)))).
      rewrite unfold_ty_of, whole_image. unfold G. now rewrite unfold_generic_fixed.
    + unfold unfold_args. rewrite map_app. fold (Args (shape_args H)). now rewrite unfold_shape_args.
Qed.

Lemma unfold_tens I H p q : H' (tens I H p q) = tens (I' I) (H' H) (U p) (U q).
Proof. unfold tens. rewrite unfold_dim. apply (Logic.proj1 (unfold_tensor_fuel _)). Qed.

Lemma unfold_at_arrow I c : C' (at_arrow I c) = at_arrow (I' I) (C' c).
Proof.
  unfold at_arrow. change (hom_of (C' c)) with (H' (hom_of c)).
  rewrite unfold_dim. apply (Logic.proj2 (unfold_tensor_fuel _)).
Qed.
End Arrow.
