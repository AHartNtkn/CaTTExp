(* The move between the two endpoint comparisons at an arrow slot. *)
From CaTTExp.Facts Require Import ArrowMoveScope ArrowTensorSubstitution ConeSubstitution
  NamedTermSubstitution SourceSubstitution WhiskSubstitution.
From CaTTExp.Kernel Require Import Named.
Import ListNotations.

Local Lemma view_weakened_move_base H :
  base_of H <> None -> base_of (view (wk_ty 2 (ty_of H))) <> None.
Proof.
  unfold wk_ty. rewrite ArrowMoveScope.view_ren_base, view_ty_of_base.
  now destruct (base_of H) as [[Xs Z]|].
Qed.

Local Lemma move_motive_substitution f n H x y :
  base_of H <> None ->
  sub_ty (up_sub 2 f) (ty_of (tens (the_I n) (view (wk_ty 2 (ty_of H))) x y)) =
  ty_of (tens (the_I n) (view (wk_ty 2 (ty_of (sub_hom f H))))
    (sub (up_sub 2 f) x) (sub (up_sub 2 f) y)).
Proof.
  intros based.
  rewrite <- ty_of_substitution, tens_substitution by now apply view_weakened_move_base.
  rewrite subst_the_I, <- view_substitution, subst_wk_ty, ty_of_substitution.
  reflexivity.
Qed.

Local Lemma con_eq_substitution f H H' left u C C' p p' y c :
  sub_hom f H = H' ->
  sub_ty (up_sub 2 f) (C (var 1)) = C' (var 1) ->
  sub f p = p' ->
  sub f (con_eq H left u C p y c) =
  con_eq H' left (sub f u) C' p' (sub f y) (sub f c).
Proof.
  intros <- motive <-.
  change (con (ePt left (gap_of H) (sub_ty f (ty_of H)) (sub f u))
    (sub_ty (up_sub 2 f) (C (var 1))) (sub f p) [sub f c; sub f y] =
    con_eq (sub_hom f H) left (sub f u) C' (sub f p) (sub f y) (sub f c)).
  now rewrite motive, <- ty_of_substitution.
Qed.

Lemma mv_substitution f n H a b a' b' m k l :
  base_of H <> None ->
  sub f (mv n H a b a' b' m k l) =
  mv n (sub_hom f H) (sub f a) (sub f b) (sub f a') (sub f b') (sub f m) (sub f k) (sub f l).
Proof.
  intros based.
  unfold mv.
  change (faces (sub_hom f H)) with (map (NamedTermSubstitution.subst_face f) (faces H)).
  destruct (faces H) as [|[[kind left] right] rest]; cbn [map NamedTermSubstitution.subst_face].
  - assert (endpoint :
      hom_of (at_end (the_I n) false (Cel (sub_hom f H) (var 0))) =
      sub_hom f (hom_of (at_end (the_I n) false (Cel H (var 0))))).
    { change (end_hom (the_I n) false (sub_hom f H) = sub_hom f (end_hom (the_I n) false H)).
      symmetry. now rewrite end_hom_substitution, subst_the_I. }
    rewrite !endpoint.
    rewrite !generic_substitution, !generic_ctx_substitution, !shape_size_substitution,
      !shape_args_substitution, WhiskSubstitution.input_length_substitution.
    rewrite subst_gencoh, subst_args_app. reflexivity.
  - assert (endpoint : forall side,
      sub_hom f (set_gap n (end_hom (the_I n) side H)) =
      set_gap n (end_hom (the_I n) side (sub_hom f H))).
    { intro side. now rewrite subst_hom_set_gap, end_hom_substitution, subst_the_I by exact based. }
    apply con_eq_substitution; [apply endpoint| |].
    + now rewrite move_motive_substitution, sub_wk_ambient by exact based.
    + apply con_eq_substitution; [apply endpoint| |reflexivity].
      now rewrite move_motive_substitution, sub_wk_ambient by exact based.
Qed.
