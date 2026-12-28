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

Lemma mv_substitution f n H a b a' b' m k l :
  base_of H <> None ->
  sub f (mv n H a b a' b' m k l) =
  mv n (sub_hom f H) (sub f a) (sub f b) (sub f a') (sub f b') (sub f m) (sub f k) (sub f l).
Proof.
  intros based.
  unfold mv.
  change (faces (sub_hom f H)) with (map (NamedTermSubstitution.subst_face f) (faces H)).
  destruct (faces H) as [|[[kind left] right] rest]; cbn [map NamedTermSubstitution.subst_face].
  - assert (endpoint : end_hom (the_I n) false (sub_hom f H) =
      sub_hom f (end_hom (the_I n) false H)).
    { symmetry. now rewrite end_hom_substitution, subst_the_I. }
    fold (end_hom (the_I n) false H) (end_hom (the_I n) false (sub_hom f H)).
    rewrite !endpoint.
    rewrite !generic_substitution, !generic_ctx_substitution, !shape_size_substitution,
      !shape_args_substitution, WhiskSubstitution.input_length_substitution.
    rewrite subst_gencoh, subst_args_app. reflexivity.
  - unfold con_eq. cbn [sub tr_tm tr_tel tel_size]. fold sub sub_ty.
    rewrite !move_motive_substitution by exact based.
    rewrite !sub_wk_ambient.
    rewrite <- !ty_of_substitution, !subst_hom_set_gap.
    rewrite !end_hom_substitution by exact based.
    rewrite subst_the_I. reflexivity.
Qed.
