(* Substitution in the map to the pullback and its two projection comparisons. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import ConePartsSubstitution ConeSubstitution PasteSubstitution
  PullConeSubstitution SourceSubstitution.

Local Notation "'self_signature' E X p" := (pull_sg E X X p (id_ob X))
  (at level 9, E at level 8, X at level 8, p at level 8).

Lemma subst_self_lift f E X p s j :
  sub f (lft (self_signature E X p) s j) =
    lft (self_signature (sub f E) (sub f X) (sub f p)) (sub_args f s) j.
Proof.
  change (sub f (lft (self_signature E X p) s j))
    with (lft (sub_sg f (self_signature E X p)) (sub_args f s) j).
  now rewrite subst_pull_sg, PasteSubstitution.subst_identity.
Qed.

Lemma subst_self_carried f E X p s j args :
  length s = 4 -> 0 < j < 4 ->
  sub f (carried_ (part_at (self_signature E X p) s j) args) =
    carried_ (part_at (self_signature (sub f E) (sub f X) (sub f p)) (sub_args f s) j)
      (sub_args f args).
Proof.
  intros width bound.
  pose proof (pull_part_at_substitution f E X X p (id_ob X) s j width bound) as part.
  rewrite PasteSubstitution.subst_identity in part.
  now apply (carried_substitution _ _ _ part).
Qed.

Lemma subst_self_drop f E X p s j args :
  length s = 4 -> 0 < j < 4 ->
  sub f (drop_ (part_at (self_signature E X p) s j) args) =
    drop_ (part_at (self_signature (sub f E) (sub f X) (sub f p)) (sub_args f s) j)
      (sub_args f args).
Proof.
  intros width bound.
  pose proof (pull_part_at_substitution f E X X p (id_ob X) s j width bound) as part.
  rewrite PasteSubstitution.subst_identity in part.
  now apply (drop_substitution _ _ _ part).
Qed.

Lemma subst_swap_one f E X p :
  sub f (swap_one E X p) = swap_one (sub f E) (sub f X) (sub f p).
Proof. reflexivity. Qed.

Local Lemma subst_span f H c x y h d :
  sub f (span H c x y h d) =
    span (sub_hom f H) (sub f c) (sub f x) (sub f y) (sub f h) (sub f d).
Proof. unfold span. rewrite subst_glue. reflexivity. Qed.

Lemma subst_unit_r f W X q :
  sub f (unit_r W X q) = unit_r (sub f W) (sub f X) (sub f q).
Proof. reflexivity. Qed.

Local Lemma subst_Hc f W E U Y u m t g b a y c d :
  sub f (Hc W E U Y u m t g b a y c d) =
    Hc (sub f W) (sub f E) (sub f U) (sub f Y) (sub f u) (sub f m)
      (sub f t) (sub f g) (sub f b) (sub f a) (sub f y) (sub f c) (sub f d).
Proof. reflexivity. Qed.

Lemma subst_strip f W X g q i :
  sub f (strip W X g q i) = strip (sub f W) (sub f X) (sub f g) (sub f q) (sub f i).
Proof.
  unfold strip. rewrite subst_glue, subst_mH. reflexivity.
Qed.

Lemma self_m_substitution f E X p :
  sub f (self_m E X p) = self_m (sub f E) (sub f X) (sub f p).
Proof.
  unfold self_m. rewrite subst_self_lift. reflexivity.
Qed.

Local Ltac rewrite_projection_fields :=
  rewrite subst_Hc, subst_span, subst_mH, !subst_self_carried, !subst_self_drop
    by (cbn [length]; lia);
  cbn [sub_args map].

Local Ltac rewrite_projection_arguments :=
  rewrite ?subst_unit_r, ?subst_strip, !PasteSubstitution.subst_thenm,
    !subst_self_lift, !self_m_substitution, !subst_pull_part,
    !PasteSubstitution.subst_identity, !subst_swap_one;
  reflexivity.

Lemma self_e_substitution f E X p :
  sub f (self_e E X p) = self_e (sub f E) (sub f X) (sub f p).
Proof.
  unfold self_e. cbn zeta.
  rewrite_projection_fields.
  rewrite_projection_arguments.
Qed.

Lemma self_x_substitution f E X p :
  sub f (self_x E X p) = self_x (sub f E) (sub f X) (sub f p).
Proof.
  unfold self_x. cbn zeta.
  rewrite_projection_fields.
  rewrite !self_e_substitution.
  rewrite_projection_arguments.
Qed.
