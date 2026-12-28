(* The comparisons assembled in the inverse of the identity pullback. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import ConeSubstitution NatPasteSubstitution PasteSubstitution
  SelfPullDataSubstitution SourceSubstitution.

Local Lemma subst_named_coherence f D A args :
  sub f (gencoh D A args) = gencoh D A (sub_args f args).
Proof. unfold sub_args, gencoh. cbn [sub tr_tm]. now rewrite map_rev. Qed.

Lemma subst_assoc3 f W E U Z u m g :
  sub f (assoc3 W E U Z u m g) =
    assoc3 (sub f W) (sub f E) (sub f U) (sub f Z) (sub f u) (sub f m) (sub f g).
Proof. reflexivity. Qed.

Lemma subst_L_comp f W E U Y Z u m t o g c' h' d' a y c d :
  sub f (L_comp W E U Y Z u m t o g c' h' d' a y c d) =
    L_comp (sub f W) (sub f E) (sub f U) (sub f Y) (sub f Z) (sub f u) (sub f m)
      (sub f t) (sub f o) (sub f g) (sub f c') (sub f h') (sub f d') (sub f a)
      (sub f y) (sub f c) (sub f d).
Proof. reflexivity. Qed.

Lemma subst_Psi f W E Z u x g l z s a w :
  sub f (Psi W E Z u x g l z s a w) =
    Psi (sub f W) (sub f E) (sub f Z) (sub f u) (sub f x) (sub f g) (sub f l)
      (sub f z) (sub f s) (sub f a) (sub f w).
Proof. reflexivity. Qed.

Lemma subst_Fw f W E Z u x x' l z s z' s' :
  sub f (Fw W E Z u x x' l z s z' s') =
    Fw (sub f W) (sub f E) (sub f Z) (sub f u) (sub f x) (sub f x') (sub f l)
      (sub f z) (sub f s) (sub f z') (sub f s').
Proof. reflexivity. Qed.

Lemma subst_push f W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2 :
  sub f (push W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1 a2 w2) =
    push (sub f W) (sub f E) (sub f Z) (sub f u) (sub f x0) (sub f g1) (sub f l1)
      (sub f g2) (sub f i0) (sub f x3) (sub f l2) (sub f z0) (sub f s0) (sub f z3)
      (sub f s3) (sub f a1) (sub f w1) (sub f a2) (sub f w2).
Proof. reflexivity. Qed.

Lemma subst_whisk2 f W E U Z u m g g' z :
  sub f (whisk2 W E U Z u m g g' z) =
    whisk2 (sub f W) (sub f E) (sub f U) (sub f Z) (sub f u) (sub f m)
      (sub f g) (sub f g') (sub f z).
Proof. reflexivity. Qed.

Lemma subst_w1 f W E X u p :
  sub f (w1 W E X u p) = w1 (sub f W) (sub f E) (sub f X) (sub f u) (sub f p).
Proof. reflexivity. Qed.

Lemma subst_w2 f W E X u p q y :
  sub f (w2 W E X u p q y) =
    w2 (sub f W) (sub f E) (sub f X) (sub f u) (sub f p) (sub f q) (sub f y).
Proof. reflexivity. Qed.

Lemma subst_around f W E X u p q y :
  sub f (around W E X u p q y) =
    around (sub f W) (sub f E) (sub f X) (sub f u) (sub f p) (sub f q) (sub f y).
Proof.
  unfold around. cbn zeta. rewrite subst_glue, subst_mH. reflexivity.
Qed.

Local Lemma subst_unstrip f W X g q y :
  sub f (unstrip W X g q y) = unstrip (sub f W) (sub f X) (sub f g) (sub f q) (sub f y).
Proof. unfold unstrip. rewrite subst_glue, subst_mH. reflexivity. Qed.

Lemma subst_around_eq f W E X u p q i :
  sub f (around_eq W E X u p q i) =
    around_eq (sub f W) (sub f E) (sub f X) (sub f u) (sub f p) (sub f q) (sub f i).
Proof.
  unfold around_eq. cbn zeta. rewrite subst_glue, NatPasteSubstitution.subst_hm.
  cbn [sub_args map]. rewrite !subst_named_coherence.
  cbn [sub_args map]. rewrite subst_unstrip, subst_around, !subst_strip. reflexivity.
Qed.

Lemma self_a_substitution f E X p :
  sub f (self_a E X p) = self_a (sub f E) (sub f X) (sub f p).
Proof.
  unfold self_a. cbn zeta. rewrite subst_glue, NatPasteSubstitution.subst_hm.
  cbn [sub_args map].
  rewrite subst_wh, subst_self_carried, paste_substitution, nat_paste_substitution
    by (cbn [length]; lia).
  cbn [sub_args map].
  rewrite !PasteSubstitution.subst_thenm, !subst_self_lift, !self_m_substitution,
    !subst_pull_part, !PasteSubstitution.subst_identity. reflexivity.
Qed.
