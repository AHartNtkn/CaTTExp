(* Substitution in the two projection comparisons used by paste. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import ConePartsSubstitution ConeSubstitution PullConeSubstitution.
Import ListNotations.

Lemma subst_Lc f W U Y Z k t o c a h d :
  sub f (Lc W U Y Z k t o c a h d) =
    Lc (sub f W) (sub f U) (sub f Y) (sub f Z) (sub f k) (sub f t)
      (sub f o) (sub f c) (sub f a) (sub f h) (sub f d).
Proof. reflexivity. Qed.

Lemma subst_three f H x0 x1 x2 x3 l1 i l2 :
  sub f (three H x0 x1 x2 x3 l1 i l2) =
    three (sub_hom f H) (sub f x0) (sub f x1) (sub f x2) (sub f x3)
      (sub f l1) (sub f i) (sub f l2).
Proof. unfold three. rewrite subst_glue. reflexivity. Qed.

Lemma subst_mH f W Z : sub_hom f (mH W Z) = mH (sub f W) (sub f Z).
Proof. reflexivity. Qed.

Local Lemma subst_thenm f X Y Z p q :
  sub f (thenm X Y Z p q) = thenm (sub f X) (sub f Y) (sub f Z) (sub f p) (sub f q).
Proof. reflexivity. Qed.

Local Lemma subst_identity f X : sub f (id_ob X) = id_ob (sub f X).
Proof. reflexivity. Qed.

Lemma sub_nth_inside f xs i :
  i < length xs -> sub f (nth i xs (var 0)) = nth i (sub_args f xs) (var 0).
Proof.
  intros bound. unfold sub_args.
  rewrite (nth_indep (map (sub f) xs) (var 0) (sub f (var 0))) by now rewrite length_map.
  symmetry. apply map_nth.
Qed.

Theorem paste_substitution f E X p σ e :
  length σ = 4 -> 6 <= length e ->
  sub f (paste E X p σ e) = paste (sub f E) (sub f X) (sub f p) (sub_args f σ) (sub_args f e).
Proof.
  intros σ_width e_width.
  pose proof (pull_part_at_substitution f E X X p (id_ob X) σ 1 σ_width ltac:(lia)) as first.
  pose proof (pull_part_at_substitution f E X X p (id_ob X) σ 2 σ_width ltac:(lia)) as second.
  rewrite subst_identity in first, second.
  unfold paste. cbn zeta.
  rewrite subst_three, subst_mH, !subst_thenm, !subst_identity, !subst_Lc.
  rewrite (carried_substitution _ _ _ first), (carried_substitution _ _ _ second).
  rewrite (drop_substitution _ _ _ first), (drop_substitution _ _ _ second).
  cbn [sub_args map].
  now rewrite !sub_nth_inside by lia.
Qed.
