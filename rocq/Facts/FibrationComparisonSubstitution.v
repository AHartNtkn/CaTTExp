(* The terms used in the inverse data of a fibration lift. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Limits.
From CaTTExp.Facts Require Import CompositionSubstitution ConeSubstitution
  FibrationShapeSubstitution NamedTermSubstitution StructureSourceSubstitution WhiskSubstitution.
Import ListNotations.

Lemma celv_substitution f v s W Z t u a :
  sub_cel f (celv v s W Z t u a) = celv v s (sub f W) (sub f Z) (sub f t) (sub f u) (sub f a).
Proof. now destruct v. Qed.

Lemma celv_dimension v s W Z t u a : dim (hom_of (celv v s W Z t u a)) = 1.
Proof. now destruct v. Qed.

Lemma pre_celv_substitution f v s W h T Z t u a :
  sub_cel f (pre W h (celv v s T Z t u a)) =
    pre (sub f W) (sub f h) (celv v s (sub f T) (sub f Z) (sub f t) (sub f u) (sub f a)).
Proof.
  destruct v; unfold pre, celv.
  all: rewrite whisk_no_post_substitution by discriminate; reflexivity.
Qed.

Lemma pre_celv_dimension v s W h T Z t u a :
  dim (hom_of (pre W h (celv v s T Z t u a))) = 1.
Proof. now destruct v. Qed.

Lemma postc_celv_substitution f v s W Z t u a X p :
  sub_cel f (postc (celv v s W Z t u a) X p) =
    postc (celv v s (sub f W) (sub f Z) (sub f t) (sub f u) (sub f a)) (sub f X) (sub f p).
Proof. destruct v,s; reflexivity. Qed.

Lemma postc_celv_dimension v s W Z t u a X p :
  dim (hom_of (postc (celv v s W Z t u a) X p)) = 1.
Proof. now destruct v. Qed.

Lemma seqc_one_substitution f a b :
  dim (hom_of a) = 1 -> dim (hom_of b) = 1 ->
  sub_cel f (seqc a b) = seqc (sub_cel f a) (sub_cel f b).
Proof.
  intros left right. unfold seqc.
  change (dim (hom_of (sub_cel f a))) with (dim (sub_hom f (hom_of a))).
  rewrite subst_hom_dim.
  apply cmp_substitution; lia.
Qed.

Lemma thenv_one_substitution f v a b :
  dim (hom_of a) = 1 -> dim (hom_of b) = 1 ->
  sub_cel f (thenv v a b) = thenv v (sub_cel f a) (sub_cel f b).
Proof. intros left right. destruct v; cbn [thenv]; now apply seqc_one_substitution. Qed.

Local Lemma distr_substitution f v s A B g0 g1 x g2 y X p :
  sub f (distr v s A B g0 g1 x g2 y X p) =
    distr v s (sub f A) (sub f B) (sub f g0) (sub f g1) (sub f x) (sub f g2) (sub f y) (sub f X) (sub f p).
Proof. unfold distr. rewrite subst_gencoh. reflexivity. Qed.

Local Lemma chi_substitution f v s E X p T u u' a :
  sub f (chi v s E X p T u u' a) =
    chi v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a).
Proof.
  unfold chi. cbn zeta.
  set (P := Lsg v s T E u').
  set (W := gen P 0). set (t := gen P 1). set (e := gen P 2).
  set (tu := thenm W T E t u). set (tu' := thenm W T E t u').
  set (w := celv v s W E tu' e (gen P 3)).
  set (ta := pre W t (celv v s T E u u' a)).
  match goal with
  | |- sub f (lft ?Q ?args ?i) = _ =>
      change (sub f (lft Q args i)) with (lft (sub_sg f Q) (sub_args f args) i)
  end.
  cbn [sub_args map].
  rewrite rsg_substitution, distr_substitution.
  assert (ta_sub : sub_cel f ta = pre (sub f W) (sub f t)
    (celv v s (sub f T) (sub f E) (sub f u) (sub f u') (sub f a))).
  { unfold ta. apply pre_celv_substitution. }
  assert (w_sub : sub_cel f w = celv v s (sub f W) (sub f E) (sub f tu') (sub f e) (sub f (gen P 3))).
  { unfold w. apply celv_substitution. }
  assert (ta_dim : dim (hom_of ta) = 1) by (unfold ta; apply pre_celv_dimension).
  assert (w_dim : dim (hom_of w) = 1) by (unfold w; apply celv_dimension).
  pose proof (f_equal term ta_sub) as ta_term.
  pose proof (f_equal term (thenv_one_substitution f v ta w ta_dim w_dim)) as then_term.
  change (sub f (term ta) = term (pre (sub f W) (sub f t)
    (celv v s (sub f T) (sub f E) (sub f u) (sub f u') (sub f a)))) in ta_term.
  change (sub f (term (thenv v ta w)) = term (thenv v (sub_cel f ta) (sub_cel f w))) in then_term.
  rewrite ta_term, then_term, ta_sub, w_sub.
  pose proof (f_equal term (postc_celv_substitution f v s W E tu' e (gen P 3) X p)) as post_term.
  change (sub f (term (postc w X p)) =
    term (postc (celv v s (sub f W) (sub f E) (sub f tu') (sub f e) (sub f (gen P 3))) (sub f X) (sub f p))) in post_term.
  rewrite post_term.
  unfold tu, tu', W, t, e. rewrite !StructureSourceSubstitution.subst_thenm.
  cbn [sub tr_tm]. fold sub_sg. unfold P. now rewrite !lsg_substitution.
Qed.

Lemma cart1_substitution f v s E X p T u u' a :
  sub_ty f (cart1 v s E X p T u u' a) =
    cart1 v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a).
Proof.
  unfold cart1, Inv1. rewrite subst_eqT. cbn [sub_ty tr_ty map sub tr_tm]. fold sub_sg.
  now rewrite lsg_substitution, rsg_substitution.
Qed.

Lemma cart2_substitution f v s E X p T u u' a j :
  sub_ty f (cart2 v s E X p T u u' a j) =
    cart2 v s (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a) (sub f j).
Proof.
  unfold cart2, Inv2, cong_T. rewrite subst_eqT, subst_arrow_of, chi_substitution.
  cbn [sub_ty tr_ty map sub tr_tm]. fold sub_sg.
  now rewrite !lsg_substitution, !rsg_substitution.
Qed.
