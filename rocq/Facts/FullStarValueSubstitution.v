(* Substitution on the chosen family map of the arrow classifier (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryActions NamedTermSubstitution
 PasteSubstitution SourceSubstitution.
Import ListNotations.

Lemma full_star_arrow_value_substitution f v s G X H a b m e :
  length G = fib_size ->
  let F := Fam v s G in
  let '(g, square) := full_star_arrow_value F X H a b m e in
  (sub f g, sub f square) =
  full_star_arrow_value (sub_fam f F) (sub f X) (sub f H) (sub f a) (sub f b) (sub f m) (sub f e).
Proof.
  intro width. cbv zeta.
  destruct (filler_family_projections f v s G width) as [total map_].
  unfold full_star_arrow_value, full_star_value_from_projections. cbv zeta.
  rewrite total, map_.
  rewrite subst_glue, filler_h1_substitution. cbn [sub_args map].
  rewrite filler_post_eqT_substitution, !filler_assoc_substitution, filler_whisk_eq_substitution.
  now rewrite !subst_thenm, !subst_pull_part.
Qed.

Lemma full_star_classifier_value_substitution f P X v s G :
  length G = fib_size ->
  let F := Fam v s G in
  let '(g,c) := full_star_classifier_value P X F in
  (sub f g, sub f c) = full_star_classifier_value (sub_sg f P) (sub f X) (sub_fam f F).
Proof.
  intro width. cbv zeta. unfold full_star_classifier_value.
  destruct v; cbv beta iota zeta delta [family_sign sub_fam tr_fam];
    apply full_star_arrow_value_substitution; exact width.
Qed.

Lemma full_star_classifier_value_weaken n P X v s G :
  length G = fib_size ->
  let F := Fam v s G in
  let '(g,c) := full_star_classifier_value P X F in
  (wk n g, wk n c) = full_star_classifier_value (wk_sg n P) (wk n X) (wk_fam n F).
Proof.
  intro width. cbv zeta.
  pose proof (full_star_classifier_value_substitution (fun i => var (n+i)) P X v s G width) as action.
  cbv zeta in action.
  destruct (full_star_classifier_value P X (Fam v s G)) as [g c].
  cbv zeta in action |- *. rewrite !wk_as_sub, ConeSubstitution.wk_sg_as_sub.
  assert (family : wk_fam n (Fam v s G) = sub_fam (fun i => var (n+i)) (Fam v s G)).
  { cbn [sub_fam tr_fam wk_fam tr_fam]. f_equal. apply map_ext. apply wk_as_sub. }
  now rewrite family.
Qed.
