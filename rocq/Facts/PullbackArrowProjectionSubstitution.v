(* Substitution in the component comparisons along a pullback square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution PullConeSubstitution PullbackChiPrefixProjection
  PullbackRebasedArrowProjection SelfPullDataSubstitution UnaryArrowTransport UnaryMapEquations.

Lemma source_change_substitution f W V U E h a b e cmp :
  sub f (pullback_chi_source_change W V U E h a b e cmp) =
  pullback_chi_source_change (sub f W) (sub f V) (sub f U) (sub f E) (sub f h) (sub f a) (sub f b) (sub f e) (sub f cmp).
Proof.
  unfold pullback_chi_source_change, unary_map_span.
  cbn [sub tr_tm map]. fold sub.
  now rewrite subst_wh, reverse_map_equality_substitution, subst_assoc3, !subst_thenm.
Qed.

Lemma prefix_projection_substitution f v s W V U E h e a b A B l r z Z k :
  sub f (pullback_chi_prefix_projection v s W V U E h e a b A B l r z Z k) =
  pullback_chi_prefix_projection v s (sub f W) (sub f V) (sub f U) (sub f E) (sub f h) (sub f e)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z) (sub f Z) (sub f k).
Proof.
  destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end.
Qed.

Lemma generator_substitution f E S X p t i :
  sub f (gen (pull_sg E S X p t) i) = gen (pull_sg (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)) i.
Proof.
  change (gen (sub_sg f (pull_sg E S X p t)) i =
    gen (pull_sg (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)) i).
  now rewrite subst_pull_sg.
Qed.

Local Lemma square_rebase_substitution f v s W U E S X e q p t square a b A B l r z :
  sub f (square_rebased_arrow_projection v s W U E S X e q p t square a b A B l r z) =
  square_rebased_arrow_projection v s (sub f W) (sub f U) (sub f E) (sub f S) (sub f X)
    (sub f e) (sub f q) (sub f p) (sub f t) (sub f square)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z).
Proof.
  destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end.
Qed.

Lemma rebased_projection_substitution f v s W E S X p t a b A B l r z :
  sub f (pullback_rebased_arrow_projection v s W E S X p t a b A B l r z) =
  pullback_rebased_arrow_projection v s (sub f W) (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f z).
Proof.
  cbv [pullback_rebased_arrow_projection PullbackRebasedArrowProjection.U
    PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.q PullbackRebasedArrowProjection.sq
    PullbackRebasedArrowProjection.P].
  rewrite square_rebase_substitution. now rewrite !generator_substitution.
Qed.

Local Lemma left_square_substitution f W U E S X e q p t sq a A l :
  sub f (PullbackRebasedArrowProjection.square_left W U E S X e q p t sq a A l) =
  PullbackRebasedArrowProjection.square_left (sub f W) (sub f U) (sub f E) (sub f S) (sub f X) (sub f e) (sub f q) (sub f p) (sub f t) (sub f sq)
    (sub f a) (sub f A) (sub f l).
Proof. reflexivity. Qed.

Lemma pullback_left_square_change_substitution f W E S X p t a A l :
  sub f (PullbackRebasedArrowProjection.left W E S X p t a A l) =
  PullbackRebasedArrowProjection.left (sub f W) (sub f E) (sub f S) (sub f X) (sub f p) (sub f t)
    (sub f a) (sub f A) (sub f l).
Proof.
  cbv [PullbackRebasedArrowProjection.left PullbackRebasedArrowProjection.U
    PullbackRebasedArrowProjection.e PullbackRebasedArrowProjection.q PullbackRebasedArrowProjection.sq
    PullbackRebasedArrowProjection.P].
  rewrite left_square_substitution. now rewrite !generator_substitution.
Qed.
