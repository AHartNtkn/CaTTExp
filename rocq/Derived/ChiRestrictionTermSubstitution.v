(* Substitution in the transports used by right-cone restriction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DirectedArrowEquality FibrationUnaryWhiskering
  LiftArrowTransformEquations NamedTermSubstitution PasteSubstitution PullbackConeBaseNaturality
  PullbackLiftTotalArrow SelfPullDataSubstitution UnaryArrowTransport UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightConeRebase.
Import ListNotations.
Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation seq_ := ChiRestrictionEquation.seq_.
Local Abbreviation post := post_lift_cell.
Local Abbreviation seq_sub := ChiRightConeRebase.prefix_compose_substitution.
Local Abbreviation post_sub := UnaryWhiskeringEquations.post_lift_cell_substitution.
Local Abbreviation path_sub := PullbackConeBaseNaturality.unary_post_path_substitution.

Lemma move_arrow_substitution f variance side W E a b A B l r x :
  sub f (move variance side W E a b A B l r x) =
  move variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f x).
Proof. destruct variance; apply move_unary_arrow_substitution. Qed.

Lemma moved_arrow_post_substitution f variance side W E X a b A B l r x p :
  sub f (lift_moved_arrow_postcomposition variance side W E X a b A B l r x p) =
  lift_moved_arrow_postcomposition variance side (sub f W) (sub f E) (sub f X) (sub f a) (sub f b)
    (sub f A) (sub f B) (sub f l) (sub f r) (sub f x) (sub f p).
Proof.
  destruct variance; unfold lift_moved_arrow_postcomposition, MovedArrowPostcomposition.moved_arrow_postcomposition;
    rewrite subst_gencoh; reflexivity.
Qed.

Lemma equation_transport_substitution f variance side W X a b A B l r z w e :
  sub f (lift_transport_arrow_equation variance side W X a b A B l r z w e) =
  lift_transport_arrow_equation variance side (sub f W) (sub f X) (sub f a) (sub f b) (sub f A) (sub f B)
    (sub f l) (sub f r) (sub f z) (sub f w) (sub f e).
Proof.
  unfold lift_transport_arrow_equation, DirectedEndpointTransportLaws.directed_endpoint_transport_congruence.
  rewrite subst_gencoh. cbn [sub_args map]. rewrite !subst_reflT, !subst_eqm. reflexivity.
Qed.

Lemma composite_transport_substitution f variance side W E a b c A B C l r last m k :
  sub f (ChiRestrictionEquation.chi_transport_composite variance side W E a b c A B C l r last m k) =
  ChiRestrictionEquation.chi_transport_composite variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f c)
    (sub f A) (sub f B) (sub f C) (sub f l) (sub f r) (sub f last) (sub f m) (sub f k).
Proof. unfold ChiRestrictionEquation.chi_transport_composite. now rewrite subst_gencoh. Qed.

Lemma compose_comparison_substitution f variance side W E a b c m m' k e :
  sub f (ChiRestrictionEquation.chi_compose_comparison variance side W E a b c m m' k e) =
  ChiRestrictionEquation.chi_compose_comparison variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f c)
    (sub f m) (sub f m') (sub f k) (sub f e).
Proof. unfold ChiRestrictionEquation.chi_compose_comparison. now rewrite subst_gencoh. Qed.

Lemma arrow_reverse_substitution f variance side W E a b z w h :
  sub f (directed_arrow_equality_reverse variance side W E a b z w h) =
  directed_arrow_equality_reverse variance side (sub f W) (sub f E) (sub f a) (sub f b) (sub f z) (sub f w) (sub f h).
Proof.
  unfold directed_arrow_equality_reverse, LaxCommaProjectionTransport.chain.
  rewrite subst_gencoh. cbn [sub_args map]. rewrite subst_reflT, FibrationUnaryWhiskering.whisker_type_substitution.
  reflexivity.
Qed.

Lemma arrow_chain_substitution f variance side W E a b z w u h k :
  sub f (directed_arrow_equality_chain variance side W E a b z w u h k) =
  directed_arrow_equality_chain variance side (sub f W) (sub f E) (sub f a) (sub f b)
    (sub f z) (sub f w) (sub f u) (sub f h) (sub f k).
Proof.
  unfold directed_arrow_equality_chain. unfold LaxCommaProjectionTransport.chain at 1 2.
  rewrite subst_gencoh. cbn [sub_args map]. now rewrite arrow_reverse_substitution.
Qed.

Local Lemma prefix_transport_substitution f variance side W E X p a b A B l r old new h :
  sub f (ChiRestrictionEquation.prefix_comparison variance side W E X p a b A B l r old new h) =
  ChiRestrictionEquation.prefix_comparison variance side (sub f W) (sub f E) (sub f X) (sub f p)
    (sub f a) (sub f b) (sub f A) (sub f B) (sub f l) (sub f r) (sub f old) (sub f new) (sub f h).
Proof.
  unfold ChiRestrictionEquation.prefix_comparison, LaxCommaProjectionTransport.chain.
  rewrite subst_gencoh. cbn [sub_args map]. rewrite moved_arrow_post_substitution.
  unfold post_lift_arrow_equation. rewrite subst_gencoh. cbn [sub_args map].
  unfold ChiRestrictionEquation.post_arrow, ChiRestrictionEquation.new_base, ChiRestrictionEquation.moved_base,
    ChiRestrictionEquation.moved_arrow, ChiRestrictionEquation.old_base, ChiRestrictionEquation.on,
    ChiRestrictionEquation.l', ChiRestrictionEquation.r', ChiRestrictionEquation.image_path.
  now rewrite !post_sub, !move_arrow_substitution, !path_sub, !post_sub, !subst_thenm.
Qed.

Lemma move_cone_equation_substitution f variance side W E X p a b c A B C l r last old new h m k e :
  sub f (move_cone_equation variance side W E X p a b c A B C l r last old new h m k e) =
  move_cone_equation variance side (sub f W) (sub f E) (sub f X) (sub f p) (sub f a) (sub f b) (sub f c)
    (sub f A) (sub f B) (sub f C) (sub f l) (sub f r) (sub f last) (sub f old) (sub f new)
    (sub f h) (sub f m) (sub f k) (sub f e).
Proof.
  unfold move_cone_equation. cbv zeta.
  rewrite subst_glue, <- view_substitution, FibrationUnaryWhiskering.whisker_type_substitution. cbn [sub_args map].
  rewrite moved_arrow_post_substitution, equation_transport_substitution, composite_transport_substitution,
    compose_comparison_substitution, prefix_transport_substitution.
  unfold ChiRestrictionEquation.post_arrow, ChiRestrictionEquation.seq_base, ChiRestrictionEquation.moved_base,
    ChiRestrictionEquation.new_base, ChiRestrictionEquation.old_base, ChiRestrictionEquation.on,
    ChiRestrictionEquation.l', ChiRestrictionEquation.r', ChiRestrictionEquation.last', ChiRestrictionEquation.image_path.
  rewrite !post_sub, !seq_sub, !move_arrow_substitution, !post_sub, !seq_sub, !path_sub, !post_sub, !subst_thenm.
  reflexivity.
Qed.

Lemma cone_comparison_substitution f variance side E X p T u u' a V h W t z m k r :
  sub f (cone_comparison variance side E X p T u u' a V h W t z m k r) =
  cone_comparison variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f u') (sub f a)
    (sub f V) (sub f h) (sub f W) (sub f t) (sub f z) (sub f m) (sub f k) (sub f r).
Proof.
  unfold cone_comparison. rewrite move_cone_equation_substitution.
  unfold ChiRestrictionEquation.source, ChiRestrictionEquation.target, ChiRestrictionEquation.restrict,
    ChiRestrictionEquation.tt_, ChiRestrictionEquation.old_arrow, ChiRestrictionEquation.new_arrow,
    ChiRestrictionEquation.pre_cell, ChiRestrictionEquation.arrow, ChiRestrictionEquation.reassociate,
    ChiRestrictionEquation.chi_precompose_comparison.
  rewrite !UnaryWhiskeringEquations.pre_lift_cell_substitution, subst_gencoh, !subst_thenm,
    !SelfPullDataSubstitution.subst_assoc3, subst_reflT. reflexivity.
Qed.

Lemma restrict_k_substitution f variance side E X p T u V h W t z k :
  sub f (restrict_k variance side E X p T u V h W t z k) =
  restrict_k variance side (sub f E) (sub f X) (sub f p) (sub f T) (sub f u) (sub f V) (sub f h)
    (sub f W) (sub f t) (sub f z) (sub f k).
Proof.
  unfold restrict_k, ChiRestrictionEquation.source, ChiRestrictionEquation.target,
    ChiRestrictionEquation.posted_reassociate, ChiRestrictionEquation.reassociate, ChiRestrictionEquation.final_path,
    ChiRestrictionEquation.post_path, ChiRestrictionEquation.projected,
    ChiRestrictionEquation.restrict, ChiRestrictionEquation.tt_, PullbackLiftTotalArrow.move_lift_leg.
  destruct variance; rewrite move_unary_arrow_substitution, !PullbackConeBaseNaturality.unary_post_path_substitution,
    !subst_thenm, subst_assoc3, subst_reflT; reflexivity.
Qed.
