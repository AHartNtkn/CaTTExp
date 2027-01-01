(* Literal substitution for the assembled unary comparison tower. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields DiagonalComparedPairOpen PullbackFormation RelativeOnePairSubstitution
  RelativeProjectedOpenSpine RelativeProjectedPostedSubstitution RelativeProjectedSquareLevel RelativeProjectedTowerInduction
  RelativeProjectedTowerSubstitution RelativeProjectedTowerSyntax RelativeZeroInnerTransport SourceSubstitution.
Import ListNotations.

Lemma relative_projected_square_level_substitution rho W X B p a b h k e r :
  relative_projected_level_substitution (relative_projected_square_level W X B p a b h k e r) rho =
  relative_projected_square_level (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho e) (sub rho r).
Proof.
  set (src := relative_projected_square_level W X B p a b h k e r).
  set (dst := relative_projected_square_level (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho e) (sub rho r)).
  destruct (relative_projected_square_open_shape W X B p a b h k e r) as [src_H src_b].
  destruct (relative_projected_square_open_shape (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho e) (sub rho r)) as [dst_H dst_b].
  change (relative_projected_level_substitution src rho = dst).
  fold src in src_H,src_b. fold dst in dst_H,dst_b.
  apply (relative_projected_level_ext (sub rho W) (sub rho X)).
  - reflexivity.
  - pose proof (relative_open_hom_substitution rho W X src) as same.
    unfold RelativeProjectedTowerSubstitution.Hchanged, RelativeProjectedTowerSubstitution.changed,
      RelativeProjectedTowerSubstitution.Hopen in same.
    rewrite <- same,src_H,dst_H.
    unfold DiagonalComparedPairOpen.H.
    now rewrite diagonal_compared_seeded_hom_substitution, !sub_wk_ambient.
  - change (sub (up_sub 1 rho) (relative_open_base src) = relative_open_base dst).
    rewrite src_b,dst_b. unfold DiagonalComparedPairOpen.base.
    now rewrite diagonal_compared_seeded_base_substitution, !sub_wk_ambient.
  - unfold src,dst,relative_projected_level_substitution,relative_projected_square_level.
    cbn [relative_posted_first]. unfold RelativeProjectedSquareLevel.native_pair.
    pose proof (relative_one_posted_square_fields_substitution (up_sub 1 rho)
      (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e) (wk 1 r)) as pair.
    rewrite !sub_wk_ambient in pair. exact (f_equal fst pair).
  - unfold src,dst,relative_projected_level_substitution,relative_projected_square_level.
    cbn [relative_posted_over]. unfold RelativeProjectedSquareLevel.native_pair.
    pose proof (relative_one_posted_square_fields_substitution (up_sub 1 rho)
      (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e) (wk 1 r)) as pair.
    rewrite !sub_wk_ambient in pair. exact (f_equal snd pair).
Qed.

Theorem relative_projected_diagonal_tower_substitution rho W X B p spine :
  relative_projected_level_substitution (relative_projected_diagonal_tower W X B p spine) rho =
  relative_projected_diagonal_tower (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (relative_spine_substitution rho spine).
Proof.
  induction spine as [a b h k|spine IH x y].
  - unfold relative_projected_diagonal_tower.
    cbn [relative_projected_tower relative_spine_substitution].
    unfold RelativeProjectedTowerInduction.square.
    rewrite relative_projected_square_level_substitution.
    pose proof (carrier_fields_base_substitution rho W X B p a) as seed.
    pose proof (f_equal fst seed) as first.
    pose proof (f_equal snd seed) as over.
    cbn [fst snd] in first,over.
    now rewrite first,over.
  - set (prev := relative_projected_diagonal_tower W X B p spine).
    assert (based : base_of (relative_raw_hom prev) <> None)
      by (unfold prev; rewrite relative_projected_diagonal_tower_raw; discriminate).
    assert (positive : faces (relative_raw_hom prev) <> []).
    { unfold prev. rewrite relative_projected_diagonal_tower_raw.
      destruct spine; [discriminate|]. cbn [faces relative_spine_faces].
      intro empty. apply app_eq_nil in empty. destruct empty as [_ impossible]. discriminate. }
    change (relative_projected_level_substitution
      (relative_projected_successor_level W X B p (pull X X B p p) (diagonal X B p) x y prev) rho =
      relative_projected_successor_level (sub rho W) (sub rho X) (sub rho B) (sub rho p)
        (pull (sub rho X) (sub rho X) (sub rho B) (sub rho p) (sub rho p)) (diagonal (sub rho X) (sub rho B) (sub rho p))
        (sub rho x) (sub rho y)
        (relative_projected_diagonal_tower (sub rho W) (sub rho X) (sub rho B) (sub rho p)
          (relative_spine_substitution rho spine))).
    rewrite relative_projected_successor_level_substitution by assumption.
    fold prev in IH. now rewrite pull_substitution,diagonal_substitution,IH.
Qed.
