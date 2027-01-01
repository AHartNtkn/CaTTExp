(* Substitution of the original-base comparison of two posted squares. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedCubes DiagonalComparedFields
  PostUnaryEqComparison ProductProjectionTyping PullbackFormation RelativeOnePairSubstitution
  RelativeTruncationComparisonStep RelativeZeroInnerTransport.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Seeded.
Context (rho : nat -> tm) (W X B p a b h k m n cube e0 r0 : tm).
Local Abbreviation W' := (sub rho W).
Local Abbreviation X' := (sub rho X).
Local Abbreviation B' := (sub rho B).
Local Abbreviation p' := (sub rho p).
Local Abbreviation a' := (sub rho a).
Local Abbreviation b' := (sub rho b).
Local Abbreviation h' := (sub rho h).
Local Abbreviation k' := (sub rho k).
Local Abbreviation m' := (sub rho m).
Local Abbreviation n' := (sub rho n).
Local Abbreviation cube' := (sub rho cube).
Local Abbreviation e0' := (sub rho e0).
Local Abbreviation r0' := (sub rho r0).
Local Abbreviation moved := (DiagonalComparedCubes.transported W X B p a b h k m n cube e0 r0).
Local Abbreviation moved' := (DiagonalComparedCubes.transported W' X' B' p' a' b' h' k' m' n' cube' e0' r0').
Local Abbreviation final := (DiagonalComparedCubes.terminal W X B p a b h k n e0 r0).
Local Abbreviation final' := (DiagonalComparedCubes.terminal W' X' B' p' a' b' h' k' n' e0' r0').

Local Lemma image_action t :
  sub rho (DiagonalComparedCubes.image W X B p a b h k t) =
  DiagonalComparedCubes.image W' X' B' p' a' b' h' k' (sub rho t).
Proof.
  unfold DiagonalComparedCubes.image, DiagonalComparedCubes.D, DiagonalComparedCubes.d.
  change (sub rho (term ?c)) with (term (sub_cel rho c)).
  now rewrite post_unary_eq_comparison_substitution, pull_substitution, diagonal_substitution.
Qed.
Local Lemma final_action : (sub rho (fst final), sub rho (snd final)) = final'.
Proof.
  exact (relative_one_posted_square_fields_substitution rho W X B p a b h k n e0 r0).
Qed.
Local Lemma moved_action : (sub rho (fst moved), sub rho (snd moved)) = moved'.
Proof.
  unfold DiagonalComparedCubes.transported.
  rewrite relative_one_pair_transport_substitution, !image_action.
  pose proof (relative_one_posted_square_fields_substitution rho W X B p a b h k m e0 r0) as pair.
  cbv zeta in pair.
  pose proof (f_equal fst pair) as first.
  pose proof (f_equal snd pair) as second.
  cbn [fst snd] in first, second.
  unfold DiagonalComparedCubes.initial, DiagonalComparedCubes.at_image.
  now rewrite first, second.
Qed.

Lemma diagonal_compared_seeded_cube_hom_substitution :
  sub_hom rho (diagonal_compared_seeded_cube_hom W X B p a b h k m n cube e0 r0) =
  diagonal_compared_seeded_cube_hom W' X' B' p' a' b' h' k' m' n' cube' e0' r0'.
Proof.
  unfold diagonal_compared_seeded_cube_hom.
  pose proof (f_equal fst moved_action) as move_first.
  pose proof (f_equal fst final_action) as final_first.
  cbn [fst] in move_first, final_first.
  unfold DiagonalComparedCubes.boundary.
  now rewrite relative_comparison_hom_substitution, diagonal_compared_seeded_hom_substitution,
    image_action, move_first, final_first.
Qed.

Lemma diagonal_compared_seeded_cube_base_substitution :
  sub rho (diagonal_compared_seeded_cube_base W X B p a b h k m n cube e0 r0) =
  diagonal_compared_seeded_cube_base W' X' B' p' a' b' h' k' m' n' cube' e0' r0'.
Proof.
  unfold diagonal_compared_seeded_cube_base.
  pose proof (f_equal fst moved_action) as move_first.
  pose proof (f_equal snd moved_action) as move_second.
  pose proof (f_equal fst final_action) as final_first.
  pose proof (f_equal snd final_action) as final_second.
  cbn [fst snd] in move_first, move_second, final_first, final_second.
  unfold DiagonalComparedCubes.prescribed.
  rewrite (relative_comparison_base_substitution rho W X 1
    (faces (DiagonalComparedCubes.boundary W X B p a b h k n e0 r0))) by discriminate.
  change (Hom (Some ([W],X)) 1
    (faces (DiagonalComparedCubes.boundary W X B p a b h k n e0 r0))) with
    (DiagonalComparedCubes.boundary W X B p a b h k n e0 r0).
  unfold DiagonalComparedCubes.boundary.
  now rewrite diagonal_compared_seeded_hom_substitution, diagonal_compared_seeded_base_substitution,
    !image_action, move_first, move_second, final_first, final_second.
Qed.
End Seeded.

Lemma diagonal_compared_cube_hom_substitution rho W X B p a b h k m n cube :
  sub_hom rho (diagonal_compared_cube_hom W X B p a b h k m n cube) =
  diagonal_compared_cube_hom (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho m) (sub rho n) (sub rho cube).
Proof.
  unfold diagonal_compared_cube_hom.
  pose proof (carrier_fields_base_substitution rho W X B p a) as pair.
  cbv zeta in pair.
  pose proof (f_equal fst pair) as first.
  pose proof (f_equal snd pair) as second.
  cbn [fst snd] in first, second.
  now rewrite diagonal_compared_seeded_cube_hom_substitution, first, second.
Qed.

Lemma diagonal_compared_cube_base_substitution rho W X B p a b h k m n cube :
  sub rho (diagonal_compared_cube_base W X B p a b h k m n cube) =
  diagonal_compared_cube_base (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho k) (sub rho m) (sub rho n) (sub rho cube).
Proof.
  unfold diagonal_compared_cube_base.
  pose proof (carrier_fields_base_substitution rho W X B p a) as pair.
  cbv zeta in pair.
  pose proof (f_equal fst pair) as first.
  pose proof (f_equal snd pair) as second.
  cbn [fst snd] in first, second.
  now rewrite diagonal_compared_seeded_cube_base_substitution, first, second.
Qed.
