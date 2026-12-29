(* Ambient substitution for the cube object and its induced map. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CubesFormation ImageOperationSubstitution PasteSubstitution
  PlacesAmbientComma PlacesAmbientSyntax SourceSubstitution.
Import ListNotations.

Lemma cubes_sg_substitution f X :
  sub_sg f (cubes_sg X) = cubes_sg (sub f X).
Proof.
  rewrite !cubes_signature_shape.
  change (Sg Last
    [field (maps [gen (sub_sg (up_sub 2 f)
      (comma_ob_sg false 1 (gen Q_sg 0) (var 1) N_ (gen Q_sg 1) (var 0))) 0]
      (sub (up_sub 2 f) (wk 2 X))) [Some 2];
     field (maps [var 0] (sub (up_sub 1 f) N_)) [Some 1]; carrier] =
    Sg Last [field (maps [gen (comma_ob_sg false 1 (gen Q_sg 0) (var 1) N_ (gen Q_sg 1) (var 0)) 0]
      (wk 2 (sub f X))) [Some 2]; field (maps [var 0] N_) [Some 1]; carrier]).
  destruct (cube_constants_substitution (up_sub 2 f)) as (numbers & tower & projection).
  rewrite comma_ob_sg_ambient_substitution, sub_wk_ambient, numbers, tower, projection.
  now rewrite (Logic.proj1 (cube_constants_substitution (up_sub 1 f))).
Qed.

Lemma cubes_generator_substitution f X i :
  sub f (gen (cubes_sg X) i) = gen (cubes_sg (sub f X)) i.
Proof.
  change (gen (sub_sg f (cubes_sg X)) i = gen (cubes_sg (sub f X)) i).
  now rewrite cubes_sg_substitution.
Qed.

Lemma Cube_substitution f X : sub f (Cube X) = Cube (sub f X).
Proof. unfold Cube. now rewrite core_ambient_substitution, cubes_generator_substitution. Qed.

Local Lemma cube_comma_object_substitution f W j :
  sub f (gen (comma_ob_sg false 1 (gen Q_sg 0) W N_ (gen Q_sg 1) j) 0) =
  gen (comma_ob_sg false 1 (gen Q_sg 0) (sub f W) N_ (gen Q_sg 1) (sub f j)) 0.
Proof.
  change (gen (sub_sg f (comma_ob_sg false 1 (gen Q_sg 0) W N_ (gen Q_sg 1) j)) 0 =
    gen (comma_ob_sg false 1 (gen Q_sg 0) (sub f W) N_ (gen Q_sg 1) (sub f j)) 0).
  destruct (cube_constants_substitution f) as (numbers & tower & projection).
  now rewrite comma_ob_sg_ambient_substitution, numbers, tower, projection.
Qed.

Lemma Cube_map_substitution f X Y p :
  sub f (Cube_map X Y p) = Cube_map (sub f X) (sub f Y) (sub f p).
Proof.
  unfold Cube_map at 1. cbn zeta. rewrite core_map_substitution.
  set (P := cubes_sg X).
  set (W := gen P 0). set (j := gen P 1).
  set (QW := gen (comma_ob_sg false 1 (gen Q_sg 0) W N_ (gen Q_sg 1) j) 0).
  change (core_map (sub f W) (sub f (gen (cubes_sg Y) 0))
    (lft (sub_sg f (cubes_sg Y)) [sub f (thenm QW X Y (gen P 2) p); sub f j; sub f W] 0) =
    Cube_map (sub f X) (sub f Y) (sub f p)).
  rewrite cubes_sg_substitution, subst_thenm.
  unfold QW, W, j, P. rewrite cube_comma_object_substitution, !cubes_generator_substitution.
  reflexivity.
Qed.
