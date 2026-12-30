(* Substitution in the source, target and inclusion in the fill premise. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation CubesFormation ImageOperationSubstitution
  LiftsFormation MerelyImageFormation NamedTermSubstitution PasteSubstitution PlacesAmbientComma
  PlacesAmbientSyntax SourceSubstitution SphereOverFormation StructurePairSubstitution.
Import ListNotations.

(* Ambient substitution for the cube object and its induced map. *)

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

(* Ambient substitution through the map carrying constant spheres. *)

Local Lemma gap_times_generator_substitution f G H i :
  sub f (gen (times_sg G H) i) = gen (times_sg (sub f G) (sub f H)) i.
Proof.
  change (gen (sub_sg f (times_sg G H)) i = gen (times_sg (sub f G) (sub f H)) i).
  now rewrite times_signature_substitution.
Qed.

Local Lemma natural_number_substitution f : sub f N_ = N_.
Proof. reflexivity. Qed.

Local Lemma comp3_substitution f W X Y Z a b c :
  sub f (comp3 W X Y Z a b c) =
  comp3 (sub f W) (sub f X) (sub f Y) (sub f Z) (sub f a) (sub f b) (sub f c).
Proof. unfold comp3. now rewrite !subst_thenm. Qed.

Local Lemma assoc_substitution f W X Y Z a b c :
  sub f (assoc W X Y Z a b c) =
  assoc (sub f W) (sub f X) (sub f Y) (sub f Z) (sub f a) (sub f b) (sub f c).
Proof. unfold assoc. now rewrite subst_gencoh. Qed.

Local Lemma gap_glue_substitution f W H t u c :
  sub f (glue (H1 W H) [t;u] [(0,1,c)] 1 0) =
  glue (H1 (sub f W) (sub f H)) [sub f t;sub f u] [(0,1,sub f c)] 1 0.
Proof. reflexivity. Qed.

Theorem gap_map_substitution f G H g :
  sub f (gap_map G H g) = gap_map (sub f G) (sub f H) (sub f g).
Proof.
  unfold gap_map at 1.
  set (P := times_sg G N_).
  set (W := gen P 0). set (x := gen P 1). set (j := gen P 2).
  set (R := S_over W j). set (S := gen R 0). set (q := gen R 2).
  change (lft (sub_sg f (Lifts_sg G H g))
    [sub f (glue (H1 S H) [thenm S W H q (thenm W G H x g);comp3 S W G H q x g]
       [(0,1,assoc S W G H q x g)] 1 0);
     sub f (thenm S W G q x); sub f j; sub f (thenm W G H x g); sub f W] 0 =
     gap_map (sub f G) (sub f H) (sub f g)).
  rewrite lifts_signature_substitution, gap_glue_substitution, comp3_substitution, assoc_substitution, !subst_thenm.
  unfold S, q, R. rewrite !S_over_generator_substitution.
  unfold j, x, W, P. now rewrite !gap_times_generator_substitution, natural_number_substitution.
Qed.

(* Ambient substitution in the objects and map of the fill premise. *)

Definition fill_source X Y a := fst (fst (fill_premise X Y a)).
Definition fill_target X Y a := snd (fst (fill_premise X Y a)).
Definition fill_inclusion X Y a := snd (fill_premise X Y a).

Definition fill_inverse_object X Y a := Inv1 (fill_source X Y a) (fill_target X Y a).
Definition fill_inverse_comparison X Y a c :=
  Inv2 (fill_source X Y a) (fill_target X Y a) (fill_inclusion X Y a) c.

Local Lemma fill_natural_number_substitution f : sub f N_ = N_.
Proof. reflexivity. Qed.

Local Lemma fill_source_substitution f X Y a :
  sub f (fill_source X Y a) = fill_source (sub f X) (sub f Y) (sub f a).
Proof.
  unfold fill_source, fill_premise. cbn [fst].
  now rewrite im_generator_substitution, times_substitution, fill_natural_number_substitution,
    lifts_object_substitution, gap_map_substitution, !Cube_substitution, !Cube_map_substitution.
Qed.

Local Lemma fill_target_substitution f X Y a :
  sub f (fill_target X Y a) = fill_target (sub f X) (sub f Y) (sub f a).
Proof.
  unfold fill_target, fill_premise. cbn [fst snd].
  now rewrite lifts_object_substitution, !Cube_substitution, Cube_map_substitution.
Qed.

Local Lemma fill_inclusion_substitution f X Y a :
  sub f (fill_inclusion X Y a) = fill_inclusion (sub f X) (sub f Y) (sub f a).
Proof.
  unfold fill_inclusion, fill_premise. cbn [snd].
  now rewrite im_generator_substitution, times_substitution, fill_natural_number_substitution,
    lifts_object_substitution, gap_map_substitution, !Cube_substitution, !Cube_map_substitution.
Qed.

Lemma fill_inverse_object_substitution f X Y a :
  sub_ty f (fill_inverse_object X Y a) =
  fill_inverse_object (sub f X) (sub f Y) (sub f a).
Proof.
  unfold fill_inverse_object.
  now rewrite inv1_substitution, fill_source_substitution, fill_target_substitution.
Qed.

Lemma fill_inverse_comparison_substitution f X Y a c :
  sub_ty f (fill_inverse_comparison X Y a c) =
  fill_inverse_comparison (sub f X) (sub f Y) (sub f a) (sub f c).
Proof.
  unfold fill_inverse_comparison.
  now rewrite inv2_substitution, fill_source_substitution, fill_target_substitution, fill_inclusion_substitution.
Qed.
