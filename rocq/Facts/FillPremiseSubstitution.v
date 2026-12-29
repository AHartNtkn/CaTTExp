(* Ambient substitution in the objects and map of the fill premise. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation CubeOperationSubstitution GapMapSubstitution LiftsFormation
  MerelyImageFormation StructurePairSubstitution.
Import ListNotations.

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
