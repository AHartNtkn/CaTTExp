(* Ambient substitution through the map carrying constant spheres. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation LiftsFormation NamedTermSubstitution PasteSubstitution SphereOverFormation.
Import ListNotations.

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
