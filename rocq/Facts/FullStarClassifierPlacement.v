(* Ordinary placement of the arrow classifier over ⋆ (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import PlacesAmbientComma PlacesAmbientPlacement SideChecks.
Import ListNotations.

Local Definition classifier_template v s :=
  full_star_arrows (var fib_size) (Fam v s (vs 0 fib_size)).

Local Lemma classifier_template_placed v s :
  first_or_last (classifier_template v s).
Proof.
  destruct v, s; apply (first_or_last_b_sound 18); vm_compute; reflexivity.
Qed.

Theorem full_star_classifier_placed X v s G :
  length G = fib_size -> first_or_last (full_star_arrows X (Fam v s G)).
Proof.
  intros width.
  pose proof (first_or_last_ambient_substitution (at_ (G ++ [X])) _
    (classifier_template_placed v s)) as placed_.
  unfold classifier_template, full_star_arrows in placed_ |- *.
  rewrite star_comma_sg_ambient_substitution in placed_.
  do 8 (destruct G as [| ? G]; [discriminate width|]).
  destruct G; [exact placed_|discriminate width].
Qed.
