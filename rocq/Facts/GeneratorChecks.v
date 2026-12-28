(* Equality and permutation tests on generator lists. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import Equality.
Import ListNotations.

Lemma eqg_eq G H : eqg G H = true <-> G = H.
Proof.
  revert G H. fix compare 1. intros [X|c Gs] [Y|d Hs];
    cbn [eqg]; try (split; discriminate).
  - rewrite Nat.eqb_eq. split; congruence.
  - destruct (c =? d) eqn:same.
    + apply Nat.eqb_eq in same. subst d.
      assert (children : forall Hs, leqb eqg Gs Hs = true <-> Gs = Hs).
      { induction Gs as [|G Gs IH]; intros [|H Hs']; cbn [leqb];
          try solve [split; discriminate | split; reflexivity].
        rewrite andb_true_iff, (compare G H), IH. split.
        - intros [-> ->]. reflexivity.
        - now injection 1. }
      rewrite children. split; congruence.
    + apply Nat.eqb_neq in same. split; congruence.
Qed.

Lemma remove1_sound G xs ys :
  remove1 G xs = Some ys -> Permutation xs (G :: ys).
Proof.
  revert ys. induction xs as [|H xs IH]; intros ys; cbn [remove1]; [discriminate|].
  destruct (eqg G H) eqn:same.
  - apply eqg_eq in same. intro checked. injection checked as <-. now subst H.
  - destruct (remove1 G xs) as [rest|] eqn:removed; [|discriminate].
    intro checked. injection checked as <-.
    transitivity (H :: G :: rest).
    + constructor. now apply IH.
    + apply perm_swap.
Qed.

Lemma remove1_complete G xs :
  In G xs -> exists ys, remove1 G xs = Some ys.
Proof.
  induction xs as [|H xs IH]; [contradiction|].
  cbn [remove1]. destruct (eqg G H) eqn:same.
  - intros _. now exists xs.
  - intros [->|occurs].
    + assert (eqg G G = true) by (apply eqg_eq; reflexivity). congruence.
    + destruct (IH occurs) as [ys removed]. rewrite removed. now exists (H :: ys).
Qed.

Lemma perm_sound xs ys : perm xs ys = true -> Permutation xs ys.
Proof.
  revert ys. induction xs as [|G xs IH]; intros ys; cbn [perm].
  - destruct ys; [intros _; constructor|discriminate].
  - destruct (remove1 G ys) as [rest|] eqn:removed; [|discriminate].
    intro checked. transitivity (G :: rest).
    + constructor. now apply IH.
    + symmetry. now apply remove1_sound.
Qed.

Lemma perm_complete xs ys : Permutation xs ys -> perm xs ys = true.
Proof.
  revert ys. induction xs as [|G xs IH]; intros ys same; cbn [perm].
  - now apply Permutation_nil in same; subst ys.
  - assert (occurs : In G ys) by (eapply Permutation_in; [exact same|now left]).
    destruct (remove1_complete G ys occurs) as [rest removed].
    rewrite removed. apply IH, Permutation_cons_inv with G.
    transitivity ys; [exact same|now apply remove1_sound].
Qed.
