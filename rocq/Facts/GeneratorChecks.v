(* Parsing variable lists and checking equality and permutation of generators. *)
From CaTTExp.Kernel Require Import VariableNames.
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import Equality.
Import ListNotations.

Lemma names_sound Xs ns : VariableNames.names Xs = Some ns -> Xs = map var ns.
Proof.
  revert ns. induction Xs as [|X Xs IH]; intros ns; cbn [VariableNames.names].
  - intros [= <-]. reflexivity.
  - destruct X as [x| | | | | | | | |]; try discriminate.
    destruct (VariableNames.names Xs) as [ys|]; [|discriminate].
    intros [= <-]. cbn [map]. now rewrite (IH ys eq_refl).
Qed.

Lemma all_to_b_sound A : all_to_b A = true -> all_to A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [all_to_b all_to].
  - discriminate.
  - exact (fun _ => I).
  - rewrite andb_true_iff, eqk_eq. intros [kind body]. split; [exact kind|now apply IH].
Qed.

Lemma names_vars Xs : VariableNames.names (map var Xs) = Some Xs.
Proof.
  induction Xs as [|X Xs IH]; [reflexivity|].
  cbn [map VariableNames.names]. now rewrite IH.
Qed.

Lemma all_to_check A : all_to A -> all_to_b A = true.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [all_to all_to_b]; auto.
  intros [-> directed]. now apply IH.
Qed.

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

Definition gcell_eq_dec (G H : gcell) : {G = H} + {G <> H}.
Proof.
  destruct (eqg G H) eqn:compared.
  - left. now apply eqg_eq.
  - right. intros same. apply eqg_eq in same. congruence.
Defined.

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

Lemma stands_b_reflect D g o G : stands_b D g o G = true <-> stands D g o G.
Proof.
  revert G o. fix generator 1. intros [X|c Gs] o; cbn [stands_b stands].
  - split; [intros _; exact I|reflexivity].
  - rewrite andb_true_iff, orb_true_iff, !Nat.eqb_eq.
    split.
    + intros [gap checked]. split; [exact gap|].
      clear gap. revert o checked.
      induction Gs as [|G Gs IH]; intros o; cbn beta iota zeta.
      * intros _. exact I.
      * rewrite andb_true_iff. intros [this tail]. split.
        -- now apply (generator G o).
        -- now apply IH.
    + intros [gap checked]. split; [exact gap|].
      clear gap. revert o checked.
      induction Gs as [|G Gs IH]; intros o; cbn beta iota zeta.
      * reflexivity.
      * intros [this tail]. apply andb_true_iff. split.
        -- now apply (generator G o).
        -- now apply IH.
Qed.
