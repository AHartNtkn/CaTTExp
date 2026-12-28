From CaTTExp.Checker Require Import Decide.

Lemma mem_true_iff x xs : mem x xs = true <-> In x xs.
Proof.
  unfold mem. rewrite existsb_exists.
  split.
  - intros (y & occurs & same). apply Nat.eqb_eq in same. now subst y.
  - intros occurs. exists x. split; [exact occurs | apply Nat.eqb_refl].
Qed.
