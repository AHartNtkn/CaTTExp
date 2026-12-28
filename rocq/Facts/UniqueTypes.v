(* A term has at most one type, since the table gives the type of each term *)
From CaTTExp.Kernel Require Import Rules.
Theorem unique_types Σ Γ t A B : derivable Σ (j_tm Γ t A) -> derivable Σ (j_tm Γ t B) -> A = B.
Proof. intros HA HB. inversion HA as [? ? R]; inversion HB as [? ? R']; subst. inversion R; inversion R'; subst. congruence. Qed.
