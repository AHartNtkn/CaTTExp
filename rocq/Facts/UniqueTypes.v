(* A term has at most one type, since the table gives the type of each term *)
From CaTTExp.Kernel Require Import Rules.
Theorem unique_types Σ Γ t A B : derivable Σ (j_tm Γ t A) -> derivable Σ (j_tm Γ t B) -> A = B.
Proof.
  intros left right.
  apply term_derivation_iff in left as (ps & left_row & _).
  apply term_derivation_iff in right as (qs & right_row & _).
  now rewrite left_row in right_row; injection right_row.
Qed.
