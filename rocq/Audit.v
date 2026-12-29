(* Compiled by make audit. Each term must have the corresponding statement
   as its type, and the current statements must have no global assumptions. *)
From CaTTExp Require Import Statements.
From CaTTExp.Facts Require Import CompleteRenaming CompleteSubstitution FiniteSubstitution UniqueTypes.

Definition proof_Thm1 : Statements.Thm1 := CompleteRenaming.renaming_and_weakening.
Print Assumptions proof_Thm1.

Definition proof_Thm2 : Statements.Thm2 := FiniteSubstitution.finite_substitution_laws.
Print Assumptions proof_Thm2.

Definition proof_Thm3 : Statements.Thm3 := CompleteSubstitution.complete_substitution.
Print Assumptions proof_Thm3.

Definition proof_Thm5 : Statements.Thm5 := UniqueTypes.unique_types.
Print Assumptions proof_Thm5.
