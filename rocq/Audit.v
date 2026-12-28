(* Compiled by make audit. Each term must have the corresponding statement
   as its type, and the current statements must have no global assumptions. *)
From CaTTExp Require Import Statements.
From CaTTExp.Facts Require Import UniqueTypes.

Definition proof_Thm5 : Statements.Thm5 := UniqueTypes.unique_types.
Print Assumptions proof_Thm5.
