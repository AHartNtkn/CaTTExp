(* Statements in notes/conjectures/outbox/complete-rocq-formalization.md.
   This file currently records the uniqueness of types from Part B. *)
From CaTTExp.Kernel Require Import Rules.

(* Thm 5. Uniqueness of types, for any table of opaque definitions. *)
Definition Thm5 : Prop :=
  forall Σ Γ t A B,
    derivable Σ (j_tm Γ t A) ->
    derivable Σ (j_tm Γ t B) ->
    A = B.
