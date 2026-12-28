(* Scope of the inputs supplied to a rule premise. *)
From CaTTExp.Kernel Require Import Rules Scope.

Definition premise_scope (J : judgment) : Prop := match J with
  | j_ctx Γ => scoped_ctx 0 Γ
  | j_ty Γ A => scoped_ctx 0 Γ /\ scoped_ty (length Γ) A
  | j_tm Γ t _ => scoped_tm (length Γ) t
  | j_args Γ s _ => scoped_args (length Γ) s
  | j_sub Γ s Δ => scoped_ctx 0 Δ /\ scoped_args (length Γ) s
  | j_side _ | j_natural _ _ _ => True
  end.

(* Scope of the term's result type in addition to the data supplied to the rule. *)
Definition full_premise_scope (J : judgment) : Prop :=
  premise_scope J /\ match J with
  | j_tm Γ _ A => scoped_ty (length Γ) A
  | _ => True
  end.
