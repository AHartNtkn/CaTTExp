(* Scope of the inputs supplied to a rule premise. *)
From CaTTExp.Kernel Require Import Rules Scope.

Definition natural_data_scope n D : Prop :=
  match D with
  | no_families => True
  | displayed_families sources _ F G =>
      scoped_args n sources /\ scoped_motive_value n F /\ scoped_motive_value n G
  end.

Definition premise_scope (J : judgment) : Prop := match J with
  | j_ctx Γ => scoped_ctx 0 Γ
  | j_ty Γ A => scoped_ctx 0 Γ /\ scoped_ty (length Γ) A
  | j_tm Γ t _ => scoped_tm (length Γ) t
  | j_args Γ s _ => scoped_args (length Γ) s
  | j_sub Γ s Δ => scoped_ctx 0 Δ /\ scoped_args (length Γ) s
  | j_natural Γ _ _ D => natural_data_scope (length Γ) D
  | j_side _ => True
  end.

(* Scope of the term's result type in addition to the data supplied to the rule. *)
Definition full_premise_scope (J : judgment) : Prop :=
  premise_scope J /\ match J with
  | j_tm Γ _ A => scoped_ty (length Γ) A
  | _ => True
  end.
