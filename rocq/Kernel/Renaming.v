(* The renamings in Thm 1 act on variables in the ambient context. *)
From CaTTExp.Kernel Require Export Rules.

Definition ren_args (ρ : nat -> nat) (s : list tm) : list tm := map (ren ρ) s.

(* Entries bind the variables to their left. Only the ambient variables of the
   prefix are renamed. *)
Definition ren_prefix (ρ : nat -> nat) (E : list ty) : list ty :=
  sub_ctx (fun i => var (ρ i)) E.

(* Both contexts are formed. A renaming preserves the type of each variable
   as viewed from its full context. *)
Definition typed_renaming Σ Γ Δ (ρ : nat -> nat) : Prop :=
  derivable Σ (j_ctx Γ) /\ derivable Σ (j_ctx Δ) /\
  forall i A, nth_error Γ i = Some A ->
    exists B, nth_error Δ (ρ i) = Some B /\
      ren_ty ρ (wk_ty (S i) A) = wk_ty (S (ρ i)) B.
