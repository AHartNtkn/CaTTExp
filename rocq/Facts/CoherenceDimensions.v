(* Substitution preserves the number of levels in a cell type. *)
From CaTTExp.Kernel Require Import Coherence.

Fixpoint sub_levels s A : levels (sub_ty s A) = levels A :=
  match A return levels (sub_ty s A) = levels A with
  | star => eq_refl
  | maps _ _ => eq_refl
  | cell _ _ B _ _ => f_equal S (sub_levels s B)
  end.
