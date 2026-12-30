(* Substitution preserves the number of levels in a cell type. *)
From CaTTExp.Kernel Require Import Coherence.

Lemma sub_levels s A : levels (sub_ty s A) = levels A.
Proof. induction A; cbn [levels]; try reflexivity. exact (f_equal S IHA). Qed.
