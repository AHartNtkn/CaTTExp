(* The map of the derived (universal) at ≡, [can] of Core/Desc.v, is a map from the object glued
   from the restrictions of a family to the family. A file of its own because the check is slow. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.FibData Core.Desc Core.DescExamples.
Import ListNotations.
Local Notation v := (@var name).
Definition U_ : Ctx name := extend (fib_ctx n_st n_cell (base (K := name)) (push n_st (v 0) (v 1) (v 2) (v 3) (v 4))) star.
Example can_ok : ck U_ (can n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (hom (can_from n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 5)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
