(* (nat) at a signature whose first family comes after an entry f : Core(Z) → V, for a carrier Z. The source Core(Z) is read by the
   rows over ⋆ and not by the kernel's (nat), and the type of the component at f uses (nat) over the entries before it, where there is
   no family. Until 2026-12-28 [star_any] asked for a carrier over ⋆. So the row (nat) was there at the whole signature, but
   the context of a generic morphism was not well formed, and the row could not be used (S151). A first signature is not affected:
   [star_signature] does not accept such an entry. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.StructuresExamples Design.OverSort Design.Remembering.
Import ListNotations.
Local Notation v := (@var name).
(* V; Z : ⋆, f : Core(Z) → V, X over ⋆ *)
Definition core_first : Ctx name :=
  fib_ctx n_st n_cell (fold_left (@extend name) [star; star; arr star (core_of (v 1)) (v 0); star] empty) (v 3).
Example core_first_read : star_any 1 core_first && star_any 1 (Brep.take 2 core_first) && negb (star_signature 1 core_first) = true. Proof. vm_compute. reflexivity. Qed.
Example kernel_refuses : any_signature n_st Kernel.bare_same Kernel.multimap 1 (Brep.take 3 core_first) = false. Proof. vm_compute. reflexivity. Qed.
(* Γ, σ, τ, h is well formed, and (σ, 1_σ) is a point of it, so (nat) and (nat-β) are well typed at every C (Design/OverSortEveryType.v) *)
Example core_first_ready : remembers star_table [is_ctx core_first; is_ctx (ncx_x 1 core_first); is_sub core_first (one_sub_x 1 core_first) (ncx_x 1 core_first)] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
