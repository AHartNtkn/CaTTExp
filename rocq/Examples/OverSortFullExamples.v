(* Examples of Design/OverSortFull.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators.
From CaTTExp Require Core.TransportBaseChange Core.TransportOverBase Core.TransportCells.
Import ListNotations.
From CaTTExp Require Import Design.OverSortFull.
Local Notation v := (@var name).

(* 1. X ↓ X over X and El: 9 W, 10 11 a b : W → X, 12 13 the map a ; El → b ; El and its cell over X. Its third
   entry starts from the total object of a ; El, that is ⊤ ↓ W. The kernel's own test refuses such a source *)
Example hom_signature : ok_ctx_ hom_sig && last_signature 9 hom_sig && negb (signature n_st n_cell Kernel.bare_same Kernel.multimap false 9 hom_sig) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example hom_formed : ok_last s_form 9 9 (sig hom_sig) && forallb (fun i => ok_last s_gen i 9 (sig hom_sig)) [10; 11; 12; 13] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example hom_lift : ok_last s_lift 9 9 (sig hom_sig) && forallb (fun i => ok_last s_lift_cell i 9 (sig hom_sig)) [10; 11; 12; 13] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example universe_lift : ok_row s_lift 2 2 (sig V1) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* half of "full" is refused *)
Example refused_half : refused 2 (extend (over_star_ G1) (nth 0 (full_types 2) star)) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example d_context : ok_ctx_ Dfull = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* it is an entry like the others: a morphism has a component at it. Only the context and the signature are checked here, and
   not (lift), (unit) and (nat) *)
Example d_signature : star_signature 0 Dfull && cell_over 0 Dfull 9 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example d_roles : map (role_at 0 Dfull) (seq 9 3) = [plain; plain; plain]. Proof. vm_compute. reflexivity. Qed.
Example d_with_a_point : star_signature 2 (op_ (full_d (over_star_ G1) 2) 2 top0 (v 0) (v 1)) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
