(* Checks of Core/PlanarRigid.v *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Multimap Core.PlanarRule Core.PlanarTree Core.PlanarRigid Core.PlanarTreeExamples.
Import ListNotations.

Local Abbreviation K := pname.
(* Every entry of the listing stands after the variables its type mentions *)
Fixpoint ordered (G : Ctx K) (seen : list nat) (l : list nat) : bool := match l with
  | [] => true
  | i :: l => match lookup G i with
      | Some B => forallb (fun v => mem v seen) (vars_ty B) && ordered G (i :: seen) l
      | None => false end end.
Definition root G := match total G [] with Some (_, _, z) => z | None => 0 end.
Definition list_of G := listing G (S (length (es G))) (root G).

(* g ∘ f over (x, y, z, f : x → y, g : y → z): the leaf x, then y and f, then z and g *)
Example fg_listing : list_of fg = [0; 1; 3; 2; 4].
Proof. vm_compute. reflexivity. Qed.
Example fg_checks : covers fg && unique_out fg && ordered fg [] (list_of fg) = true.
Proof. vm_compute. reflexivity. Qed.
(* f : (x, y ▸ z), g : (w ▸ x): the subtree at x first *)
Example bin_listing : list_of bin = [3; 0; 5; 1; 2; 4].
Proof. vm_compute. reflexivity. Qed.
Example bin_checks : covers bin && unique_out bin && ordered bin [] (list_of bin) = true.
Proof. vm_compute. reflexivity. Qed.
Example three_checks : covers three && unique_out three && ordered three [] (list_of three) = true.
Proof. vm_compute. reflexivity. Qed.
Example P_checks : covers P && unique_out P && ordered P [] (list_of P) = true.
Proof. vm_compute. reflexivity. Qed.

(* Where rigidity fails: two producers of one edge, f f′ : (x ▸ y). Swapping f and f′
   preserves the type of every node, so it is a nontrivial automorphism, and
   unique_out refuses the context. *)
Definition two : Ctx K := extend (extend (stars 2) (hom [0] 1)) (hom [0] 1).
Definition swap (i : nat) := match i with 2 => 3 | 3 => 2 | i => i end.
Example two_not_unique : unique_out two = false.
Proof. vm_compute. reflexivity. Qed.
Example swap_preserves : forallb (fun '(n, (xs, y)) => existsb (fun '(m, (ys, y')) => Nat.eqb (swap n) m && list_eqb (map swap xs) ys && Nat.eqb (swap y) y') (all_nodes two)) (all_nodes two) = true.
Proof. vm_compute. reflexivity. Qed.
