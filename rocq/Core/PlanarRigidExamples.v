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

(* Cells at a vertex. W: f f′ : (x, y ▸ z) (4, 5), α : f ⇒ f′ (6), g : (w ▸ x) (7).
   The listing: the subtree at x (w, then x, then g), y, then z, the start f,
   then f′ and α. *)
Example W_listing : listing2 W (S (length (es W))) 2 = [3; 0; 7; 1; 2; 4; 5; 6].
Proof. vm_compute. reflexivity. Qed.
Example W_checks : covers2 W 2 && unique_start W && unique_cell W && ordered W [] (listing2 W 9 2) = true.
Proof. vm_compute. reflexivity. Qed.
(* V: the vertical pair α : f ⇒ f′, β : f′ ⇒ f″ *)
Example V_checks : covers2 V 2 && unique_start V && unique_cell V && ordered V [] (listing2 V 11 2) = true.
Proof. vm_compute. reflexivity. Qed.
(* Two cells out of f, α β : f ⇒ f′: swapping them preserves types, and unique_cell refuses *)
Definition par : Ctx K := extend (extend (extend (extend (stars 3) (hom [0; 1] 2)) (hom [0; 1] 2)) (arr (hom [0; 1] 2) (var 3) (var 4))) (arr (hom [0; 1] 2) (var 3) (var 4)).
Example par_refused : unique_cell par = false.
Proof. vm_compute. reflexivity. Qed.
(* Two chains of producers of z, f and f′ with no cell: two starts, refused *)
Definition two_starts : Ctx K := extend (extend (stars 3) (hom [0; 1] 2)) (hom [0; 1] 2).
Example two_starts_refused : unique_start two_starts = false.
Proof. vm_compute. reflexivity. Qed.
