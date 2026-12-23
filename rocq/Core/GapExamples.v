(* Coherences in each gap of a map with one input, by the one rule of
   Core/PlanarTree.v ([word_case]), and the general form of the coherence rule
   there. Each example runs with the cells in the last gap (0) and in the first (1),
   on well formed contexts and types. Refl and |c| are also checked at a map with
   two inputs, in its three gaps. The refusals are about direction: a directed
   cell has no inverse in either gap, and what is made in one gap is no cell of the
   other. For interchange see PlanarWordExamples.v. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.PlanarWordExamples.
Import ListNotations.
Definition H := hom [0] 1.
Definition each {B : Type} (f : nat -> B) := map f [0; 1].
(* (context and type are well formed, the coherence is accepted) *)
Definition coh_ok G A := chk G A.
Definition yes := [(true, true); (true, true)].
Definition no := [(true, false); (true, false)].

(* p : f₀ → f₁, q : f₁ → f₂, r : f₂ → f₃ between maps X → Y *)
Definition three g := cx (st 2 ++ [H; H; H; H; arrg H (v 2) (v 3) g; arrg H (v 3) (v 4) g; arrg H (v 4) (v 5) g]).
Definition th g a b c p q := vthen 1 g (vs [0; 1]) (v a) (v b) (v c) p q.
Definition left_ g := th g 2 4 5 (th g 2 3 4 (v 6) (v 7)) (v 8).
Definition right_ g := th g 2 3 5 (v 6) (th g 3 4 5 (v 7) (v 8)).
Example associative : each (fun g => coh_ok (three g) (eqv (arrg H (v 2) (v 5) g) (left_ g) (right_ g))) = yes. Proof. vm_compute. reflexivity. Qed.
Example associative_directed : each (fun g => coh_ok (three g) (arrg (arrg H (v 2) (v 5) g) (left_ g) (right_ g) g)) = yes. Proof. vm_compute. reflexivity. Qed.

(* One cell p : f → f′, and the identity of a map *)
Definition point := cx (st 2 ++ [H]).
Definition cell_ g := cx (st 2 ++ [H; H; arrg H (v 2) (v 3) g]).
Definition one g f := cs point (arrg H (v 2) (v 2) g) (vs [0; 1] ++ [f]).
Example identity : each (fun g => coh_ok point (arrg H (v 2) (v 2) g)) = yes. Proof. vm_compute. reflexivity. Qed.
Example unit_law : each (fun g => coh_ok (cell_ g) (eqv (arrg H (v 2) (v 3) g) (th g 2 3 3 (v 4) (one g (v 3))) (v 4))) = yes. Proof. vm_compute. reflexivity. Qed.
Example refl_of_a_cell : each (fun g => coh_ok (cell_ g) (eqv (arrg H (v 2) (v 3) g) (v 4) (v 4))) = yes. Proof. vm_compute. reflexivity. Qed.
Example no_inverse : each (fun g => coh_ok (cell_ g) (arrg H (v 3) (v 2) g)) = no. Proof. vm_compute. reflexivity. Qed.
Example not_the_other_gap : each (fun g => coh_ok (cell_ g) (arrg H (v 2) (v 3) (1 - g))) = no. Proof. vm_compute. reflexivity. Qed.
(* Whiskering by a map respects composition: two vertices *)
Definition whisker g := cx (st 3 ++ [H; H; H; arrg H (v 3) (v 4) g; arrg H (v 4) (v 5) g; hom [1] 2]).
Example whisker_composite : each (fun g => coh_ok (whisker g) (eqv (arrg (hom [0] 2) (comp1 3 8) (comp1 5 8) g)
  (vthen 1 g (vs [0; 2]) (comp1 3 8) (comp1 4 8) (comp1 5 8) (aw1 g 3 4 6 8) (aw1 g 4 5 7 8))
  (cs (Da1 g) (arrg (hom [0] 2) (comp1 3 6) (comp1 4 6) g) (vs [0; 1; 2; 3; 5] ++ [th g 3 4 5 (v 6) (v 7); v 8])))) = yes.
Proof. vm_compute. reflexivity. Qed.

(* Contraction: |c| for c : f ≡ f′, in each gap, and for cells p ≡ q *)
Definition same_maps := cx (st 2 ++ [H; H; eqv H (v 2) (v 3)]).
Example arrow_of_maps : each (fun g => coh_ok same_maps (arrg H (v 2) (v 3) g)) = yes. Proof. vm_compute. reflexivity. Qed.
Definition same_cells g := let B := arrg H (v 2) (v 3) g in cx (st 2 ++ [H; H; B; B; eqv B (v 4) (v 5)]).
Example arrow_of_cells : each (fun g => coh_ok (same_cells g) (arrg (arrg H (v 2) (v 3) g) (v 4) (v 5) g)) = yes. Proof. vm_compute. reflexivity. Qed.
Example inverse_of_cells : each (fun g => coh_ok (same_cells g) (eqv (arrg H (v 2) (v 3) g) (v 5) (v 4))) = yes. Proof. vm_compute. reflexivity. Qed.
(* Two inputs, in the last, the first and the middle gap *)
Definition H2 := hom [0; 1] 2.
Example refl_two_inputs : map (fun g => coh_ok (cx (st 3 ++ [H2; H2; arrg H2 (v 3) (v 4) g])) (eqv (arrg H2 (v 3) (v 4) g) (v 5) (v 5))) [0; 1; 2] = (true, true) :: yes.
Proof. vm_compute. reflexivity. Qed.
Example arrow_two_inputs : map (fun g => coh_ok (cx (st 3 ++ [H2; H2; eqv H2 (v 3) (v 4)])) (arrg H2 (v 3) (v 4) g)) [0; 1; 2] = (true, true) :: yes.
Proof. vm_compute. reflexivity. Qed.

(* The general form at a type A in each gap (what is contracted here is a cell between maps): m : f → f is moved along c : f ≡ f′ to
   f → f′. The pattern is the generic cell, and the list names c. *)
Definition moved g := cx (st 2 ++ [H; H; eqv H (v 2) (v 3); arrg H (v 2) (v 2) g]).
Definition move ls g co s := via rule co (moved g) ls (arrg H (v 2) (v 3) g) (cell_ g) (arrg H (v 2) (v 3) g) (sl (vs [0; 1; 2; 2; 3])) s.
Definition moves ls g := accepts (moved g) (move ls g false (ids 6)) (arrg H (v 2) (v 3) g).
Example move_in_each_gap : each (fun g => (ty_ok (moved g) (arrg H (v 2) (v 3) g), moves [4] g)) = yes. Proof. vm_compute. reflexivity. Qed.
(* At refl it is the pattern's value *)
Definition loop g := cx (st 2 ++ [H; arrg H (v 2) (v 2) g]).
Definition refl_f := refl_ rule H (v 2).
Example move_at_refl : each (fun g => accepts (loop g) (move [4] g true (ids 4))
  (eqv (arrg H (v 2) (v 2) g) (move [4] g false (sl (vs [0; 1; 2; 2] ++ [refl_f; v 3]))) (cs (cell_ g) (arrg H (v 2) (v 3) g) (vs [0; 1; 2; 2; 3])))) = [true; true].
Proof. vm_compute. reflexivity. Qed.
(* The list has to be increasing and to name entries of type ≡ only (S132). The empty
   list passes that test; it is refused because A itself is not the pattern's type. *)
Example one_list : map (fun ls => moves ls 1) [[4]; [4; 4]; [2; 4]; [3; 4]; [4; 7]; []] = [true; false; false; false; false; false]. Proof. vm_compute. reflexivity. Qed.
