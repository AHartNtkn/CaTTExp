(* The duality D of Core/ContractDual.v, computed on the examples of
   Core/ContractExamples.v. [holds G t A] says that the checker accepts t : A
   over G, that D t is not the failure value, and that the checker accepts
   D t : D A over D G. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Maps Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractInverse Core.ContractDual Core.ContractExamples.
Import ListNotations.

Definition name_of (k : name) : option coh_name := match k with rule_ c => Some c | head_ _ => None end.
Definition D := dual rule_ T name_of (fun _ _ _ => None).
Definition eq_t := eqb_tm name name_eqb.
Definition eq_a := eqb_ty name name_eqb.
Definition holds G t A := checks name T 60 G t A && (negb (eq_t (map_tm D t) junk) && checks name T 60 (map_ctx D G) (map_tm D t) (map_ty D A)).
Definition both G A := holds G (c_ G A (ids (len G))) A.

(* Arrows and cells between objects keep their direction, those above are reversed. *)
Example directions : map (map_ty D) [H; arr H (v 2) (v 3); e (v 0) (v 1); eqv H (v 2) (v 3); arr (eqv H (v 2) (v 3)) (v 4) (v 5)] =
  [H; arr H (v 3) (v 2); e (v 0) (v 1); eqv H (v 3) (v 2); arr (eqv H (v 3) (v 2)) (v 5) (v 4)].
Proof. reflexivity. Qed.
(* p ; q of 2-cells goes to D q ; D p, and |c| to |c| at the exchanged ends. *)
Example composites : eq_t (map_tm D (then_ H (v 2) (v 3) (v 5) (v 4) (v 6))) (then_ H (v 5) (v 3) (v 2) (v 6) (v 4)) = true. Proof. vm_compute. reflexivity. Qed.
Example arrows : eq_t (map_tm D (arrow_of rule_ H (v 2) (v 3) (v 4))) (arrow_of rule_ H (v 3) (v 2) (v 4)) && eq_t (map_tm D (arrow (v 0) (v 1) (v 2))) (arrow (v 0) (v 1) (v 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example coherences : forallb (fun p => both (fst p) (snd p)) [
  (C1, e (v 1) (v 0)); (C2, e (v 0) (v 3)); (C1, eqv (e (v 0) (v 0)) (trans (v 0) (v 1) (v 2) (v 0) (inverse (v 0) (v 1) (v 2))) (rf star (v 0)));
  (Mv, o (v 3) (v 1)); (Wh, eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (comp (v 0) (v 1) (v 5) (v 3) (v 6)));
  (A3, eqv (o (v 0) (v 5)) assoc_l assoc_r); (A3, arr (o (v 0) (v 5)) assoc_l assoc_r); (Hy, eqv (o (v 0) (v 1)) (arrow (v 0) (v 1) (v 2)) (v 5))] = true.
Proof. vm_compute. reflexivity. Qed.
Example interchange_dual : both (Ich eqv) (ich eqv (way_1 arrow_2) (way_2 arrow_2)) = true. Proof. vm_compute. reflexivity. Qed.
(* The directed interchange and its dual are accepted, in the one direction that D gives, and the other direction is refused. *)
Example interchange_reversed : let G := map_ctx D (Ich arr_last) in let A := map_ty D (ich arr_last (way_2 (v 4)) (way_1 (v 4))) in let B := map_ty D (ich arr_last (way_1 (v 4)) (way_2 (v 4))) in
  (both (Ich arr_last) (ich arr_last (way_2 (v 4)) (way_1 (v 4))), accepted G A && in_order [0; 1; 3; 2; 4; 5; 7; 6; 8] G A, accepted G B) = (true, true, false).
Proof. vm_compute. reflexivity. Qed.
(* The composite of two 2-cells with itself: the dual is the coherence over the dual context, where the rule lists what is left in the dual order. *)
Definition Up := ctx [star; star; H; H; arr H (v 2) (v 3); H; arr H (v 3) (v 5)].
Definition up := then_ H (v 2) (v 3) (v 5) (v 4) (v 6).
Example order : let A := eqv (arr H (v 2) (v 5)) up up in let t := map_tm D (c_ Up A (ids 7)) in
  (eq_t t (c_ Down (eqv (arr H (v 5) (v 2)) down down) (ids 7)) && eq_t t (listed_as [0; 1; 5; 3; 6; 2; 4] Down (eqv (arr H (v 5) (v 2)) down down)), in_order (seq 0 7) Down (eqv (arr H (v 5) (v 2)) down down)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* Inverse data in dimension 1 and in dimension 2, where the two inverses are exchanged, with the comparison cells *)
Example inverse_data : holds Inv (eqv_of rule_ star (ids 7)) (e (v 0) (v 1)) && holds Inv (eqv_arrow rule_ star (ids 7)) (eqv (o (v 0) (v 1)) (arrow (v 0) (v 1) (eqv_of rule_ star (ids 7))) (v 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example inverse_data_2 : holds Inv2 (eqv_of rule_ H (ids 9)) (eqv H (v 2) (v 3)) && holds Inv2 (eqv_arrow rule_ H (ids 9)) (eqv (arr H (v 2) (v 3)) (arrow_of rule_ H (v 2) (v 3) (eqv_of rule_ H (ids 9))) (v 4)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (con) and (con-β) *)
Example contractions : holds C1 (inv_ false (args [v 0; v 1; v 2; rf star (v 0)])) (e (v 1) (v 0)) &&
  holds (ctx [star; e (v 0) (v 0)]) (inv_ true (ids 2)) (eqv (e (v 0) (v 0)) (inv_ false (args [v 0; v 0; rf star (v 0); v 1])) (v 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* D twice is not the identity on terms: refl_u goes to refl_(D u), whose
   context is that of a shape again. t is α ≡ α over x, y, f, g, α : g → f, which D
   sends to refl_α over x, y, f, g, α : f → g. That goes to refl_α, and t is not refl_α:
   it is over a context with g before f. The two are joined by a coherence. *)
Definition Turned := ctx [star; star; H; H; arr H (v 3) (v 2)].
Definition t_ := c_ Turned (eqv (arr H (v 3) (v 2)) (v 4) (v 4)) (ids 5).
Definition DD t := map_tm D (map_tm D t).
Example twice : (typed Turned (arr H (v 3) (v 2)), eq_t (DD t_) t_, eq_t (DD t_) (rf (arr H (v 3) (v 2)) (v 4)), accepted Turned (eqv (eqv (arr H (v 3) (v 2)) (v 4) (v 4)) (DD t_) t_)) = (true, false, true, true).
Proof. vm_compute. reflexivity. Qed.
