(* Examples of Core/ContractExamples.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.ContractRun Core.ContractInduction Core.ContractInverse.
Import ListNotations.
From CaTTExp Require Import Core.ContractExamples.
Local Notation S := (table_with hs).

Example arrow_accepted : accepted C1 (o (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example inverse_accepted : accepted C1 (e (v 1) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example trans_accepted : accepted C2 (e (v 0) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
Example same_cell : accepted C1 (eqv (e (v 0) (v 1)) (v 2) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
Example cancel : accepted C1 (eqv (e (v 0) (v 0)) (trans (v 0) (v 1) (v 2) (v 0) (inverse (v 0) (v 1) (v 2))) (rf star (v 0))) = true. Proof. vm_compute. reflexivity. Qed.
Example involution : accepted C1 (eqv (e (v 0) (v 1)) (inverse (v 1) (v 0) (inverse (v 0) (v 1) (v 2))) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
Example inverse_of_composite : accepted C2 (eqv (e (v 3) (v 0)) (inverse (v 0) (v 3) (trans (v 0) (v 1) (v 2) (v 3) (v 4)))
  (trans (v 3) (v 1) (inverse (v 1) (v 3) (v 4)) (v 0) (inverse (v 0) (v 1) (v 2)))) = true. Proof. vm_compute. reflexivity. Qed.
Example arrow_of_composite : accepted C2 (eqv (o (v 0) (v 3)) (arrow (v 0) (v 3) (trans (v 0) (v 1) (v 2) (v 3) (v 4)))
  (comp (v 0) (v 1) (v 3) (arrow (v 0) (v 1) (v 2)) (arrow (v 1) (v 3) (v 4)))) = true. Proof. vm_compute. reflexivity. Qed.
Example arrow_of_refl : accepted (ctx [star]) (eqv (o (v 0) (v 0)) (arrow (v 0) (v 0) (rf star (v 0))) (one (v 0))) = true. Proof. vm_compute. reflexivity. Qed.
Example move_accepted : accepted Mv (o (v 3) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example move_at_refl : accepted (ctx [star; star; o (v 0) (v 1)]) (eqv (o (v 0) (v 1)) (move (v 0) (v 1) (v 2) (v 0) (rf star (v 0))) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
Example move_is_composite : accepted Mv (eqv (o (v 3) (v 1)) (move (v 0) (v 1) (v 2) (v 3) (v 4))
  (comp (v 3) (v 0) (v 1) (arrow (v 3) (v 0) (inverse (v 0) (v 3) (v 4))) (v 2))) = true. Proof. vm_compute. reflexivity. Qed.
Example whisker_accepted : accepted Wh (eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (comp (v 0) (v 1) (v 5) (v 3) (v 6))) = true. Proof. vm_compute. reflexivity. Qed.
Example associator : accepted A3 (eqv (o (v 0) (v 5)) assoc_l assoc_r) = true. Proof. vm_compute. reflexivity. Qed.
Example associator_arrow : accepted A3 (arr (o (v 0) (v 5)) assoc_l assoc_r) = true. Proof. vm_compute. reflexivity. Qed.
Example along_cell : accepted Hy (e (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example along_arrow : accepted Hy (eqv (o (v 0) (v 1)) (arrow (v 0) (v 1) (v 2)) (v 5)) = true. Proof. vm_compute. reflexivity. Qed.
Example data_gives_cell : in_ Inv (eqv_of rule_ star (ids 7)) (e (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example its_arrow : in_ Inv (eqv_arrow rule_ star (ids 7)) (eqv (o (v 0) (v 1)) (arrow (v 0) (v 1) (eqv_of rule_ star (ids 7))) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
Example data_gives_cell_2 : in_ Inv2 (eqv_of rule_ H (ids 9)) (eqv H (v 2) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
(* Not from an adjunction, whose l and r are arrows *)
Example adjunction_gives_no_cell : (check_ctx name T (check_premises name T 40) (Bi arr_last arr_last), in_ (Bi arr_last arr_last) (eqv_of rule_ star (ids 7)) (e (v 0) (v 1))) = (true, false). Proof. vm_compute. reflexivity. Qed.
Example interchange : accepted (Ich eqv) (ich eqv (way_1 arrow_2) (way_2 arrow_2)) = true. Proof. vm_compute. reflexivity. Qed.
(* With two directed cells: no ≡, and an arrow in one direction only *)
Example interchange_directed : map (fun A => (accepted (Ich arr_last) A, refused (Ich arr_last) A))
  [ich eqv (way_1 (v 4)) (way_2 (v 4)); ich arr_last (way_1 (v 4)) (way_2 (v 4)); ich arr_last (way_2 (v 4)) (way_1 (v 4))] = [(false, true); (false, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.
Example no_inverse_of_an_arrow : refused F1 (o (v 1) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example no_cell_from_an_arrow : refused F1 (e (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example a_loop_is_not_refl : refused (ctx [star; e (v 0) (v 0)]) (eqv (e (v 0) (v 0)) (v 1) (rf star (v 0))) = true. Proof. vm_compute. reflexivity. Qed.
Example two_cells_not_joined : refused (ctx [star; star; e (v 0) (v 1); e (v 0) (v 1)]) (eqv (e (v 0) (v 1)) (v 2) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
(* Inverse data in the context is not contracted. Only (eqv) uses it. *)
(* c, c' : a ≡ b and d : c ≡ c', all to be contracted: d can go first, and then c
   ends the contraction. After c, no step at c' is left to make (ContractChosen.v). *)
Example order_matters : let D := ctx [star; star; e (v 0) (v 1); e (v 0) (v 1); eqv (e (v 0) (v 1)) (v 2) (v 3)] in
  let next_ c s := match s with Some s => take (refl_ rule_) all D s c | None => None end in
  let start := Some (ids 5) in
  (match next_ 2 (next_ 4 start) with Some s => next all D s | None => Some 0 end,
   match next_ 2 start with Some _ => true | None => false end, match next_ 3 (next_ 2 start) with Some _ => true | None => false end) = (None, true, false).
Proof. vm_compute. reflexivity. Qed.
Example inverse_data_stays : refused Inv (e (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example no_move_backwards : refused Mv (o (v 1) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
Example con_inverse : in_ C1 (inv_ false (args [v 0; v 1; v 2; rf star (v 0)])) (e (v 1) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example con_reversed : in_ C1' (arrow_' false (args [v 0; v 1; v 2; one (v 0)])) (o (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
(* (con-β): at y := x and c := refl_x the value is p *)
Example con_value : in_ (ctx [star; e (v 0) (v 0)]) (inv_ true (ids 2)) (eqv (e (v 0) (v 0)) (inv_ false (args [v 0; v 0; rf star (v 0); v 1])) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example con_value_reversed : in_ (ctx [star; o (v 0) (v 0)]) (arrow_' true (ids 2)) (eqv (o (v 0) (v 0)) (arrow_' false (args [v 0; v 0; rf star (v 0); v 1])) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example con_reads : [con_row C1 (e (v 1) (v 0)); con_row C1 star; con_row C2 (e (v 0) (v 3)); con_row (ctx [star; star; e (v 0) (v 1); star]) (o (v 0) (v 1));
  con_row (ctx [star; e (v 0) (v 0)]) (o (v 0) (v 0)); con_row (ctx [star; star; o (v 0) (v 1)]) (o (v 0) (v 1))] = [true; false; true; false; false; false].
Proof. vm_compute. reflexivity. Qed.
Example con_moves : in_ Mv (Mv_f (v 2)) (o (v 3) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
(* Refused: 1_x and 1_z, whose types are not x → z *)
Example wrong_instance : map (fun i => in_ Mv (Mv_f (one (v i))) (o (v 3) (v 1))) [0; 1] = [false; false]. Proof. vm_compute. reflexivity. Qed.
Example late : (accepted Late H, map (fun order => in_order order Late H) [[0; 1; 3; 4; 5]; [0; 3; 4; 1; 5]]) = (true, [false; true]). Proof. vm_compute. reflexivity. Qed.
(* Refused: an entry left out, listed twice, or one that was contracted *)
Example late_wrong : map (fun order => in_order order Late H) [[0; 3; 4; 1]; [0; 3; 4; 1; 1]; [0; 2; 4; 1; 5]; [0; 3; 4; 1; 5; 5]] = [false; false; false; false]. Proof. vm_compute. reflexivity. Qed.
Example ends_typed : typed Ends1 (o (v 3) (v 1)) && typed Ends2 H = true. Proof. vm_compute. reflexivity. Qed.
Example ends_1 : accepted Ends1 (o (v 3) (v 1)) && in_order [0; 1; 2] Ends1 (o (v 3) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example ends_2 : (accepted Ends2 H, map (fun order => in_order order Ends2 H) [[0; 1; 2; 3; 5]; [0; 2; 3; 1; 5]]) = (true, [false; true]). Proof. vm_compute. reflexivity. Qed.
Example dual_composite : let A := eqv (arr H (v 5) (v 2)) down down in (accepted Down A, map (fun order => in_order order Down A) [[0; 1; 2; 3; 4; 5; 6]; [0; 1; 5; 3; 6; 2; 4]]) = (true, [false; true]). Proof. vm_compute. reflexivity. Qed.
Example q_typed : in_ P1 q (e (v 0) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example q_not_refl : refused P1 (eqv (e (v 0) (v 0)) q (rf star (v 0))) = true. Proof. vm_compute. reflexivity. Qed.
Example q_inverse_not_refl : refused P1 (eqv (e (v 0) (v 0)) (inverse (v 0) (v 0) q) (rf star (v 0))) = true. Proof. vm_compute. reflexivity. Qed.
(* The rows with the acceptance test as a parameter: at the globular test they are the rows *)
Example rows_with_globular : forall c ix, coh_rows_with (K := name) rule_ name_eqb (fun _ => false) (globular_accept (K := name)) c ix = coh_rows rule_ name_eqb c ix.
Proof. reflexivity. Qed.
