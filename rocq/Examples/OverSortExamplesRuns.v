(* Examples of Design/OverSortExamples.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Core.TopGroupoid Design.OverSort Design.Remembering.
Import ListNotations.
From CaTTExp Require Import Design.OverSortExamples.
Local Notation v := (@var name).

Example contexts : forallb ok_ctx_ [E1; E2; E3; E4 true; E4 false] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example signatures : star_signature 2 E1 && star_signature 9 E2 && star_signature 1 E3 && star_signature 2 (E4 true) && star_signature 2 (E4 false) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example roles : map (role_at 2 E1) (seq 2 14) = [plain; plain; plain; lifting; lifting; lifting; lifting; cartesian1 2; cartesian2 2; plain; plain; plain; inverse; inverse].
Proof. vm_compute. reflexivity. Qed.
(* the kernel's own rows do not read them *)
Example not_in_kernel : signature n_st n_cell Kernel.bare_same Kernel.multimap true 2 E1 = false. Proof. vm_compute. reflexivity. Qed.
(* z : ⊤ → X with nothing over it, and r : z → z with nothing over it *)
Example refused_uncovered : refused 2 (extend (over_star_ G1) (arr star top0 (v 2))) && refused 2 (extend E1 (arr (arr star top0 (v 2)) (v 11) (v 11))) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* o_r that goes around r itself: it would compare the ends of the transport after a turn along r, so a first
   structure would have a monodromy with two different values (found by the independent reading of this file) *)
Example refused_around : refused 2 (loop_ false true E1 2 top0 (v 11)) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example refused_not_invertible : ok_ctx_ (over_map true) && star_signature 2 (over_map true) && refused 2 (over_map false) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example refused_not_over : cell_over 2 over_swap 17 = false. Proof. vm_cast_no_check (eq_refl false). Qed.
Example over_swap_context : ok_ctx_ over_swap = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* a point of the total object of El *)
Example refused_total : refused 2 (extend (over_star_ G1) (arr star top0 (v 3))) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* a map out of X into an object over Γ *)
Example refused_out : refused 2 (extend (over_star_ G1) (arr star (v 2) (v 0))) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* an entry with value X: "constantly X" is no term of ⋆ *)
Example refused_constant : refused 2 (op_ (over_star_ (ctx [star; star])) 2 top0 (v 2) (bang_ (v 2))) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example refused_power : let F := over_star_ (ctx [star]) in
  ok_ctx_ power_sig && last_signature 10 power_sig && match classify 1 F (power_ 1 0) with None => true | _ => false end &&
  negb (covariant_x 1 F (arr star (power_ 1 0) (power_ (1 + 9) 0))) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* (nat) at an equivalence of objects: every morphism would give X ≡ Y and El_X ≡ El_Y, and with them S(X) ≡ S(Y) *)
Example refused_equivalences : let q := 2 in let E := over_star_ G1 in let tau k := v (k + 9) in
  existsb (covariant_x q E) [eqv star (v 2) (tau 2); eqv star (v 3) (tau 3); eqv star (core_of (v 2)) (core_of (tau 2));
    eqv (eqv star (v 2) (tau 2)) (v 20) (v 20)] = false.
Proof. vm_cast_no_check (eq_refl false). Qed.
(* a family 1 → 0 whose total object 1 is a carrier over the fixed object 0: a morphism has a map there and no equivalence,
   so (nat) has no C := (w ≡ u ; w_τ) at it *)
Example refused_carrier_total : let F := over_star_ (fib_ctx n_st n_cell (ctx [star]) (v 0)) in let n := len F in
  let tau k := v (k + (n - 1)) in let S_ := core_of (v 0) in let i := core_map (v 0) in
  let w g p := pull n_st g (v 0) p S_ i in let pw g p := p_down n_st g (v 0) p S_ i in
  family_at 1 F n S_ (w (v 1) (v 2)) (pw (v 1) (v 2)) ||
  covariant_x 1 F (eqv star (w (v 1) (v 2)) (pull n_st (w (tau 1) (tau 2)) S_ (pw (tau 1) (tau 2)) S_ (one S_))) = false.
Proof. vm_cast_no_check (eq_refl false). Qed.
(* 4. Rows of E1: 2 X, 3 E, 4 p, 5–8 lifts, 9 10 ℓ is cocartesian, 11 z, 12–15 o_z *)
Example forms : forallb (fun i => ok_row s_form i 2 (sig E1)) [2; 3] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example generators : forallb (fun i => ok_row s_gen i 2 (sig E1)) (seq 4 12) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example lifts : forallb (fun i => ok_row s_lift i 2 (sig E1)) [2; 3] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example lift_p : ok_row s_lift_cell 4 2 (sig E1) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
(* the lift preserves El: its square at p is a pullback *)
Example lift_cartesian : forallb (fun i => ok_row s_lift_cell i 2 (sig E1)) [9; 10] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
