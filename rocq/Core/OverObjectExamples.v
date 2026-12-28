(* First signatures with a carrier over an object (spec/kernel-summary.md §6, `carriers over an
   object`): the carrier X comes with p : X → B, B over the parameters, and every entry that ends
   in X with a cell over B, d ; p ≡ w for an operation and r ▹ p ≡ ω for a cell r
   (Core/Structures.v, [entry_at]). The kernel's table. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.Kernel Core.FibData Core.Equations Core.StructuresExamples.
Import ListNotations.
Local Abbreviation rows := (term_rows name T).
Definition v := @var name.
(* The disks D of spec §6, over Γ = (P, N, zero : P → N, suc : N → N): X over N with a : P → X over
   zero, s, t : N → X over suc, and c : p ; s ⇒ p ; t over the cell that both are p ; suc *)
Definition over (d o e : nat) A : Ty name := eqv (ar A 1) (comp (v A) (v 4) (v d) (v 1) (v 5)) (v e).
Definition Gd := ctx [star; star; ar 0 1; ar 1 1].
Definition Ed := ctx [star; star; ar 0 1; ar 1 1; star; ar 4 1; ar 0 4; over 6 7 2 0; ar 1 4; over 8 9 3 1; ar 1 4; over 10 11 3 1].
Definition gd k i : name := n_st (mk_st k true 4 i).
Example disks_formed : at_arity (gd s_form 4) (sig Ed) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_gens : forallb (fun i => at_arity (gd s_gen i) (sig Ed)) (seq 5 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_lift : at_arity (gd s_lift 4) (sig Ed) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_lift_cells : forallb (fun i => at_arity (gd s_lift_cell i) (sig Ed)) (seq 5 7) = true.
Proof. vm_compute. reflexivity. Qed.
Definition UD := hd s_form true 4 4 Ed (ids 4).
Example disks_unit : checks Gd (uunit true 4 4 (sig Ed))
  (eqv (arr star UD UD) (hd s_lift true 4 4 Ed (gen_sub n_st true 4 (sig Ed) Ed)) (one UD)) = true.
Proof. vm_compute. reflexivity. Qed.
(* With c *)
Definition c_base : eq_ (K := name) := let p := mp (v 4) (v 1) (v 5) in let at_ d o := mp (v 1) (v 4) (v d) in
  let e d o := pre_ n_cell p (eqn (v 1) (v 1) (tm (cmp (at_ d o) p)) (v 3) (v o)) in
  path n_cell (assoc n_cell p (at_ 8 9) p) [e 8 9; turn n_cell (e 10 11); turn n_cell (assoc n_cell p (at_ 10 11) p)].
Definition ps d := comp (v 4) (v 1) (v 5) (v 4) (v d).
Definition Ec := extend Ed (arr (ar 4 4) (ps 8) (ps 10)).
Definition c_over := whisk_at n_cell false [true] [v 4; v 4; v 1; v 5] [(ps 8, ps 10)] (v 12).
Definition w_base := arrow_of n_cell (hom (from c_base) (to c_base)) (lhs c_base) (rhs c_base) (pf c_base).
Definition Edc := extend Ec (eqv (arr (ar 4 1) (lhs c_base) (rhs c_base)) c_over w_base).
Example disks_c_formed : at_arity (gd s_form 4) (sig Edc) = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_c_gens : forallb (fun i => at_arity (gd s_gen i) (sig Edc)) [12; 13] = true.
Proof. vm_compute. reflexivity. Qed.
Example disks_c_lift_cells : forallb (fun i => at_arity (gd s_lift_cell i) (sig Edc)) [12; 13] = true.
Proof. vm_compute. reflexivity. Qed.

(* (X, p : X → A, z : P → X over f) over (P, A, f : P → A), accepted, and what is refused:
   z with no cell over A, the cell before z's own place, p after z, an X over an object that
   moves, a second map to A, a w that uses z, and all of it for a last structure *)
Definition Gb := [star; star; ar 0 1; star].
Definition oz := eqv (ar 0 1) (comp (v 0) (v 3) (v 5) (v 1) (v 4)) (v 2).
Definition formed As := rows (n_st (mk_st s_form true 3 3)) (sig (ctx (Gb ++ As))).
Example over_formed : at_arity (n_st (mk_st s_form true 3 3)) (sig (ctx (Gb ++ [ar 3 1; ar 0 3; oz]))) = true.
Proof. vm_compute. reflexivity. Qed.
Example over_refused : map formed [[ar 3 1; ar 0 3]; [ar 3 1; ar 0 3; ar 0 3; oz]; [ar 0 3; ar 3 1]; [ar 3 1; ar 3 1]; [ar 3 1; ar 0 3; oz; ar 3 1];
    [ar 3 1; ar 0 3; eqv (ar 0 1) (comp (v 0) (v 3) (v 5) (v 1) (v 4)) (comp (v 0) (v 3) (v 5) (v 1) (v 4))]; [ar 3 3; ar 3 1]] = [None; None; None; None; None; None; None].
Proof. vm_compute. reflexivity. Qed.
Example over_last_refused : rows (n_st (mk_st s_form false 3 3)) (sig (ctx (Gb ++ [ar 3 1; ar 0 3; oz]))) = None.
Proof. vm_compute. reflexivity. Qed.
