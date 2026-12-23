(* Examples for the comma sources of Core/Structures.v (notes/extension-by-comma.md §1),
   in the kernel's table. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.StructureNames Core.Structures Core.Kernel Core.StructuresExamples.
Import ListNotations.
Local Abbreviation rows := (term_rows name T).
(* Comma sources (notes/extension-by-comma.md §1). Over N, P, n : N → P and T, the last
   structure of (W, x : W → P, e : N ↓ W → T), where N ↓ W is the lax pullback
   ∀(V; a : V → N, b : V → W, r : a ; n → b ; x) along n, written [ext_head true]. *)
Definition NW dir : Tm name := ext_head (K := name) n_st dir (var 0) (var 1) (var 2) (var 4) (var 5).
Definition Ecm dir := ctx [star; star; ar 0 1; star; star; ar 4 1; arr star (NW dir) (var 3)].
Example ext_ctx : ctx_ok (Ecm true) = true.
Proof. vm_compute. reflexivity. Qed.
Example ext_formed : at_arity (n_st (mk_st s_form false 4 4)) (sig (Ecm true)) = true.
Proof. vm_compute. reflexivity. Qed.
Example ext_gen : at_arity (n_st (mk_st s_gen false 4 6)) (sig (Ecm true)) = true.
Proof. vm_compute. reflexivity. Qed.
Example ext_lift : at_arity (n_st (mk_st s_lift false 4 4)) (sig (Ecm true)) = true.
Proof. vm_compute. reflexivity. Qed.
(* The lift cell at e, with S([σ]) at N ↓ W the (nat) former over the prefix up to x *)
Example ext_lift_cell : at_arity (lc false 4 6) (sig (Ecm true)) = true.
Proof. vm_compute. reflexivity. Qed.
(* The context of (nat): h_e is a cell over N ↓ W *)
Example ext_nat_context : ctx_ok (ncx 4 (Ecm true) 7) = true.
Proof. vm_compute. reflexivity. Qed.
(* The dual, W ↓ N, with r : b ; x → a ; n *)
Example ext_dual_ctx : ctx_ok (Ecm false) = true.
Proof. vm_compute. reflexivity. Qed.
Example ext_dual_lift_cell : at_arity (lc false 4 6) (sig (Ecm false)) = true.
Proof. vm_compute. reflexivity. Qed.
Example ext_dual_nat_context : ctx_ok (ncx 4 (Ecm false) 7) = true.
Proof. vm_compute. reflexivity. Qed.
(* Refused: N ↓ W as the target of an entry of a first signature, a fixed object N that
   uses the carrier, and an x that is not an entry *)
Definition Ecm_first := ctx [star; star; ar 0 1; star; star; ar 4 1; arr star (var 3) (NW true)].
Example ext_first_refused : rows (n_st (mk_st s_form true 4 4)) (sig Ecm_first) = None.
Proof. vm_compute. reflexivity. Qed.
Definition Ecm_moving := ctx [star; star; ar 0 1; star; star; ar 4 1;
  arr star (ext_head (K := name) n_st true (var 4) (var 1) (var 5) (var 4) (var 5)) (var 3)].
Example ext_moving_refused : rows (n_st (mk_st s_form false 4 4)) (sig Ecm_moving) = None.
Proof. vm_compute. reflexivity. Qed.
Definition Ecm_param := ctx [star; star; ar 0 1; star; star; ar 0 1;
  arr star (ext_head (K := name) n_st true (var 0) (var 1) (var 2) (var 0) (var 2)) (var 3)].
Example ext_param_refused : rows (n_st (mk_st s_form false 4 4)) (sig Ecm_param) = None.
Proof. vm_compute. reflexivity. Qed.
