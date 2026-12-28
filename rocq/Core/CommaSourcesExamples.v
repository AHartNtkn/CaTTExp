(* Examples for the comma sources of Core/Structures.v (notes/extension-by-comma.md §1),
   in the kernel's table. *)
From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.StructureNames Core.Structures Core.Kernel Core.StructuresExamples Core.Multimap.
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
(* N ↓ W is a former at entries, of the sheet's grammar: a source and a target of a last entry
   (here the target of e : W → N ↓ W), and no target of a first one. (No first signature has
   x : W → P, so this is tested on the ends.) *)
Example ext_first_ends : ends_ok (K := name) n_st bare_same Kernel.multimap true 4 (Ecm true) (var 3) (NW true) = false /\
  ends_ok (K := name) n_st bare_same Kernel.multimap false 4 (Ecm true) (NW true) (var 3) = true.
Proof. vm_compute. split; reflexivity. Qed.
Definition Ecm_target := ctx [star; star; ar 0 1; star; star; ar 4 1; arr star (var 4) (NW true)].
Example ext_target : ctx_ok Ecm_target = true /\ at_arity (n_st (mk_st s_form false 4 4)) (sig Ecm_target) = true.
Proof. vm_compute. split; reflexivity. Qed.
(* A first signature with a base asks for the test of (nat) without open targets (S144) *)
Example ext_based : any_signature (K := name) n_st bare_same Kernel.multimap false 4 (Ecm true) = true /\
  any_signature (K := name) n_st bare_same Kernel.multimap false 4 Ecm_target = false /\
  any_signature (K := name) n_st bare_same Kernel.multimap true 4 Ecm_target = true.
Proof. vm_compute. repeat split; reflexivity. Qed.
(* Refused: an N that uses the carrier, an X that is not a carrier, an x that is not an entry *)
Definition Ecm_moving := ctx [star; star; ar 0 1; star; star; ar 4 1;
  arr star (ext_head (K := name) n_st true (var 4) (var 1) (var 5) (var 4) (var 5)) (var 3)].
Example ext_moving_refused : ctx_ok Ecm_moving = true /\ rows (n_st (mk_st s_form false 4 4)) (sig Ecm_moving) = None.
Proof. vm_compute. split; reflexivity. Qed.
Definition Ecm_param := ctx [star; star; ar 0 1; star; star; ar 4 1;
  arr star (ext_head (K := name) n_st true (var 0) (var 1) (var 2) (var 0) (var 2)) (var 3)].
Example ext_param_refused : rows (n_st (mk_st s_form false 4 4)) (sig Ecm_param) = None.
Proof. vm_compute. reflexivity. Qed.
Definition Ecm_term := ctx [star; star; ar 0 1; star; star; ar 4 1;
  arr star (ext_head (K := name) n_st true (var 0) (var 1) (var 2) (var 4) (comp (var 4) (var 4) (one (var 4)) (var 1) (var 5))) (var 3)].
Example ext_term_refused : ctx_ok Ecm_term = true /\ rows (n_st (mk_st s_form false 4 4)) (sig Ecm_term) = None.
Proof. vm_compute. split; reflexivity. Qed.
(* A comma object over the parameters alone is an object over Γ: (W, e : W → N ↓ T) over
   N, P, n, T, t : T → P *)
Definition Ecm_const := ctx [star; star; ar 0 1; star; ar 3 1; star;
  arr star (var 5) (ext_head (K := name) n_st true (var 0) (var 1) (var 2) (var 3) (var 4))].
Example ext_const_ok : ctx_ok Ecm_const = true /\ at_arity (n_st (mk_st s_form false 5 5)) (sig Ecm_const) = true.
Proof. vm_compute. split; reflexivity. Qed.
(* An extended carrier is not a place of a list source: ⟪N ↓ W, W⟫ ▸ T is refused, while
   ⟪W, P⟫ ▸ T, with the carrier W and the parameter P, is a last entry *)
Definition Ecm_list := ctx [star; star; ar 0 1; star; star; ar 4 1;
  arr star (former (Kernel.multimap (Multimap.mm_list 0)) d_nil (sb (K := name) [NW true; var 4])) (var 3)].
Definition Ecm_list_plain := ctx [star; star; ar 0 1; star; star; ar 4 1;
  arr star (former (Kernel.multimap (Multimap.mm_list 0)) d_nil (sb (K := name) [var 4; var 1])) (var 3)].
Example ext_in_list_refused : ctx_ok Ecm_list = true /\ rows (n_st (mk_st s_form false 4 4)) (sig Ecm_list) = None /\
  ctx_ok Ecm_list_plain = true /\ at_arity (n_st (mk_st s_form false 4 4)) (sig Ecm_list_plain) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.
(* The lift cell in its usual form at the source N ↓ W: e_σ ; 1 ≡ S([σ]) ; e_ν over T fixed,
   with S([σ]) the (nat) former at N ↓ W ([shat]), moved from S(1) to 1 by (nat-β) at its
   index; it is no longer the raw cell of (lift) *)
Definition gs_cm := gen_sub (K := name) n_st false 4 (sig (Ecm true)) (Ecm true).
Definition NWnu : Tm name := subst_tm (NW true) gs_cm.
Definition S_cm : Tm name := match shat (K := name) n_st bare_same Kernel.multimap 4 (Ecm true) (ids 7) gs_cm
  (fun k => at_head n_st s_lift false 4 k (sig (Ecm true)) (ids 7)) (fun d => at_head n_st s_lift_cell false 4 d (sig (Ecm true)) (ids 7)) (NW true)
  with Some h => h | None => var 0 end.
Example ext_usual_cell : match rows (lc false 4 6) (sig (Ecm true)) with
  | Some r => (checks (arity r) S_cm (arr star (NW true) NWnu) &&
      checks (arity r) (usual false 4 6 (sig (Ecm true)))
        (eqv (arr star (NW true) (var 3)) (var 6) (comp (NW true) NWnu S_cm (var 3) (subst_tm (var 6) gs_cm))) &&
      negb (checks (arity r) (usual false 4 6 (sig (Ecm true))) (result r)))%bool
  | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
