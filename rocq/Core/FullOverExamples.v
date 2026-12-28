(* Checks of Core/FullOver.v in the kernel's table (Core/Kernel.v's bare_kernel). *)
From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.StructureNames Core.Structures Core.Kernel Core.Brep Core.Desc Core.StructuresExamples Core.FullOver.
From CaTTExp Require Core.CarrierData.
Import ListNotations.
Local Abbreviation v := (@var name).
Local Abbreviation arrows := (arrows n_st). Local Abbreviation a_src := (a_src n_st). Local Abbreviation a_tgt := (a_tgt n_st).
Local Abbreviation a_cell := (a_cell n_st).
Local Abbreviation comma_over := (comma_over n_st). Local Abbreviation co_a := (co_a n_st). Local Abbreviation co_b := (co_b n_st).
Local Abbreviation co_cell := (co_cell n_st).

(* (1) and (2) are last signatures with their (form), (gen) and (lift) rows, at their own arities *)
Example arrow_rows : ctx_ok (arrow_sig (K := name)) && at_arity (n_st (mk_st s_form false 1 1)) (sig arrow_sig) &&
  forallb (fun i => at_arity (n_st (mk_st s_gen false 1 i)) (sig arrow_sig)) [2; 3; 4] && at_arity (n_st (mk_st s_lift false 1 1)) (sig arrow_sig) = true.
Proof. vm_compute. reflexivity. Qed.
Example over_rows : ctx_ok (over_sig (K := name)) && at_arity (n_st (mk_st s_form false 3 3)) (sig over_sig) &&
  forallb (fun i => at_arity (n_st (mk_st s_gen false 3 i)) (sig over_sig)) [4; 5; 6] && at_arity (n_st (mk_st s_lift false 3 3)) (sig over_sig) = true.
Proof. vm_compute. reflexivity. Qed.

(* A(X) is C₁X of Core/CarrierData.v *)
Example arrows_cot (Y : Tm name) : arrows Y = CarrierData.cot n_st Y. Proof. reflexivity. Qed.

(* Over the prefix of Img(g): 0 G, 1 L, 2 g : G → L, 3 X, 4 p : X → L, 5 j : G → X, 6 j ; p ≡ g *)
Definition Ej := ctx [star; star; ar 0 1; star; ar 3 1; ar 0 3; eqv (ar 0 1) (comp (v 0) (v 3) (v 5) (v 1) (v 4)) (v 2)].
Definition X := v 3. Definition L := v 1. Definition p := v 4.
(* (3) r ▹ p : s ; p → t ; p, and c : A(X) → X ↓ X *)
Example image_cell_typed : checks Ej (image_cell n_st n_cell X L p)
  (arr (arr star (arrows X) L) (comp (arrows X) X (a_src X) L p) (comp (arrows X) X (a_tgt X) L p)) = true.
Proof. vm_compute. reflexivity. Qed.
Example to_comma_typed : checks Ej (to_comma n_st n_cell X L p) (arr star (arrows X) (comma_over X L p)) = true.
Proof. vm_compute. reflexivity. Qed.

(* (4), the sheet's form: d : a → b over γ at 7 and its cell at 8 make a first signature over L
   with the prefix above (d stands after j here); the first structure is formed *)
Definition Ed := fold_left extend [d_entry n_st X L p; d_over n_st n_cell X L p 7] Ej.
Example d_signature : ctx_ok Ed && signature (K := name) n_st n_cell bare_same Kernel.multimap true 3 Ed && at_arity (n_st (mk_st s_form true 3 3)) (sig Ed) = true.
Proof. vm_compute. reflexivity. Qed.
(* d alone, without its cell over L, is refused *)
Example d_uncovered : signature (K := name) n_st n_cell bare_same Kernel.multimap true 3 (extend Ej (d_entry n_st X L p)) = false.
Proof. vm_compute. reflexivity. Qed.

(* (4), the inverse form at A := A(X), H := X ↓ X, c: well typed after the prefix *)
Definition Ei := fold_left extend (full_inverse n_cell (arrows X) (comma_over X L p) (to_comma n_st n_cell X L p) 7) Ej.
Example inverse_context : ctx_ok Ei = true.
Proof. vm_compute. reflexivity. Qed.

(* (5) E is a last signature with its (form), (gen) and (lift) rows *)
Example every_rows : ctx_ok (every_sig n_st n_cell) && signature (K := name) n_st n_cell bare_same Kernel.multimap false 3 (every_sig n_st n_cell) &&
  at_arity (n_st (mk_st s_form false 3 3)) (sig (every_sig n_st n_cell)) &&
  forallb (fun i => at_arity (n_st (mk_st s_gen false 3 i)) (sig (every_sig n_st n_cell))) [4; 5; 6] &&
  at_arity (n_st (mk_st s_lift false 3 3)) (sig (every_sig n_st n_cell)) = true.
Proof. vm_compute. reflexivity. Qed.
(* κ needs the move: r ▹ p does not have the ends of h ◃ g *)
Example kappa_moved : let H := comma_over (v 0) (v 1) (v 2) in let ha := comp (v 3) H (v 4) (v 0) (co_a (v 0) (v 1) (v 2)) in
  let hb := comp (v 3) H (v 4) (v 0) (co_b (v 0) (v 1) (v 2)) in
  let hg := lwhisk n_cell (v 3) H (v 4) (v 1) (comp H (v 0) (co_a (v 0) (v 1) (v 2)) (v 1) (v 2)) (comp H (v 0) (co_b (v 0) (v 1) (v 2)) (v 1) (v 2)) (co_cell (v 0) (v 1) (v 2)) in
  let E5 := fold_left extend [star; star; ar 0 1; star; arr star (v 3) H; arr (arr star (v 3) (v 0)) ha hb] empty in
  match infer name T (check_premises name T 60) E5 hg with Some A => negb (checks E5 (rwhisk n_cell (v 3) (v 0) (v 1) (v 2) ha hb (v 5)) A) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

(* (5) over the prefix of Img(g), with d at 7 and o_d at 8: e at 9 and o_e at 10. The left side of
   o_e is the cell over L that the kernel computes; the signature (d, o_d, e, o_e) is a first
   signature over L, and Img(g) is formed *)
Definition Ee := fold_left extend [e_entry n_st n_cell X L p 7; e_over n_st n_cell X L p 7] Ed.
Example e_over_left : over_map n_cell (e_entry n_st n_cell X L p 7) (v 9) p L =
  match e_over n_st n_cell X L p 7 with eqv _ l _ => Some l | _ => None end.
Proof. vm_compute. reflexivity. Qed.
Example e_signature : ctx_ok Ee && signature (K := name) n_st n_cell bare_same Kernel.multimap true 3 Ee && at_arity (n_st (mk_st s_form true 3 3)) (sig Ee) = true.
Proof. vm_compute. reflexivity. Qed.
(* e alone, without its cell over L, is refused *)
Example e_uncovered : signature (K := name) n_st n_cell bare_same Kernel.multimap true 3 (extend Ed (e_entry n_st n_cell X L p 7)) = false.
Proof. vm_compute. reflexivity. Qed.

(* E with a, b, γ of X ↓ X as parameters, in place of a former inside it, is no source of e: the
   arguments of a former are leaves, and generator terms are not. 0 X, 1 B, 2 p, 3 H, 4 a, 5 b,
   6 γ, 7 W, 8 h, 9 r, 10 κ *)
Definition every_sig7 : Ctx name :=
  let ap := comp (v 3) (v 0) (v 4) (v 1) (v 2) in let bp := comp (v 3) (v 0) (v 5) (v 1) (v 2) in
  let ha := comp (v 7) (v 3) (v 8) (v 0) (v 4) in let hb := comp (v 7) (v 3) (v 8) (v 0) (v 5) in
  ctx [star; star; ar 0 1; star; ar 3 0; ar 3 0; arr (ar 3 1) ap bp; star; ar 7 3; arr (ar 7 0) ha hb;
       eqv (arr (ar 7 1) (comp (v 7) (v 0) ha (v 1) (v 2)) (comp (v 7) (v 0) hb (v 1) (v 2)))
           (moved_whisker n_cell (v 7) (v 3) (v 0) (v 1) (v 8) (v 4) (v 5) (v 2) (v 6)) (rwhisk n_cell (v 7) (v 0) (v 1) (v 2) ha hb (v 9))].
Definition e7 k i := at_head n_st k false 7 i (d_ctx every_sig7 [] d_nil) (subs [X; L; p; comma_over X L p; co_a X L p; co_b X L p; co_cell X L p]).
Definition e7_entry : Ty name := let E := e7 s_form 7 in let H := comma_over X L p in
  eqv (arr (arr star E X) (comp E H (e7 s_gen 8) X (co_a X L p)) (comp E H (e7 s_gen 8) X (co_b X L p)))
      (lwhisk n_cell E H (e7 s_gen 8) X (co_a X L p) (co_b X L p) (v 7)) (e7 s_gen 9).
Example e_source_params_refused : ctx_ok every_sig7 && signature (K := name) n_st n_cell bare_same Kernel.multimap false 7 every_sig7 &&
  ctx_ok (extend Ed e7_entry) && negb (Structures.entry_ok n_st bare_same Kernel.multimap true 3 (extend Ed e7_entry) e7_entry)
  && negb (covariant_entry n_st bare_same Kernel.multimap 3 (extend Ed e7_entry) e7_entry) = true.
Proof. vm_compute. reflexivity. Qed.
