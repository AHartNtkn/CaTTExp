(* Examples of Core/StructuresExamples.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractInduction Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Kernel.
From CaTTExp Require Core.FibData.
Import ListNotations.
From CaTTExp Require Import Core.StructuresExamples.
Local Abbreviation rows := (term_rows name T).

Example nat_formed : checks P1 U star = true.
Proof. vm_compute. reflexivity. Qed.
Example zero_typed : checks P1 zero (arr star (var 0) U) = true.
Proof. vm_compute. reflexivity. Qed.
Example succ_typed : checks P1 succ (arr star U U) = true.
Proof. vm_compute. reflexivity. Qed.
Example lift_typed : checks Enat lift (arr star U (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* The lift cell at z : P → X, by hand: (ι_z)⟨[σ]⟩ ≡ z, with ⟨[σ]⟩ (nat) over the prefix
   (P, X) at C_z = P → B *)
Example lift_zero : checks Enat (hd s_lift_cell true 1 2 Enat (ids 4))
  (eqv (arr star (var 0) (var 1))
     (former (nat_ 1) (cix (ctx [star; star]) (arr star (var 0) (var 2))) (subs [var 0; U; var 1; lift; zero]))
     (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
(* At s : X → X: (1 ; ι_s)⟨[σ]⟩ ≡ [σ] ; s *)
Example lift_succ : at_row (lc true 1 3) (sig Enat) Enat (ids 4) = true.
Proof. vm_compute. reflexivity. Qed.
Example whisker_typed : checks (over eqv) whisker moved = true.
Proof. vm_compute. reflexivity. Qed.
Example whisker_arrow : checks (over arr_last) (var 1) (arr star (var 0) U) && negb (checks (over arr_last) whisker moved) = true.
Proof. vm_compute. reflexivity. Qed.
(* The context of (nat) at ℕ: P, σ, τ, h with h_z : σ_z⟨h⟩ ≡ τ_z and
   h_s : (1 ; σ_s)⟨h⟩ ≡ h ; τ_s *)
Example nat_context : ctx_ok (ncx 1 Enat 4) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_PB : at_arity (nat_ 1) (cix Enat CPB) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_beta_PB : at_arity (natb 1) (cix Enat CPB) = true.
Proof. vm_compute. reflexivity. Qed.
(* The (nat-β) cell is p⟨1⟩ ≡ p, not ≡ another map of the same type *)
Example nat_beta_wrong_p : match rows (natb 1) (cix Enat CPB) with
  | Some r => checks (arity r) (former (natb 1) (cix Enat CPB) (ids 5))
                (match result r with eqv B t _ => eqv B t (var 2) | A => A end) = false | None => False end.
Proof. vm_compute. reflexivity. Qed.
(* Refused: a source that moves, and a target that is an operation of τ or h_X *)
Example nat_moving_source : rows (nat_ 1) (cix Enat (arr star (var 4) (var 4))) = None.
Proof. vm_compute. reflexivity. Qed.
Example nat_target_operation : rows (nat_ 1) (cix Enat (arr star (var 0) (var 5))) = None.
Proof. vm_compute. reflexivity. Qed.
(* A target built from B by a former at an open parameter is covariant: here ℕ over B, the
   former U of Enat at its parameter, which occurs only in the source of z. A former at a
   parameter that is not open, which is where a flipped polarity as at C := (⊤ ▸ B\A) would
   come from, is refused: below, the parameter P of Epar is in the type of the parameter e.
   (The argument at e is then not over Γ either, which alone would refuse it: an argument
   over Γ cannot be given at a parameter typed by P once B stands at P.) *)
Example nat_target_former : at_arity (nat_ 1) (cix Enat (arr star (var 0) (hd s_form true 1 1 Enat (subs [var 4])))) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_target_fixed_place : rows (nat_ 1) (cix Enat (arr star (var 0) (hd s_form true 2 2 Epar (subs [var 4; one (var 4)])))) = None.
Proof. vm_compute. reflexivity. Qed.
Example nat_framed : at_arity (nat_ 1) (framed_ix [var 0] (arr star (var 1) (var 5))) && at_arity (natb 1) (framed_ix [var 0] (arr star (var 1) (var 5))) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_framed_moving_source : rows (nat_ 1) (framed_ix [var 0] (arr star (var 5) (var 5))) = None.
Proof. vm_compute. reflexivity. Qed.
Example nat_wrong_frame : at_arity (nat_ 1) (framed_ix [unit_ star (var 0)] (arr star (var 1) (var 5))) = false.
Proof. vm_compute. reflexivity. Qed.
(* A frame (Y) with fewer entries than Γ = (P, P′), at g = (Y, Y): both carriers of τ may be the
   target of C *)
Example nat_small_frame : map (fun i => at_arity (nat_ 2) (d_ctx (ctx [star; star; star; star]) [] (d_ctx (ctx [star]) [] (d_sub (subs [var 0; var 0]) (d_ty (arr star (var i) (var (i + 2))) d_nil))))) [1; 2] = [true; true].
Proof. vm_compute. reflexivity. Qed.
(* (nat) has one name: the flag is `first` *)
Example nat_one_name : rows (n_st (mk_st s_nat false 1 0)) (cix Enat CPB) = None.
Proof. vm_compute. reflexivity. Qed.
Example prod_formed : checks AB Pr star = true.
Proof. vm_compute. reflexivity. Qed.
Example fst_typed : checks AB fst_ (arr star Pr (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example pair_typed : checks Eprod pair (arr star (var 2) Pr) = true.
Proof. vm_compute. reflexivity. Qed.
(* p ≡ ⟨p, p'⟩ ; fst, now (1 ; p)⟨⟨p, p'⟩⟩ ≡ ⟨p, p'⟩ ; fst *)
Example pair_fst : at_row (lc false 2 3) (sig Eprod) Eprod (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
(* (form) is at sorts only, and (gen) at operations only *)
Example form_not_at_op : rows (n_st (mk_st s_form true 1 2)) (d_ctx Enat [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example gen_not_at_sort : rows (n_st (mk_st s_gen true 1 1)) (d_ctx Enat [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_first_into_object : rows (n_st (mk_st s_form true 2 2)) (d_ctx Ebase [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_first_gen_into_object : rows (n_st (mk_st s_gen true 2 4)) (d_ctx Ebase [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example first_from_former : at_arity (n_st (mk_st s_form true 1 1)) (d_ctx Egram [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Example no_last_from_former : rows (n_st (mk_st s_form false 1 1)) (d_ctx Egram [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example nat_from_former : at_arity (nat_ 1) (cix Egram (arr star (var 0) (var 3))) = true.
Proof. vm_compute. reflexivity. Qed.
Example first_from_former_at_entry : at_arity (n_st (mk_st s_form true 1 1)) (d_ctx Egram' [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Example nat_from_former_at_entry : at_arity (nat_ 1) (cix Egram' (arr star (var 0) (var 4))) = true.
Proof. vm_compute. reflexivity. Qed.
Example no_last_from_former_at_entry : rows (n_st (mk_st s_form false 1 1)) (d_ctx Egram' [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example hom_formed : at_arity (n_st (mk_st s_form false 2 2)) (d_ctx Ehom [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Example first_from_hom_at_values : at_arity (n_st (mk_st s_form true 1 1)) (d_ctx (from_hom 0 1) [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Example exp_context : ctx_ok Eexp = true.
Proof. vm_compute. reflexivity. Qed.
Example no_first_outside_grammar : rows (n_st (mk_st s_form true 1 1)) (d_ctx Eexp [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_last_outside_grammar : rows (n_st (mk_st s_form false 1 1)) (d_ctx Eexp [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_nat_outside_grammar : rows (nat_ 1) (cix Eexp (arr star (var 0) (var 3))) = None.
Proof. vm_compute. reflexivity. Qed.
(* X over the object P alone: the first structure is the first object over P *)
Example first_p : at_arity (n_st (mk_st s_form true 1 1)) (d_ctx Ep [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
(* The sides of the lift cells are ordered *)
Example lift_zero_sides : swapped (lc true 1 2) (sig Enat) Enat.
Proof. vm_compute. reflexivity. Qed.
Example interval_formed : checks P1 Ui star = true.
Proof. vm_compute. reflexivity. Qed.
Example interval_cell_typed : checks P1 ur (arr (arr star (var 0) Ui) ua ub) = true.
Proof. vm_compute. reflexivity. Qed.
Example interval_lift_r : at_row (lc true 1 4) (sig Er) Er (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example interval_nat_context : ctx_ok (ncx 1 Er 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example interval_nat_r : at_arity (nat_ 1) (nat_head 1 Er 4 rty) = true.
Proof. vm_compute. reflexivity. Qed.
Example interval_nat_beta_r : at_arity (natb 1) (nat_head 1 Er 4 rty) = true.
Proof. vm_compute. reflexivity. Qed.
Example path_cell_typed : checks P1 pr (eqv (arr star Pa (var 0)) pa pb) = true.
Proof. vm_compute. reflexivity. Qed.
Example path_lift_r : at_row (lc false 1 4) (sig Ep2) Ep2 (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example path_lift_r_sides : swapped (lc false 1 4) (sig Ep2) Ep2.
Proof. vm_compute. reflexivity. Qed.
Example unit_end_formed : at_row (n_st (mk_st s_form true 1 1)) (sig Eunit) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_end_lift_r : at_row (lc true 1 4) (sig Eunit) Eunit (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_end_nat_beta : at_arity (natb 1) (nat_head 1 Eunit 4 (arr (ar 1 1) (one (var 1)) (var 3))) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_end_lift_cell : at_row (lc true 1 4) (sig Ec) Ec (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_end_nat : at_arity (nat_ 1) (nat_head 1 Ec 4 rEc) = true.
Proof. vm_compute. reflexivity. Qed.
Example comma_formed : at_row (n_st (mk_st s_form false 3 3)) (d_ctx El [] d_nil) (ctx [star; star; ar 0 1]) (ids 3) = true.
Proof. vm_compute. reflexivity. Qed.
Example comma_lift_cell : at_row (lc false 3 6) (sig El) El (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example comma_nat_beta_r : at_arity (natb 3) (nat_head 3 El 6 rEl) = true.
Proof. vm_compute. reflexivity. Qed.
Example swap_context : ctx_ok (ncx 1 Efg 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example swap_lift_r : at_row (lc true 1 4) (sig Efg) Efg (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example swap_nat_r : at_arity (nat_ 1) (nat_head 1 Efg 4 (arr (ar 1 1) fg gf)) = true.
Proof. vm_compute. reflexivity. Qed.
Example swap_lift_r_sides : swapped (lc true 1 4) (sig Efg) Efg.
Proof. vm_compute. reflexivity. Qed.
Example globe_formed : at_row (n_st (mk_st s_form true 1 1)) (d_ctx E3 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_gen_G : at_row (n_st (mk_st s_gen true 1 6)) (d_ctx E3 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
(* The lift cell at G: (1 ◃ υ_G)⟨[σ]⟩ ≡ [σ] ◃ G *)
Example globe_lift_G : at_row (n_st (mk_st s_lift_cell true 1 6)) (d_ctx E3 [] d_nil) E3 (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_context : ctx_ok (ncx 1 E3 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_nat_beta_G : at_arity (natb 1) (nat_head 1 E3 6 G3) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe_lift_G_sides : swapped (lc true 1 6) (sig E3) E3.
Proof. vm_compute. reflexivity. Qed.
Example pglobe_formed : at_row (n_st (mk_st s_form false 1 1)) (d_ctx Ep3 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe_lift_G : at_row (n_st (mk_st s_lift_cell false 1 6)) (d_ctx Ep3 [] d_nil) Ep3 (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe_nat_beta_G : at_arity (natb 1) (nat_head 1 Ep3 6 (eqv p2 (var 4) (var 5))) = true.
Proof. vm_compute. reflexivity. Qed.
Example mixed_globe_refused : rows (n_st (mk_st s_form false 1 1)) (d_ctx Em3 [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example mixed_globe_no_context : ctx_ok Em3 = false.
Proof. vm_compute. reflexivity. Qed.
Example no_whiskN_mixed : match whiskN (K := name) n_cell [false; true] (var 0) (var 1) (var 2) (var 3) [(var 4, var 5); (var 6, var 7)] (var 8) with
  | coh _ _ _ => True | _ => False end.
Proof. vm_compute. exact I. Qed.
Example globe4_formed : at_row (n_st (mk_st s_form true 1 1)) (d_ctx E4 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe4_gen_top : at_row (n_st (mk_st s_gen true 1 8)) (d_ctx E4 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe4_lift_top : at_row (n_st (mk_st s_lift_cell true 1 8)) (d_ctx E4 [] d_nil) E4 (ids 9) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe4_context : ctx_ok (ncx 1 E4 9) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe4_nat_beta_top : at_arity (natb 1) (nat_head 1 E4 8 r4) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe5_lift_top : at_row (n_st (mk_st s_lift_cell true 1 10)) (d_ctx E5 [] d_nil) E5 (ids 11) = true.
Proof. vm_compute. reflexivity. Qed.
Example globe5_nat_beta_top : at_arity (natb 1) (nat_head 1 E5 10 r5) = true.
Proof. vm_compute. reflexivity. Qed.
Example trunc4_formed : at_row (n_st (mk_st s_form true 1 1)) (d_ctx Et4 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example trunc4_lift_top : at_row (n_st (mk_st s_lift_cell true 1 8)) (d_ctx Et4 [] d_nil) Et4 (ids 9) = true.
Proof. vm_compute. reflexivity. Qed.
Example trunc4_nat_beta_top : at_arity (natb 1) (nat_head 1 Et4 8 (eqv r3 (var 6) (var 7))) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe4_formed : at_row (n_st (mk_st s_form false 1 1)) (d_ctx Ep4 [] d_nil) P1 (ids 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example pglobe4_lift_top : at_row (n_st (mk_st s_lift_cell false 1 8)) (d_ctx Ep4 [] d_nil) Ep4 (ids 9) = true.
Proof. vm_compute. reflexivity. Qed.
Example mixed_globe4_refused : rows (n_st (mk_st s_form true 1 1)) (d_ctx Em4 [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
Example identity_end_G : at_row (lc true 1 4) (sig Eid) Eid (ids 5) = true.
Proof. vm_compute. reflexivity. Qed.
Example hcomp_context : ctx_ok (ncx 1 EG 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example hcomp_lift_G : at_row (lc true 1 6) (sig EG) EG (ids 7) = true.
Proof. vm_compute. reflexivity. Qed.
Example hcomp_nat_beta_G : at_arity (natb 1) (nat_head 1 EG 6 (arr (arr (ar 1 1) fg fg) ab ab)) = true.
Proof. vm_compute. reflexivity. Qed.
Example Q_signature : signature n_st n_cell bare_same Kernel.multimap false 7 Q = true.
Proof. vm_compute. reflexivity. Qed.
Example Q_context : ctx_ok (ncx 7 Q 13) = true.
Proof. vm_compute. reflexivity. Qed.
Example Q_lift_cells : map (fun i => at_row (lc false 7 i) (sig Q) Q (ids 13)) [8; 9; 10; 11; 12] = [true; true; true; true; true].
Proof. vm_compute. reflexivity. Qed.
Example Q_nat_beta_r : at_arity (natb 7) (nat_head 7 Q 12 rQ) = true.
Proof. vm_compute. reflexivity. Qed.
Example usual_zero : checks Enat (usual true 1 2 (sig Enat))
  (eqv (arr star (var 0) (var 1)) (comp (var 0) U zero (var 1) lift) (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example usual_succ : checks Enat (usual true 1 3 (sig Enat))
  (eqv (arr star U (var 1)) (comp U U succ (var 1) lift) (comp U (var 1) lift (var 1) (var 3))) = true.
Proof. vm_compute. reflexivity. Qed.
Example usual_fst : checks Eprod (usual false 2 3 (sig Eprod))
  (eqv (arr star (var 2) (var 0)) (var 3) (comp (var 2) Pr pair (var 0) fst_)) = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_beta_row : at_arity (n_st (mk_st s_unit_beta true 1 0)) uix = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_at_s : at_arity (n_st (mk_st s_unit true 1 0)) (d_ctx Enat [] (d_ty Cs d_nil)) = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_last : at_arity (n_st (mk_st s_unit false 2 0)) (d_ctx Eprod [] (d_ty Cp d_nil)) = true.
Proof. vm_compute. reflexivity. Qed.
(* the old row's name, at a carrier with the signature as index, is gone *)
Example no_old_unit : rows (n_st (mk_st s_unit true 1 1)) (sig Enat) = None.
Proof. vm_compute. reflexivity. Qed.
Example open_end_refused : ctx_ok Eend = true /\ rows (n_st (mk_st s_form true 1 1)) (sig Eend) = None.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example equivalence_refused :
  nat_at 0 (ctx [star]) (eqv star (var 0) (var 1)) = None /\
  nat_at 1 (ctx [star; star]) (eqv star (var 0) (var 2)) = None /\
  nat_at 0 (ctx [star]) (eqv (eqv star (var 0) (var 1)) (var 2) (var 2)) = None.
Proof. vm_compute. repeat split; reflexivity. Qed.
Example map_allowed : match nat_at 0 (ctx [star]) (arr star (var 0) (var 1)) with Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
