(* Where the D-images of the structure formers need a move (S129, notes/structures-duality-d.md
   §3). [svD M k ix] says whether the row of k at ix exists, and whether
   map_tm M (k at ix over its arity) has the type map_ty M (result) in map_ctx M (arity): that
   is D preserving typing at that row. [DN] is D with the images without moves: (nat), (unit)
   at the dual index with components inverted, the others inverted as a whole when their result
   is a cell between maps. Over the rows of (nat), (nat-β), (unit), (unit-β) and the lift
   cells of first structures checked in Core/StructuresExamples.v (29 rows), this works exactly
   at (nat), at (unit) at C := [τ]_X ≡ h_X over ℕ and at C := h_X ≡ [τ]_X over A × B, and at
   the lift cell at z; every other of these rows needs a move. Of the lift cells of last
   structures, it works at two of nine ([last_lift_cells]). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.StructureNames Core.Structures Core.Kernel Core.Contract Core.ContractDual Core.TurnTwice Core.StructuresExamples Core.StructuresDualExamples Core.StructuresDualBeta Core.StructuresDualNatBeta.
Import ListNotations.
Open Scope bool_scope.
Definition naive (k : name) (ix : Data name) : Tm name :=
  match term_rows name T k ix with
  | Some r => let n := len (arity r) in
     match k with structure b => match s_kind b with
      | s_nat | s_unit => former k ix (inv_at (arity r))
      | s_lift_cell | s_nat_beta | s_unit_beta => match result r with eqv (arr star x y) a c => invm x y a c (former k ix (ids n)) | _ => former k ix (ids n) end
      | _ => former k ix (ids n) end | _ => dflt end
  | None => dflt end.
Definition imgN (k : name) (ix0 ix : Data name) : option (nat * Tm name) :=
  match k, term_rows name T k ix with
  | structure b, Some r => Some (len (arity r), naive k ix) | _, _ => None end.
Definition DN := dual n_cell T name_of imgN.
Definition svD (M : @table_map name name) k ix := match term_rows name T k ix with
  | Some r => (true, checks (map_ctx M (arity r)) (map_tm M (former k ix (ids (len (arity r))))) (map_ty M (result r)))
  | None => (false, false) end.
(* (nat) at its seven indexes, and (unit) at two. At each, the image is the former at the dual index with its
   components inverted ([naive], with the ends read after the earlier inversions). *)
(* the small frame [Y, Y] of nat_small_frame in Core/StructuresExamples.v *)
Definition sf i := d_ctx (ctx [star; star; star; star]) [] (d_ctx (ctx [star]) [] (d_sub (subs [var 0; var 0]) (d_ty (arr star (var i) (var (i + 2))) d_nil))).
Definition Linv := [ (nat_ 1, cix Enat CPB); (nat_ 1, framed_ix [var 0] (arr star (var 1) (var 5)));
 (nat_ 1, nat_head 1 Er 4 rty); (nat_ 1, nat_head 1 Ec 4 rEc); (nat_ 1, nat_head 1 Efg 4 (arr (ar 1 1) fg gf));
 (n_st (mk_st s_unit true 1 0), StructuresExamples.uix); (n_st (mk_st s_unit false 2 0), d_ctx Eprod [] (d_ty Cp d_nil)); (nat_ 2, sf 1); (nat_ 2, sf 2)].
Example inverted_rows : map (fun p => svD DN (fst p) (snd p)) Linv = repeat (true, true) 9.
Proof. vm_compute. reflexivity. Qed.
(* the lift cell at z: no component that D changes, and inv(F′) is its image *)
Example lift_z_row : svD DN (lc true 1 2) (sig Enat) = (true, true). Proof. vm_compute. reflexivity. Qed.
(* Rows that need a move: (nat-β), (unit-β), the lift cells at s-like operations, and (unit) at
   C := the type of the lift cell at s, although no lift cell at an s-like operation occurs in
   that row: its index has (nat), whose image D(t) differs from t′. Without the move the image does not have the dual type at any of them. *)
Definition Lmv := [ (natb 1, cix Enat CPB); (natb 1, framed_ix [var 0] (arr star (var 1) (var 5)));
 (natb 1, nat_head 1 Er 4 rty); (natb 1, nat_head 1 Eunit 4 (arr (ar 1 1) (one (var 1)) (var 3)));
 (natb 3, nat_head 3 El 6 rEl); (natb 1, nat_head 1 E3 6 G3); (natb 1, nat_head 1 Ep3 6 (eqv p2 (var 4) (var 5)));
 (natb 1, nat_head 1 EG 6 (arr (arr (ar 1 1) fg fg) ab ab)); (natb 7, nat_head 7 Q 12 rQ);
 (n_st (mk_st s_unit_beta true 1 0), StructuresExamples.uix); (lc true 1 3, sig Enat); (lc true 1 4, sig Er); (lc true 1 6, sig E3);
 (n_st (mk_st s_unit true 1 0), d_ctx Enat [] (d_ty Cs d_nil));
 (lc true 1 4, sig Eunit); (lc true 1 4, sig Ec); (lc true 1 4, sig Efg); (lc true 1 4, sig Eid); (lc true 1 6, sig EG)].
Example unmoved_rows_wrong : map (fun p => svD DN (fst p) (snd p)) Lmv = repeat (true, false) 19.
Proof. vm_compute. reflexivity. Qed.
(* the move of Core/StructuresDualNatBeta.v ([D4], specific to (nat) at one index) fixes only
   the lift cell at s of ℕ *)
Example D4_rows : map (fun p => snd (svD D4 (fst p) (snd p))) Lmv = [false; false; false; false; false; false; false; false; false; false; true; false; false; false; false; false; false; false; false].
Proof. vm_compute. reflexivity. Qed.
(* the dual arities there are well formed, so the refusals are of the type *)
Example Lmv_ctx_ok : forallb (fun p => match term_rows name T (fst p) (snd p) with Some r => ctx_ok (map_ctx DN (arity r)) | None => false end) Lmv = true.
Proof. vm_compute. reflexivity. Qed.
(* Up to six move-free candidates at the dual index (they coincide at many rows: inv_at changes
   nothing without ≡ components, and the wrappers apply only at results of their shape): the former with the identity or with inverted
   components, bare, turned as a whole (turn_cell, at any dimension) or inverted as a whole
   (invm, at cells between maps). None has the dual type at a row of Lmv; at the lift cell at z
   and at (nat) the expected candidates do. *)
Definition candidates (p : name * Data name) : list bool :=
  let k := fst p in let ix := snd p in
  match term_rows name T k ix with None => [] | Some r =>
  let G := map_ctx DN (arity r) in let tgt := map_ty DN (result r) in let dix := map_data DN ix in
  match term_rows name T k dix with None => [] | Some rd =>
  let n := len (arity r) in
  let c1 := former k dix (ids n) in let c2 := former k dix (inv_at (arity r)) in
  let tw t := match result rd with eqv A a b => turn_cell n_cell A a b t | _ => t end in
  let iv t := match result rd with eqv (arr star x y) a c => invm x y a c t | _ => t end in
  map (fun t => checks G t tgt) [c1; c2; tw c1; tw c2; iv c1; iv c2] end end.
Example move_free_wrong : map candidates Lmv = repeat (repeat false 6) 19.
Proof. vm_compute. reflexivity. Qed.
Example move_free_sane : map candidates [(lc true 1 2, sig Enat); (nat_ 1, cix Enat CPB)] = [[false; false; true; true; true; true]; [false; true; false; true; false; true]].
Proof. vm_compute. reflexivity. Qed.
(* Outside the rows of Core/StructuresExamples.v: (nat-β) at q = 2 at the small frame needs no
   move, so (nat-β) does not need one at every index. *)
Example natb_small_frame : map (fun i => svD DN (natb 2) (sf i)) [1; 2] = [(true, true); (true, true)].
Proof. vm_compute. reflexivity. Qed.
(* Lift cells of last structures: at fst of A × B and at the first lift cell of Q the image
   without a move has the dual type; at the others it does not. *)
Definition Llast := [(lc false 2 3, sig Eprod); (lc false 7 8, sig Q); (lc false 1 4, sig Ep2); (lc false 3 6, sig El);
 (lc false 1 6, sig Ep3); (lc false 7 9, sig Q); (lc false 7 10, sig Q); (lc false 7 11, sig Q); (lc false 7 12, sig Q)].
Example last_lift_cells : map (fun p => svD DN (fst p) (snd p)) Llast = (true, true) :: (true, true) :: repeat (true, false) 7.
Proof. vm_compute. reflexivity. Qed.
