From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks DesArity DesHeads Kernel.Names
  Kernel.Marks Kernel.Typing Naturality.Glue Naturality.DimOne Naturality.Lid.
Import ListNotations.

(* The triangle cell τ : u ; λ′ ≅ ρ ; u (notes/mark-schemes.md §9.6, "Inverse
   data"), as a term of the kernel with (DES).

   u⁻ is the right inverse of u, ρ : u ; u⁻ ⇛ 1 its cancellation, and
   λ′ : u⁻ ; u ⇛ 1 is built from ρ and the cancellation σ : u⁻ ; w ⇛ 1 of a
   right inverse w of u⁻ ([cancel]). Then u ; λ′ and ρ ; u agree up to
   associators and unit laws. The proof moves ρ to the front by
   interchange (κ: (u ; u⁻) ; ρ against ρ ; (u ; u⁻)) and cancels σ⁻ against σ.

   The first half is a small rewriting tool. A vertical composite of 2-cells is
   a list. [apply_at] replaces a part of the list along a 3-cell, and [by_coh]
   gives that 3-cell when it is a coherence, from the two pastings as functions
   of the cells in them. Nothing is proved about the tool. The checker is run
   on the terms that it makes (LidTwo.v). *)
Local Notation K := kernel_name.
Local Notation "a ∗ b" := (cc 0 a b) (at level 40, left associativity).

(* A pasting context with one column per arrow; a column is a 1-cell followed
   by 2-cells composed vertically. *)
Record column := { top_edge : cell; faces : list cell }.
Definition plain c := {| top_edge := c; faces := [] |}.
Definition face c := {| top_edge := (from c, base c); faces := [c] |}.
Definition stack cs := {| top_edge := (from (hd (var 0, star) cs), base (hd (var 0, star) cs)); faces := cs |}.
Definition edges (c : column) := top_edge c :: map (fun f => (to f, base f)) (faces c).

Definition env := ((nat -> nat -> cell) * (nat -> nat -> cell))%type.
Definition concrete (cols : list column) : env :=
  let col i := nth i cols (plain (var 0, star)) in
  (fun i j => nth j (edges (col i)) (var 0, star), fun i j => nth j (faces (col i)) (var 0, star)).

(* The generic context, its variables as cells, and the arguments *)
Fixpoint faces_ctx (G : Ctx K) (B : Ty K) (last : nat) (n : nat) : Ctx K * (list cell * list cell) :=
  match n with
  | 0 => (G, ([], []))
  | S m =>
      let e := len G in
      let F := arr B (var last) (var e) in
      let '(D, (es, fs)) := faces_ctx (extend (extend G B) F) B e m in
      (D, ((var e, B) :: es, (var (S e), F) :: fs))
  end.
Fixpoint columns_ctx (G : Ctx K) (x : nat) (cols : list column) : Ctx K * (list (list cell) * list (list cell)) :=
  match cols with
  | [] => (G, ([], []))
  | c :: rest =>
      let y := len G in
      let B := arr star (var x) (var y) in
      let '(D, (es, fs)) := faces_ctx (extend (extend G star) B) B (S y) (length (faces c)) in
      let '(E, (ess, fss)) := columns_ctx D y rest in
      (E, (((var (S y), B) :: es) :: ess, fs :: fss))
  end.
Definition column_args (c : column) : list (Tm K) :=
  to (top_edge c) :: fst (top_edge c) :: flat_map (fun f => [to f; fst f]) (faces c).

Definition whole (cs : list cell) : cell := match cs with [] => (var 0, star) | c :: rest => pasted c rest end.

(* The coherence between two pastings of the same columns. A pasting is a list
   of 2-cells to compose vertically, given for any cells in the columns. *)
Definition by_coh (cols : list column) (S T : env -> list cell) : cell * list cell :=
  let '(D, (es, fs)) := columns_ctx (extend empty star) 0 cols in
  let vars : env := (fun i j => nth j (nth i es []) (var 0, star), fun i j => nth j (nth i fs []) (var 0, star)) in
  let args := of_list sub_empty (from (top_edge (hd (plain (var 0, star)) cols)) :: flat_map column_args cols) in
  let here := concrete cols in
  ((coh D (arr (snd (whole (S vars))) (fst (whole (S vars))) (fst (whole (T vars)))) args,
    arr (snd (whole (S here))) (fst (whole (S here))) (fst (whole (T here)))), T here).

(* Rewriting a vertical composite: replace the [n] cells after the first [pre]
   by the target of a 3-cell. *)
Definition state := (list cell * list cell)%type.   (* the 2-cells now, and the 3-cells so far *)
Definition start (cs : list cell) : state := (cs, []).
Definition grouped (pre n : nat) (cs : list cell) : cell :=
  let mid := whole (firstn n (skipn pre cs)) in
  let left := match pre with 0 => mid | _ => cc 1 (whole (firstn pre cs)) mid end in
  match skipn (pre + n) cs with [] => left | post => cc 1 left (whole post) end.
Definition inside (pre n : nat) (cs : list cell) (theta : cell) : cell :=
  let left := match pre with 0 => theta | _ => cc 1 (whole (firstn pre cs)) theta end in
  match skipn (pre + n) cs with [] => left | post => cc 1 left (whole post) end.
Definition all_faces (n : nat) (e : env) := map (snd e 0) (seq 0 n).
Definition group pre n cs := fst (by_coh [stack cs] (fun e => all_faces (length cs) e)
  (fun e => [grouped pre n (all_faces (length cs) e)])).
Definition ungroup pre n cs := fst (by_coh [stack cs] (fun e => [grouped pre n (all_faces (length cs) e)])
  (fun e => all_faces (length cs) e)).
Definition apply_at (pre n : nat) (step : cell * list cell) (s : state) : state :=
  let '(cs, done) := s in
  let next := firstn pre cs ++ snd step ++ skipn (pre + n) cs in
  (next, done ++ [group pre n cs; inside pre n cs (fst step); ungroup pre (length (snd step)) next]).
Definition result (s : state) : cell :=
  match snd s with [] => (var 0, star) | c :: rest => fold_left (cc 2) rest c end.
Notation "s |> f" := (f s) (at level 60, only parsing).

Section Triangle.
Context (u : cell).
Let v := rinv u.
Let w := rinv v.
Let rho := rcancel u.          (* u ; v ⇛ 1 *)
Let sigma := rcancel v.        (* v ; w ⇛ 1 *)
Let sigma' := linv sigma.
Let x := from u.
Let y := to u.
Let one_x := ident (x, star).
Let one_y := ident (y, star).
Notation rb := rebracket.
Local Notation "! i" := (leaf i) (at level 5, format "! i").

(* λ′ with the second right inverse w: v ; u ⇛ (v ; u) ; (v ; w) ⇛ v ; ((u ; v) ; w) ⇛ v ; w ⇛ 1 *)
Definition steps : list cell :=
  [rb [v; u] (node !0 !1) (node (node !0 !1) (unit_at 2));
   (v ∗ u) ∗ sigma';
   rb [v; u; v; w] (node (node !0 !1) (node !2 !3)) (node !0 (node (node !1 !2) !3));
   v ∗ (rho ∗ w);
   rb [v; w] (node !0 (node (unit_at 1) !1)) (node !0 !1);
   sigma].
Definition cancel : cell := whole steps.

(* Unit laws, as 2-cells *)
Definition runit (f : cell) := rb [f] (node !0 (unit_at 1)) !0.
Definition lunit (f : cell) := rb [f] (node (unit_at 0) !0) !0.
Definition add_unit (c : cell) : cell * list cell :=
  by_coh [stack [c]] (fun e => [snd e 0 0]) (fun e => [snd e 0 0; ident (fst e 0 1)]).
Definition drop_unit (c : cell) : cell * list cell :=
  by_coh [stack [c]] (fun e => [snd e 0 0; ident (fst e 0 1)]) (fun e => [snd e 0 0]).

(* The coherence between the two unit laws at an identity *)
Definition unit_swap : cell * list cell :=
  let one : cell := ident (var 0, star) in
  let conc c := (subst_tm K (fst c) (sub_extend sub_empty x), subst_ty (snd c) (sub_extend sub_empty x)) in
  let A := snd (runit one) in
  (conc (coh (extend empty star) (arr A (fst (runit one)) (fst (lunit one))) (sub_extend sub_empty (var 0)),
     arr A (fst (runit one)) (fst (lunit one))), [lunit one_x]).

(* κ : (u ; v) ; ρ and ρ ; (u ; v) agree, up to the unit laws. Both followed by
   ρ agree by interchange, and ρ is cancelled. *)
Definition kappa : state :=
  let uv := u ∗ v in
  start [uv ∗ rho; runit uv]
  |> apply_at 1 1 (add_unit (runit uv))
  |> apply_at 2 1 (linv (rcancel rho), [rho; rinv rho])
  |> apply_at 1 2 (by_coh [face rho]
       (fun e => [runit (fst e 0 0); snd e 0 0])
       (fun e => [snd e 0 0 ∗ ident (to (fst e 0 0), star); runit (fst e 0 1)]))
  |> apply_at 0 2 (by_coh [face rho; face rho]
       (fun e => [fst e 0 0 ∗ snd e 1 0; snd e 0 0 ∗ fst e 1 1])
       (fun e => [snd e 0 0 ∗ fst e 1 0; fst e 0 1 ∗ snd e 1 0]))
  |> apply_at 2 1 unit_swap
  |> apply_at 1 2 (by_coh [face rho]
       (fun e => [ident (from (fst e 0 0), star) ∗ snd e 0 0; lunit (fst e 0 1)])
       (fun e => [lunit (fst e 0 0); snd e 0 0]))
  |> apply_at 2 2 (rcancel rho, [ident (from rho, base rho)])
  |> apply_at 1 2 (drop_unit (lunit uv)).

Definition a4 := node (node !0 !1) (node !2 !3).
Definition right4 := node !0 (node !1 (node !2 !3)).
Definition left4 := node (node (node !0 !1) !2) !3.
Definition middle4 := node (node !0 (node !1 !2)) !3.
Definition right3 := node !0 (node !1 !2).
Definition left3 := node (node !0 !1) !2.

Definition tau : state :=
  let uv := u ∗ v in
  start [u ∗ cancel]
  |> apply_at 0 1 (by_coh [plain u; stack steps]
       (fun e => [fst e 0 0 ∗ whole (map (snd e 1) (seq 0 6))])
       (fun e => map (fun i => fst e 0 0 ∗ snd e 1 i) (seq 0 6)))
  (* ρ out of its place in λ′ *)
  |> apply_at 3 1 (by_coh [plain u; plain v; face rho; plain w]
       (fun e => [fst e 0 0 ∗ (fst e 1 0 ∗ (snd e 2 0 ∗ fst e 3 0))])
       (fun e => [rb [fst e 0 0; fst e 1 0; fst e 2 0; fst e 3 0] right4 left4;
                  ((fst e 0 0 ∗ fst e 1 0) ∗ snd e 2 0) ∗ fst e 3 0;
                  rb [fst e 0 0; fst e 1 0; fst e 2 1; fst e 3 0] left4 right4]))
  |> apply_at 5 2 (by_coh [plain u; plain v; plain w]
       (fun e => let a i := fst e i 0 in
          [rb [a 0; a 1; ident (to (a 1), star); a 2] left4 right4;
           a 0 ∗ rb [a 1; a 2] (node !0 (node (unit_at 1) !1)) (node !0 !1)])
       (fun e => let a i := fst e i 0 in
          [runit (a 0 ∗ a 1) ∗ a 2; rb [a 0; a 1; a 2] left3 right3]))
  |> apply_at 4 2 (by_coh [stack [uv ∗ rho; runit uv]; plain w]
       (fun e => [snd e 0 0 ∗ fst e 1 0; snd e 0 1 ∗ fst e 1 0])
       (fun e => [cc 1 (snd e 0 0) (snd e 0 1) ∗ fst e 1 0]))
  |> apply_at 4 1 (result kappa ∗ w, [whole (fst kappa) ∗ w])
  |> apply_at 4 1 (by_coh [stack [rho ∗ uv; lunit uv]; plain w]
       (fun e => [cc 1 (snd e 0 0) (snd e 0 1) ∗ fst e 1 0])
       (fun e => [snd e 0 0 ∗ fst e 1 0; snd e 0 1 ∗ fst e 1 0]))
  (* σ⁻¹ out of its place *)
  |> apply_at 1 1 (by_coh [plain u; plain v; plain u; face sigma']
       (fun e => [fst e 0 0 ∗ ((fst e 1 0 ∗ fst e 2 0) ∗ snd e 3 0)])
       (fun e => [rb [fst e 0 0; fst e 1 0; fst e 2 0; fst e 3 0] (node !0 (node (node !1 !2) !3)) left4;
                  ((fst e 0 0 ∗ fst e 1 0) ∗ fst e 2 0) ∗ snd e 3 0;
                  rb [fst e 0 0; fst e 1 0; fst e 2 0; fst e 3 1] left4 (node !0 (node (node !1 !2) !3))]))
  |> apply_at 3 3 (by_coh [plain u; plain v; plain u; plain v; plain w]
       (fun e => let a i := fst e i 0 in
          [rb [a 0; a 1; a 2; a 3 ∗ a 4] left4 (node !0 (node (node !1 !2) !3));
           a 0 ∗ rb [a 1; a 2; a 3; a 4] a4 (node !0 (node (node !1 !2) !3));
           rb [a 0; a 1; a 2 ∗ a 3; a 4] right4 left4])
       (fun e => let a i := fst e i 0 in [rb [a 0 ∗ a 1; a 2; a 3; a 4] a4 middle4]))
  (* ρ first, then σ⁻¹ next to σ *)
  |> apply_at 3 2 (by_coh [face rho; plain u; plain v; plain w]
       (fun e => let a i := fst e i 0 in
          [rb [a 0; a 1; a 2; a 3] a4 middle4; (snd e 0 0 ∗ (a 1 ∗ a 2)) ∗ a 3])
       (fun e => let a i := fst e i 0 in
          [(snd e 0 0 ∗ a 1) ∗ (a 2 ∗ a 3); rb [fst e 0 1; a 1; a 2; a 3] a4 middle4]))
  |> apply_at 2 2 (by_coh [face rho; plain u; face sigma']
       (fun e => [(fst e 0 0 ∗ fst e 1 0) ∗ snd e 2 0; (snd e 0 0 ∗ fst e 1 0) ∗ fst e 2 1])
       (fun e => [(snd e 0 0 ∗ fst e 1 0) ∗ fst e 2 0; (fst e 0 1 ∗ fst e 1 0) ∗ snd e 2 0]))
  |> apply_at 4 3 (by_coh [plain u; plain v; plain w]
       (fun e => let a i := fst e i 0 in
          [rb [ident (from (a 0), star); a 0; a 1; a 2] a4 middle4;
           lunit (a 0 ∗ a 1) ∗ a 2; rb [a 0; a 1; a 2] left3 right3])
       (fun e => let a i := fst e i 0 in [lunit (a 0) ∗ (a 1 ∗ a 2)]))
  |> apply_at 3 2 (by_coh [plain u; face sigma']
       (fun e => [(ident (from (fst e 0 0), star) ∗ fst e 0 0) ∗ snd e 1 0; lunit (fst e 0 0) ∗ fst e 1 1])
       (fun e => [lunit (fst e 0 0) ∗ fst e 1 0; fst e 0 0 ∗ snd e 1 0]))
  |> apply_at 4 2 (by_coh [plain u; stack [sigma'; sigma]]
       (fun e => [fst e 0 0 ∗ snd e 1 0; fst e 0 0 ∗ snd e 1 1])
       (fun e => [fst e 0 0 ∗ cc 1 (snd e 1 0) (snd e 1 1)]))
  |> apply_at 4 1 (u ∗ lcancel sigma, [u ∗ ident one_y])
  |> apply_at 3 2 (by_coh [plain u; plain one_y]
       (fun e => [lunit (fst e 0 0) ∗ fst e 1 0; fst e 0 0 ∗ ident (fst e 1 0)])
       (fun e => [lunit (fst e 0 0) ∗ fst e 1 0]))
  (* the unit laws around ρ ; u *)
  |> apply_at 2 1 (by_coh [face rho; plain u]
       (fun e => [(snd e 0 0 ∗ fst e 1 0) ∗ ident (to (fst e 1 0), star)])
       (fun e => [runit (fst e 0 0 ∗ fst e 1 0); snd e 0 0 ∗ fst e 1 0;
                  rb [fst e 0 1 ∗ fst e 1 0] !0 (node !0 (unit_at 1))]))
  |> apply_at 0 3 (by_coh [plain u; plain v; plain u]
       (fun e => let a i := fst e i 0 in
          [a 0 ∗ rb [a 1; a 2] (node !0 !1) (node (node !0 !1) (unit_at 2));
           rb [a 0; a 1; a 2; ident (to (a 2), star)] (node !0 (node (node !1 !2) !3)) left4;
           runit ((a 0 ∗ a 1) ∗ a 2)])
       (fun e => let a i := fst e i 0 in [rb [a 0; a 1; a 2] right3 left3]))
  |> apply_at 2 2 (by_coh [plain u]
       (fun e => let a := fst e 0 0 in
          [rb [ident (from a, star) ∗ a] !0 (node !0 (unit_at 1)); lunit a ∗ ident (to a, star)])
       (fun e => [rb [fst e 0 0] (node (unit_at 0) !0) (node !0 (unit_at 1))])).
End Triangle.
