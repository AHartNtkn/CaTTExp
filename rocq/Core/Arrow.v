(* (arrow) of spec/kernel-summary.md §6, "Inputs beside the carrier": a cell
   between multimaps with the free arrow I := ⟦D¹⟧ as an input is given by its
   two ends and the cell between them.

     j = 0:  p, q : (X⃗, Y⃗ ▸ A),  r : p → q         ⟹  [p, q, r] : (X⃗, I, Y⃗ ▸ A)
     j ≥ 1:  s, t parallel (j−1)-cells between multimaps (X⃗, I, Y⃗ ▸ A),
             p : s[0] → t[0],  q : s[1] → t[1],  r : ∂ᵢ(s, t; p, q)
                                                  ⟹  [p, q, r] : s → t
             [p, q, r][0] ≡ p,  [p, q, r][1] ≡ q,  [p, q, r][i] ≡ r

   The case j = 0 is (shape) at k = 1 with inputs beside it, Core/ShapeInputs.v
   (sh_lift 1 a c, its cells sh_cell 1 a c e, and (unit), (unit-β)); nothing
   is added for it here.

   Here: the case j = 1. s, t : (X⃗, I, Y⃗ ▸ A); s[0], s[1] and s[i] are
   ShapeInputs' restrictions of s at the two points and at the arrow of I.
   For a cell c : s → t, c[0] and c[1] are coherences over the planar tree
   with c at the vertex and a point of I at the leaf below it (PlanarTree.v's
   vertex_case), [at_point].

   Orientation. Core has no gaps, and a cell c : s → t is read in the last
   gap: the interchange of cells between maps (Mix.v's gray at i and c) has
   the type c[0] ; t[i] → s[i] ; c[1]. So ∂ᵢ here is the sheet's square for that side, p ; t[i] → s[i] ; q
   (sheet §11, "The other side of I", the transposed square), with the
   composites Core/Cells.v's then_ of cells between multimaps (X⃗, Y⃗ ▸ A). The
   sheet's (arrow) is stated in the gap before I, s[i] ; q → p ; t[i]; that
   square is refused here (ArrowExamples' square_back_refused): with it, r and
   the interchange at [p, q, r] would give a square and its reverse, so at
   p, q identities every directed cell would be reversed (review of PR 3661;
   the defect without gaps is Core/GapDefect.v, open-issues S127).

   The term [p, q, r] displays ∂ᵢ as a type D over s, t, p, q, in its index
   (d_ty D d_nil), as a coherence carries its type (sheet §6, PR 3641).
   Rows: the lift [p, q, r] (ar_lift a c) and its cells at the two points,
   [p, q, r][0] ≡ p and [p, q, r][1] ≡ q (ar_cell a c 0, 1).
   Which D are accepted is restricted: the sheet accepts every D for which
   c[i] : D(s, t; c[0], c[1]) at the generic c is an operation of SC; here
   only D = the square above is accepted ([boundary_ok]). So the rows are a
   subset of the sheet's.

   Not here yet:
   - the cell [p, q, r][i] ≡ r: c[i] has a cell at each of two vertices of a
     planar tree, which PlanarTree.v accepts only from PR 3707 on;
   - (unit) and (unit-β) at j = 1, which contract (c, κ₀, κ₁, κᵢ);
   - j ≥ 2, where s and t are cells and ∂ᵢ is the Gray boundary of ∂(1, j);
   - gaps: the sheet's "in the gap after X⃗" is not read (Core has no gaps);
   - joining Core/Kernel.v. The rows have the form a former of the kernel
     provides (names with a sound equality, rows over any K given
     injections), and ArrowExamples.v checks them in a table of their own. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs.
Import ListNotations.

Inductive ar_name := ar_lift (a c : nat) | ar_cell (a c e : nat).
Definition ar_eqb x y := match x, y with
  | ar_lift a c, ar_lift a' c' => Nat.eqb a a' && Nat.eqb c c'
  | ar_cell a c e, ar_cell a' c' e' => Nat.eqb a a' && (Nat.eqb c c' && Nat.eqb e e')
  | _, _ => false end.
Lemma ar_eqb_sound x y : ar_eqb x y = true -> x = y.
Proof.
  destruct x, y; cbn [ar_eqb]; try discriminate; rewrite ?andb_true_iff, ?Nat.eqb_eq;
    first [intros (-> & ->) | intros (-> & -> & ->)]; reflexivity.
Qed.
Lemma ar_eqb_refl x : ar_eqb x x = true.
Proof. destruct x; cbn [ar_eqb]; now rewrite ?Nat.eqb_refl. Qed.

Section Arrow.
Context {K : Type} (self : ar_name -> K) (st : st_name -> K) (mm : mm_name -> K) (cell : coh_name -> K) (eqK : K -> K -> bool).

(* s restricted to the entry e of I: 0 and 1 the points, 2 the arrow *)
Definition rs a c (f : Tm K) (e : nat) : Tm K := restr st mm cell a c 1 f e.
Definition M a c : Ty K := mty mm a c.
Definition FI a c : Ty K := fmap st mm 1 a c.
(* The base of the arity: X⃗, Y⃗ (0 … n−1), A (n), s, t (n+1, n+2), p (n+3), q (n+4) *)
Definition ar_base a c : Ctx K :=
  let n := a + c in let s := var (n + 1) in let t := var (n + 2) in
  cx (repeat star (S n) ++ [FI a c; FI a c;
      arr (M a c) (rs a c s 0) (rs a c t 0);
      arr (M a c) (rs a c s 1) (rs a c t 1)]).
(* ∂ᵢ(s, t; p, q) at j = 1. Core has no gaps, and its planar trees read a cell c : s → t
   in the gap after I: c[i] is the interchanger (c ◃ 0) ; (i ▹ t) ⇛ (i ▹ s) ; (c ◃ 1)
   (PlanarTreeExamples' root_and_leaf). So ∂ᵢ is the square of the sheet's "other side
   of I" (§11), the transposed one: p ; t[i] → s[i] ; q. *)
Definition square a c : Ty K :=
  let n := a + c in let s := var (n + 1) in let t := var (n + 2) in
  arr (arr (M a c) (rs a c s 0) (rs a c t 1))
      (then_ (M a c) (rs a c s 0) (rs a c t 0) (rs a c t 1) (var (n + 3)) (rs a c t 2))
      (then_ (M a c) (rs a c s 0) (rs a c s 1) (rs a c t 1) (rs a c s 2) (var (n + 4))).
(* The arity, with r : D for the displayed type D = ∂ᵢ *)
Definition ar_ctx a c (D : Ty K) : Ctx K := extend (ar_base a c) D.
(* Which displayed types are accepted. The sheet: those D for which c[i] : D(s, t; c[0], c[1]),
   at the generic c, is an operation, which SC checks. That check needs cells at two vertices
   of a planar tree (above); until it is in, D is accepted only if it is the square. *)
Definition boundary_ok a c (D : Ty K) : bool := eqb_ty K eqK D (square a c).

(* The tree with a cell at the vertex and a point at the leaf: objects X⃗
   (0 … a−1), D (a), Y⃗ (a+1 … a+c), A (a+c+1), f, g : (X⃗, D, Y⃗ ▸ A)
   (a+c+2, a+c+3), γ : f → g (a+c+4), x : ( ▸ D) (a+c+5). Its type is
   f ∘ x → g ∘ x, with f ∘ x the restriction of ShapeInputs at level 0. *)
Definition vt_ctx a c : Ctx K :=
  let m := a + c + 1 in let H := hom mm (seq 0 m) m in
  cx (repeat star (S m) ++ [H; H; arr H (var (S m)) (var (S (S m))); hom mm [] a]).
Definition point_of a c (f x : Tm K) : Tm K :=
  coh_ cell (tree_ctx mm a c 0) (tree_ty mm cell a c 0) (sl (map var (seq 0 (a + c + 2)) ++ [f; x])).
Definition vt_ty a c : Ty K :=
  let m := a + c + 1 in
  arr (restr_ty mm a c) (point_of a c (var (S m)) (var (m + 4))) (point_of a c (var (S (S m))) (var (m + 4))).
(* c[e] at a point e ∈ {0, 1} of I, for γ : f → g between multimaps (X⃗, I, Y⃗ ▸ A) *)
Definition at_point a c (f g gamma : Tm K) (e : nat) : Tm K :=
  coh_ cell (vt_ctx a c) (vt_ty a c)
    (sl (outer_objs a c (disk st mm 1) ++ [var (a + c); f; g; gamma; dgen st mm 1 (S e)])).

(* [p, q, r], displaying D *)
Definition lift_ar a c (D : Ty K) : Tm K := former (self (ar_lift a c)) (d_ty D d_nil) (ids (len (ar_ctx a c D))).
Definition ar_rows (b : ar_name) (ix : Data K) : option (row K) :=
  let n a c := a + c in
  match b, ix with
  | ar_lift a c, d_ty D d_nil =>
      if boundary_ok a c D then
        Some {| premises := [is_ty (ar_base a c) D]; arity := ar_ctx a c D;
                result := arr (FI a c) (var (n a c + 1)) (var (n a c + 2)) |}
      else None
  | ar_cell a c e, d_ty D d_nil =>
      if boundary_ok a c D then
        let s := var (n a c + 1) in let t := var (n a c + 2) in let L := lift_ar a c D in
        let cellk k := former (self (ar_cell a c k)) (d_ty D d_nil) (ids (len (ar_ctx a c D))) in
        match e with
        | 0 | 1 => Some {| premises := [is_ty (ar_base a c) D]; arity := ar_ctx a c D;
                result := eqv (arr (M a c) (rs a c s e) (rs a c t e)) (at_point a c s t L e) (var (n a c + 3 + e)) |}
        | _ => None end
      else None
  | _, _ => None end.
End Arrow.
