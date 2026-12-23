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
   ShapeInputs' restrictions of s at the two points and at the arrow of I;
   ∂ᵢ(s, t; p, q) is the square s[i] ; q → p ; t[i], with the composites
   Core/Brep.v's comp2 of cells between multimaps (X⃗, Y⃗ ▸ A). c[0] and c[1]
   for a cell c : s → t are coherences over the planar tree with c at the
   vertex and the point of I at the leaf below it (PlanarTree.v's
   vertex_case), [at_point].

   Rows: the lift [p, q, r] (ar_lift a c) and its cells at the two points,
   [p, q, r][0] ≡ p and [p, q, r][1] ≡ q (ar_cell a c 0, ar_cell a c 1).

   Not here yet:
   - the cell [p, q, r][i] ≡ r. c[i] is the total cell of c and i, a cell at
     the vertex and a cell at the leaf below it; PlanarTree.v refuses cells at
     two vertices (PlanarTreeExamples' two_vertices_refused). Its type also
     moves the left side along the two cells before, as ShapeInputs' [move];
   - (unit) and (unit-β), which contract (c, κ₀, κ₁, κᵢ) and so need κᵢ;
   - j ≥ 2, where s and t are cells and ∂ᵢ is the Gray boundary of ∂(1, j);
   - gaps: the sheet's "in the gap after X⃗" is not read (Core has no gaps);
   - joining Core/Kernel.v. The rows have the form a former of the kernel
     provides (names with a sound equality, rows over any K given
     injections), and ArrowExamples.v checks them in a table of their own. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs.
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
Context {K : Type} (self : ar_name -> K) (st : st_name -> K) (mm : mm_name -> K) (cell : coh_name -> K).

(* s restricted to the entry e of I: 0 and 1 the points, 2 the arrow *)
Definition rs a c (f : Tm K) (e : nat) : Tm K := restr st mm cell a c 1 f e.
Definition M a c : Ty K := mty mm a c.
Definition FI a c : Ty K := fmap st mm 1 a c.
(* The arity: X⃗, Y⃗ (0 … n−1), A (n), s, t (n+1, n+2), p (n+3), q (n+4), r (n+5) *)
Definition ar_ctx a c : Ctx K :=
  let n := a + c in let s := var (n + 1) in let t := var (n + 2) in
  cx (repeat star (S n) ++ [FI a c; FI a c;
      arr (M a c) (rs a c s 0) (rs a c t 0);
      arr (M a c) (rs a c s 1) (rs a c t 1);
      arr (arr (M a c) (rs a c s 0) (rs a c t 1))
          (comp2 (XY mm a c) (var n) (rs a c s 0) (rs a c s 1) (rs a c s 2) (rs a c t 1) (var (n + 4)))
          (comp2 (XY mm a c) (var n) (rs a c s 0) (rs a c t 0) (var (n + 3)) (rs a c t 1) (rs a c t 2))]).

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

Definition lift_ar a c : Tm K := former (self (ar_lift a c)) d_nil (ids (len (ar_ctx a c))).
Definition ar_rows (b : ar_name) (ix : Data K) : option (row K) :=
  let n a c := a + c in
  match b, ix with
  | ar_lift a c, d_nil =>
      Some {| premises := []; arity := ar_ctx a c; result := arr (FI a c) (var (n a c + 1)) (var (n a c + 2)) |}
  | ar_cell a c e, d_nil =>
      if Nat.ltb e 2 then
        let s := var (n a c + 1) in let t := var (n a c + 2) in
        Some {| premises := []; arity := ar_ctx a c;
                result := eqv (arr (M a c) (rs a c s e) (rs a c t e))
                              (at_point a c s t (lift_ar a c) e) (var (n a c + 3 + e)) |}
      else None
  | _, _ => None end.
End Arrow.
