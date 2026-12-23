(* (arrow) of spec/kernel-summary.md §6, "Inputs beside the carrier": a cell
   between multimaps with the free arrow I := ⟦D¹⟧ as an input is given by its
   two ends and the cell between them.

     j = 0:  p, q : (X⃗, Y⃗ ▸ A),  r : p → q in the gap after X⃗  ⟹  [p, q, r] : (X⃗, I, Y⃗ ▸ A)
     j ≥ 1:  s, t parallel (j−1)-cells between multimaps (X⃗, I, Y⃗ ▸ A),
             in the gap after X⃗,  p : s[0] → t[0],  q : s[1] → t[1],  r : ∂ᵢ(s, t; p, q)
                                                  ⟹  [p, q, r] : s → t
             [p, q, r][0] ≡ p,  [p, q, r][1] ≡ q,  [p, q, r][i] ≡ r

   The case j = 0 is (shape) at k = 1 with inputs beside it, Core/ShapeInputs.v
   (sh_lift 1 a c, its cells sh_cell 1 a c e, and (unit), (unit-β)). Its rows
   are here too, as ShapeInputs' rows at k = 1 and every c under the names ar_zero b, so
   that once (arrow) has every j, the rows of (shape) can leave the table
   (sheet §11: (shape) at other k is derived).

   Here: the case j = 1. s, t : (X⃗, I, Y⃗ ▸ A); s[0], s[1] and s[i] are
   ShapeInputs' restrictions of s at the two points and at the arrow of I.
   For a cell c : s → t, c[0] and c[1] are coherences over the planar tree
   with c at the vertex and a point of I at the leaf below it (PlanarTree.v's
   input word), [at_point]; c[i] is the coherence over the tree with c at
   the vertex and the arrow of I at the leaf, [at_arrow]: the interchanger
   s[i] ; c[1] → c[0] ; t[i].

   Gaps, as on the sheet. A cell c : s → t stands in the gap after X⃗, the one
   before I ([g1]); p, q, c[0], c[1] and the cells of ∂ᵢ stand in the gap after
   X⃗ of (X⃗, Y⃗ ▸ A), where I was ([g0]). So ∂ᵢ is the sheet's square
   s[i] ; q → p ; t[i], with the composites Core/Cells.v's then_ of cells
   between multimaps (X⃗, Y⃗ ▸ A). The transposed square p ; t[i] → s[i] ; q is
   the square of the other side of I (sheet §11, derived there) and is refused
   here (ArrowExamples' square_back_refused, at_arrow_back_refused); with both,
   r and the interchange at [p, q, r] would give a square and its reverse
   (review of PR 3661; Core/GapDefect.v, open-issues S127).

   The term [p, q, r] displays ∂ᵢ as a type D over s, t, p, q, in its index
   (d_ty D d_nil), as a coherence carries its type (sheet §6, PR 3641).
   Rows: the lift [p, q, r] (ar_lift a c) and its three cells,
   [p, q, r][0] ≡ p, [p, q, r][1] ≡ q (ar_cell a c 0, 1) and
   mv([p, q, r][i]) ≡ r (ar_cell a c 2), where mv moves the square along the
   first two cells: one use of the general form of the coherence rule (via,
   (coh′)) with both cells contracted ([move_sq]), in the gap g0. The
   composites are coherences over the n objects of the maps ([thn]).
   j = 0 is accepted at every c. j = 1 is accepted when g0 is the first or the
   last gap: c = 0 (no inputs after I), or a = 0 (I the first input), at every c.
   With a, c ≥ 1, g0 is a middle gap, and [boundary_ok] refuses: the base,
   c[0], c[1] and the interchanger c[i] are typed there (ArrowExamples'
   base_inputs_after, points_inputs_after, interchange_inputs_after), but the
   contraction in the move puts refl for a cell in a middle gap, and refl is a
   coherence over Core/Cells.v's generic type, which turns the list of inputs
   into one variable and so has no type in a middle gap (open-issues S127 (i)).
   Which D are accepted is restricted: the sheet accepts every D for which
   c[i] : D(s, t; c[0], c[1]) at the generic c is an operation of SC; here
   only D = the square above is accepted ([boundary_ok]), which is the type
   of [at_arrow] at the generic c (ArrowExamples' at_arrow_typed; the other
   square is refused there). So the rows are a subset of the sheet's.

   (unit) and (unit-β) (ar_unit, ar_unit_beta), as for (shape): the generic
   (γ, κ₀, κ₁, κᵢ), with γ : s → t, is contracted to ([p, q, r], the cells of
   (lift)), and the index displays D and the type C over them, as a coherence
   carries its type (no condition on C).

   Not here yet:
   - j ≥ 2, where s and t are cells and ∂ᵢ is the Gray boundary of ∂(1, j);
   - j = 1 with inputs on both sides of I, which waits on refl in a middle gap (above);
   - joining Core/Kernel.v. The rows have the form a former of the kernel
     provides (names with a sound equality, rows over any K given
     injections), and ArrowExamples.v checks them in a table of their own. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs.
Import ListNotations.

Inductive ar_name := ar_lift (a c : nat) | ar_cell (a c e : nat) | ar_unit (a c : nat) | ar_unit_beta (a c : nat) | ar_zero (b : sh_name).
Definition ar_eqb x y := match x, y with
  | ar_lift a c, ar_lift a' c' | ar_unit a c, ar_unit a' c' | ar_unit_beta a c, ar_unit_beta a' c' => Nat.eqb a a' && Nat.eqb c c'
  | ar_cell a c e, ar_cell a' c' e' => Nat.eqb a a' && (Nat.eqb c c' && Nat.eqb e e')
  | ar_zero b, ar_zero b' => sh_eqb b b'
  | _, _ => false end.
Lemma ar_eqb_sound x y : ar_eqb x y = true -> x = y.
Proof.
  destruct x, y; cbn [ar_eqb]; try discriminate; try (intros e; f_equal; exact (sh_eqb_sound _ _ e)); rewrite ?andb_true_iff, ?Nat.eqb_eq;
    first [intros (-> & ->) | intros (-> & -> & ->)]; reflexivity.
Qed.
Lemma ar_eqb_refl x : ar_eqb x x = true.
Proof. destruct x; cbn [ar_eqb]; [now rewrite ?Nat.eqb_refl..|apply sh_eqb_refl]. Qed.
(* the dimension of the disk of a (shape) name *)
Definition sh_k (b : sh_name) : nat := match b with sh_lift k _ _ | sh_cell k _ _ _ | sh_unit k _ _ | sh_unit_beta k _ _ => k end.
(* the number of inputs after the disk *)
Definition sh_c (b : sh_name) : nat := match b with sh_lift _ _ c | sh_cell _ _ c _ | sh_unit _ _ c | sh_unit_beta _ _ c => c end.

Section Arrow.
Context {K : Type} (self : ar_name -> K) (st : st_name -> K) (mm : mm_name -> K) (cell : coh_name -> K) (eqK : K -> K -> bool).

(* s restricted to the entry e of I: 0 and 1 the points, 2 the arrow *)
Definition rs a c (f : Tm K) (e : nat) : Tm K := restr st mm cell a c 1 f e.
Definition M a c : Ty K := mty mm a c.
Definition FI a c : Ty K := fmap st mm 1 a c.
(* The gaps (Core/Syntax.v, arrg): a cell s → t between multimaps (X⃗, I, Y⃗ ▸ A)
   stands in the gap after X⃗, the one before I, with c + 1 inputs after it [g1];
   p, q, the cells c[0], c[1] and the cells of ∂ᵢ stand in the gap after X⃗ of
   (X⃗, Y⃗ ▸ A), where I was [g0] *)
Definition g1 a c : nat := gap_after (S (a + c)) (S c).
Definition g0 a c : nat := gap_after (a + c) c.
(* p ; q for cells p : x → y, q : y → z between maps with n inputs, in the gap g: a
   coherence over the objects 0 … n, given here by objs (in the last gap this is
   Core/Cells.v's then_; in a middle gap the source of a map is no variable) *)
Definition Pn n : Ty K := hom mm (seq 0 n) n.
Definition thn_ctx n g : Ctx K :=
  cx (repeat star (S n) ++ [Pn n; Pn n; arrg (Pn n) (var (S n)) (var (n + 2)) g; Pn n; arrg (Pn n) (var (n + 2)) (var (n + 4)) g]).
Definition thn n g (objs : list (Tm K)) (x y z p q : Tm K) : Tm K :=
  coh_ cell (thn_ctx n g) (arrg (Pn n) (var (S n)) (var (n + 4)) g) (sl (objs ++ [x; y; p; z; q])).
Definition aobjs n : list (Tm K) := map var (seq 0 (S n)).
(* The base of the arity: X⃗, Y⃗ (0 … n−1), A (n), s, t (n+1, n+2), p (n+3), q (n+4) *)
Definition ar_base a c : Ctx K :=
  let n := a + c in let s := var (n + 1) in let t := var (n + 2) in
  cx (repeat star (S n) ++ [FI a c; FI a c;
      arrg (M a c) (rs a c s 0) (rs a c t 0) (g0 a c);
      arrg (M a c) (rs a c s 1) (rs a c t 1) (g0 a c)]).
(* ∂ᵢ(s, t; p, q) at j = 1, the sheet's square: c : s → t stands in the gap before I,
   and c[i] is the interchanger (i ▹ s) ; (c ◃ 1) ⇛ (c ◃ 0) ; (i ▹ t), so
   ∂ᵢ = s[i] ; q → p ; t[i]. *)
Definition square a c : Ty K :=
  let n := a + c in let s := var (n + 1) in let t := var (n + 2) in
  let G := g0 a c in
  arrg (arrg (M a c) (rs a c s 0) (rs a c t 1) G)
      (thn n G (aobjs n) (rs a c s 0) (rs a c s 1) (rs a c t 1) (rs a c s 2) (var (n + 4)))
      (thn n G (aobjs n) (rs a c s 0) (rs a c t 0) (rs a c t 1) (var (n + 3)) (rs a c t 2)) G.
(* The arity, with r : D for the displayed type D = ∂ᵢ *)
Definition ar_ctx a c (D : Ty K) : Ctx K := extend (ar_base a c) D.
(* Which displayed types are accepted. The sheet: those D for which c[i] : D(s, t; c[0], c[1]),
   at the generic c, is an operation, which SC checks. That check needs cells at two vertices
   of a planar tree (above); until it is in, D is accepted only if it is the square. *)
Definition boundary_ok a c (D : Ty K) : bool := Nat.leb (g0 a c) 1 && eqb_ty K eqK D (square a c).

(* The tree with a cell at the vertex and a point at the leaf: objects X⃗
   (0 … a−1), D (a), Y⃗ (a+1 … a+c), A (a+c+1), f, g : (X⃗, D, Y⃗ ▸ A)
   (a+c+2, a+c+3), γ : f → g (a+c+4), x : ( ▸ D) (a+c+5). Its type is
   f ∘ x → g ∘ x, with f ∘ x the restriction of ShapeInputs at level 0. *)
Definition vt_ctx a c : Ctx K :=
  let m := a + c + 1 in let H := hom mm (seq 0 m) m in
  cx (repeat star (S m) ++ [H; H; arrg H (var (S m)) (var (S (S m))) (g1 a c); hom mm [] a]).
Definition point_of a c (f x : Tm K) : Tm K :=
  coh_ cell (tree_ctx mm a c 0) (tree_ty mm cell a c 0) (sl (map var (seq 0 (a + c + 2)) ++ [f; x])).
Definition vt_ty a c : Ty K :=
  let m := a + c + 1 in
  arrg (restr_ty mm a c) (point_of a c (var (S m)) (var (m + 4))) (point_of a c (var (S (S m))) (var (m + 4))) (g0 a c).
(* c[e] at a point e ∈ {0, 1} of I, for γ : f → g between multimaps (X⃗, I, Y⃗ ▸ A) *)
Definition at_point a c (f g gamma : Tm K) (e : nat) : Tm K :=
  coh_ cell (vt_ctx a c) (vt_ty a c)
    (sl (outer_objs a c (disk st mm 1) ++ [var (a + c); f; g; gamma; dgen st mm 1 (S e)])).

(* [p, q, r], displaying D *)
(* c[i]: the tree with γ : f → g at the vertex and ι : x₀ → x₁ at the leaf below it:
   objects as above, f, g, γ (a+c+2 … a+c+4), x₀, x₁ : ( ▸ D) (a+c+5, a+c+6),
   ι : x₀ → x₁ (a+c+7); γ in the gap before D (g1); the interchanger (ι ▹ f) ; (γ ◃ x₁) ⇛ (γ ◃ x₀) ; (ι ▹ g). *)
Definition rl_ctx a c : Ctx K :=
  let m := a + c + 1 in let H := hom mm (seq 0 m) m in
  cx (repeat star (S m) ++ [H; H; arrg H (var (S m)) (var (S (S m))) (g1 a c); hom mm [] a; hom mm [] a;
                             arr (hom mm [] a) (var (m + 4)) (var (m + 5))]).
Definition objs_of a c : list (Tm K) := map var (seq 0 (a + c + 2)).
Definition whisk_pt a c (f g gamma x : Tm K) : Tm K := coh_ cell (vt_ctx a c) (vt_ty a c) (sl (objs_of a c ++ [f; g; gamma; x])).
Definition whisk_ar a c (f x y i : Tm K) : Tm K := coh_ cell (tree_ctx mm a c 1) (tree_ty mm cell a c 1) (sl (objs_of a c ++ [f; x; y; i])).
Definition rl_ty a c : Ty K :=
  let m := a + c + 1 in let f := var (S m) in let g := var (S (S m)) in let ga := var (m + 3) in
  let x := var (m + 4) in let y := var (m + 5) in let i := var (m + 6) in
  let R := restr_ty mm a c in let G := g0 a c in let ob := map var (t_objs a c ++ [a + c + 1]) in
  arrg (arrg R (point_of a c f x) (point_of a c g y) G)
      (thn (a + c) G ob (point_of a c f x) (point_of a c f y) (point_of a c g y) (whisk_ar a c f x y i) (whisk_pt a c f g ga y))
      (thn (a + c) G ob (point_of a c f x) (point_of a c g x) (point_of a c g y) (whisk_pt a c f g ga x) (whisk_ar a c g x y i)) G.
Definition at_arrow a c (f g gamma : Tm K) : Tm K :=
  coh_ cell (rl_ctx a c) (rl_ty a c)
    (sl (outer_objs a c (disk st mm 1) ++ [var (a + c); f; g; gamma; dgen st mm 1 1; dgen st mm 1 2; dgen st mm 1 3])).

(* Moving a square m : sᵢ ; c₁ → c₀ ; tᵢ along k₀ : c₀ ≡ p and k₁ : c₁ ≡ q, in the gap g. Over the objects
   0 … n, s₀ t₀ s₁ t₁ (n+1 … n+4) maps with n inputs, sᵢ : s₀ → s₁, tᵢ : t₀ → t₁,
   then the two cells at the sides (n+7, n+8). *)
Section Move.
Variables (n g : nat).
Definition vv i : Tm K := var (n + i).
Definition mv_base : Ctx K := let P := Pn n in
  cx (repeat star (S n) ++ [P; P; P; P; arrg P (vv 1) (vv 3) g; arrg P (vv 2) (vv 4) g; arrg P (vv 1) (vv 2) g; arrg P (vv 3) (vv 4) g]).
Definition sq_on (l r : Tm K) : Ty K :=
  arrg (arrg (Pn n) (vv 1) (vv 4) g) (thn n g (aobjs n) (vv 1) (vv 3) (vv 4) (vv 5) r) (thn n g (aobjs n) (vv 1) (vv 2) (vv 4) l (vv 6)) g.
(* The move is one use of the general form of the coherence rule (Core/Contract.v's
   via, (coh′)), at every gap: over the base, p (n+9), k₀ : c₀ ≡ p (n+10), q (n+11),
   k₁ : c₁ ≡ q (n+12) and m : sᵢ ; c₁ → c₀ ; tᵢ (n+13), of type sᵢ ; q → p ; tᵢ, with
   k₀ and k₁ contracted. The pattern is the generic 2-cell between maps with n inputs
   in the gap g, at m. Its cell (via at true) gives mv(m; refl, refl) ≡ the pattern at m, coh_{disk2}[…, m], and one more coherence over disk2 gives ≡ m. *)
Definition mv_ctx : Ctx K := let P := Pn n in
  fold_left extend [arrg P (vv 1) (vv 2) g; eqv (arrg P (vv 1) (vv 2) g) (vv 7) (vv 9);
                    arrg P (vv 3) (vv 4) g; eqv (arrg P (vv 3) (vv 4) g) (vv 8) (vv 11); sq_on (vv 7) (vv 8)] mv_base.
Definition mv_labels : list nat := [n + 10; n + 12].
Definition disk2 : Ctx K := let P := Pn n in
  cx (repeat star (S n) ++ [P; P; arrg P (vv 1) (vv 2) g; arrg P (vv 1) (vv 2) g; arrg (arrg P (vv 1) (vv 2) g) (vv 3) (vv 4) g]).
Definition disk2_ty : Ty K := arrg (arrg (Pn n) (vv 1) (vv 2) g) (vv 3) (vv 4) g.
(* the pattern's arguments, over what is left after the contraction: the base, c₀ (n+7), c₁ (n+8), m (n+9) *)
Definition mv_at : Sub K :=
  sl (aobjs n ++ [vv 1; vv 4; thn n g (aobjs n) (vv 1) (vv 3) (vv 4) (vv 5) (vv 8); thn n g (aobjs n) (vv 1) (vv 2) (vv 4) (vv 7) (vv 6); vv 9]).
Definition move_sq (base : list (Tm K)) (c0 c1 p q k0 k1 m : Tm K) : Tm K :=
  via cell false mv_ctx mv_labels (sq_on (vv 9) (vv 11)) disk2 disk2_ty mv_at (sl (base ++ [c0; c1; p; k0; q; k1; m])).
End Move.

Definition lift_ar a c (D : Ty K) : Tm K := former (self (ar_lift a c)) (d_ty D d_nil) (ids (len (ar_ctx a c D))).
Definition cell_ar a c (D : Ty K) e : Tm K := former (self (ar_cell a c e)) (d_ty D d_nil) (ids (len (ar_ctx a c D))).
(* The cell κ_e for a cell γ : s → t, given κ₀ and κ₁ for e = i (2) *)
Definition kappa a c (D : Ty K) (gamma k0 k1 : Tm K) (e : nat) : Ty K :=
  let n := a + c in let s := var (n + 1) in let t := var (n + 2) in
  match e with
  | 2 => let base := aobjs n ++ [rs a c s 0; rs a c t 0; rs a c s 1; rs a c t 1; rs a c s 2; rs a c t 2] in
         eqv D (move_sq n (g0 a c) base (at_point a c s t gamma 0) (at_point a c s t gamma 1) (var (n + 3)) (var (n + 4))
                  k0 k1 (at_arrow a c s t gamma)) (var (n + 5))
  | _ => eqv (arrg (M a c) (rs a c s e) (rs a c t e) (g0 a c)) (at_point a c s t gamma e) (var (n + 3 + e)) end.
(* The context of (unit): the arity, then γ : s → t (n+6) and κ₀, κ₁, κᵢ (n+7 … n+9) *)
Definition unit_ctx a c (D : Ty K) : Ctx K :=
  let n := a + c in let g := var (n + 6) in
  fold_left extend [arrg (FI a c) (var (n + 1)) (var (n + 2)) (g1 a c); kappa a c D g (var 0) (var 0) 0; kappa a c D g (var 0) (var 0) 1;
                           kappa a c D g (var (n + 7)) (var (n + 8)) 2] (ar_ctx a c D).
(* The contraction (γ, κ) ↦ ([p, q, r], the cells of (lift)) *)
Definition lift_sub a c (D : Ty K) : Sub K :=
  sl (map var (seq 0 (len (ar_ctx a c D))) ++ [lift_ar a c D; cell_ar a c D 0; cell_ar a c D 1; cell_ar a c D 2]).

Definition ar_rows (b : ar_name) (ix : Data K) : option (row K) :=
  let n a c := a + c in
  match b, ix with
  | ar_lift a c, d_ty D d_nil =>
      if boundary_ok a c D then
        Some {| premises := [is_ty (ar_base a c) D]; arity := ar_ctx a c D;
                result := arrg (FI a c) (var (n a c + 1)) (var (n a c + 2)) (g1 a c) |}
      else None
  | ar_cell a c e, d_ty D d_nil =>
      if boundary_ok a c D && Nat.ltb e 3 then
        Some {| premises := [is_ty (ar_base a c) D]; arity := ar_ctx a c D;
                result := kappa a c D (lift_ar a c D) (cell_ar a c D 0) (cell_ar a c D 1) e |}
      else None
  | ar_unit a c, d_ty D (d_ty C d_nil) =>
      if boundary_ok a c D then
        Some {| premises := [is_ty (ar_base a c) D; is_ty (unit_ctx a c D) C];
                arity := extend (unit_ctx a c D) (subst_ty C (lift_sub a c D)); result := C |}
      else None
  | ar_unit_beta a c, d_ty D (d_ty C d_nil) =>
      if boundary_ok a c D then
        let C1 := subst_ty C (lift_sub a c D) in let m := len (ar_ctx a c D) in
        Some {| premises := [is_ty (ar_base a c) D; is_ty (unit_ctx a c D) C]; arity := extend (ar_ctx a c D) C1;
                result := eqv C1 (former (self (ar_unit a c)) ix (sub_extend (lift_sub a c D) (var m))) (var m) |}
      else None
  (* j = 0: the rows of (shape) at k = 1 (ShapeInputs.v), under the names of (arrow) *)
  | ar_zero b, _ => if Nat.eqb (sh_k b) 1 then sh_rows st mm cell (fun n => self (ar_zero n)) b ix else None
  | _, _ => None end.
End Arrow.
