(* (shape) with inputs beside the shape: the first of the sheet's two lines for
   inputs beside the carrier (spec/kernel-summary.md §6, "Inputs beside the
   carrier"), at every k. The examples check k = 0, 1, 2; at k ≥ 3 the free
   object ⟦Dᵏ⟧ has a cell of dimension k + 1 ≥ 4, which Structures.v's
   fragment does not form yet, so those rows have no well-formed instance.

     (lift)     α a k-cell between multimaps (X⃗, Y⃗ ▸ A), in the gap after X⃗
                                     ⟹  [α] : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A),   [α]|_{Dᵏ} ≡ α

   α, its boundary, and the cells of [α]|_{Dᵏ} stand in the gap after X⃗: their types
   carry the gap code [gap_after (a + c) c] (Core/Syntax.v, arrg), on both sides of
   [α]|_{Dᵏ} ≡ α. An α in another gap is not an α of these rows
   (MultimapStructuresExamples' last_gap_refused).
     (unit)     f : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A) with cells κ : f|_{Dᵏ} ≡ α,
                C a type over these, p : C[[α], the cells of (lift)]
                                     ⟹  p⦃f, κ⦄ : C
     (unit-β)                       ⟹  p⦃[α], the cells of (lift)⦄ ≡ p

   ⟦Dᵏ⟧ is the free object of Core/MultimapStructures.v, the first structure of
   the globe of dimension k placed in ( ▸ X): s₀, t₀ : ( ▸ X), s_i, t_i :
   s_{i−1} → t_{i−1} for i < k, and the top cell; a closed term. f|_{Dᵏ} is
   read cell by cell:
     - at a point p of Dᵏ, f ∘ ⟪X⃗, p, Y⃗⟫, the coherence over the planar tree
       with the two vertices f and p (Core/PlanarTree.v);
     - at a cell c of dimension j ≥ 1, the coherence over the tree with the
       vertex f and the globe of c at the vertex below it, in the gap after X⃗ (PlanarTree.v's
       input word), between the restrictions at the two ends of c, moved
       along the cells κ at the boundary of c by one coherence [move j], over
       x, y and, at each level i < j, p_i, p′_i, MV_i(p_i) ≡ p′_i and the same
       for q. At j = 1 that is mv of Core/Structures.v.
   So κ has one cell for each cell of Dᵏ. (unit) has the form of (coh′): the
   generic (f, κ) is contracted to ([α], the cells of (lift)), and C is any
   type over them, as the sheet has it (no condition on C).

   X⃗ has a objects and Y⃗ has c. The index is d_nil, except for (unit) and
   (unit-β), whose index carries C (d_ty C d_nil), as a coherence carries
   its type.

   Not here yet: k ≥ 3 (above; `disk3_not_formed_yet` in the examples fails as
   soon as Structures.v forms ⟦D³⟧, and a k = 3 example goes there then); α and its boundary of type ≡ (only →); at k ≥ 2 with an input after the disk (c ≥ 1), the top
   cell's κ: its move at level k over maps in a gap other than the last is a coherence
   over cells of type ≡ there, which neither contraction (last gap only) nor the input
   word accepts yet (MultimapStructuresExamples' shape2_other_gap, open-issues S127); the second
   line (a cone of operations on a list, Core/ConeLists.v, outside this table). Naturality under
   definitions is Core/ShapeNatural.v. Since the sheet's clause was made smaller (PR 3601), (shape) at
   k = 0 is derived there, not assumed: the rows at k = 0 stay, and their derivation from the
   coherence rule is not written yet.
   The examples check (unit) and (unit-β) at k = 0, 1, 2. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Multimap Core.StructureNames Core.Structures.
Import ListNotations.

Inductive sh_name := sh_lift (k a c : nat) | sh_cell (k a c e : nat) | sh_unit (k a c : nat) | sh_unit_beta (k a c : nat).
Definition sh_eqb x y := match x, y with
  | sh_lift k a c, sh_lift k' a' c' | sh_unit k a c, sh_unit k' a' c' | sh_unit_beta k a c, sh_unit_beta k' a' c' =>
      Nat.eqb k k' && (Nat.eqb a a' && Nat.eqb c c')
  | sh_cell k a c e, sh_cell k' a' c' e' => Nat.eqb k k' && (Nat.eqb a a' && (Nat.eqb c c' && Nat.eqb e e'))
  | _, _ => false end.
Lemma sh_eqb_sound x y : sh_eqb x y = true -> x = y.
Proof.
  destruct x, y; cbn [sh_eqb]; try discriminate; rewrite ?andb_true_iff, ?Nat.eqb_eq;
    first [intros (-> & -> & ->) | intros (-> & -> & -> & ->)]; reflexivity.
Qed.
Lemma sh_eqb_refl x : sh_eqb x x = true.
Proof. destruct x; cbn [sh_eqb]; now rewrite ?Nat.eqb_refl. Qed.

Section Shape.
Context {K : Type} (st : st_name -> K) (mm : mm_name -> K) (cell : coh_name -> K) (sh : sh_name -> K).

Definition sl (ts : list (Tm K)) : Sub K := fold_left sub_extend ts sub_empty.
(* ⟪t₁ … tₙ⟫ for terms *)
Definition lst (ts : list (Tm K)) : Tm K := match ts with
  | [] => former (mm mm_nil) d_nil sub_empty
  | [t] => t
  | _ => former (mm (mm_list (length ts - 2))) d_nil (sl ts) end.
Definition hom (vs : list nat) (z : nat) : Ty K := arr star (objlist mm vs) (var z).

(* A globe of dimension l over the type P, its entries from position b:
   s₀, t₀ : P, s_i, t_i : s_{i−1} → t_{i−1} for i < l, then the top cell *)
(* Its cells stand in the gap g (Core/Syntax.v, arrg) *)
Fixpoint gty (P : Ty K) (g b i : nat) : Ty K := match i with
  | 0 => P
  | S i' => arrg (gty P g b i') (var (b + 2 * i')) (var (b + 2 * i' + 1)) g end.
Definition globe (P : Ty K) (g b l : nat) : list (Ty K) :=
  flat_map (fun i => [gty P g b i; gty P g b i]) (seq 0 l) ++ [gty P g b l].
(* The gap code of the gap with c inputs after it, in a map with n inputs
   (Core/Syntax.v: 0 the last gap, 1 the first, k + 2 the gap with k + 1 inputs after it) *)
Definition gap_after (n c : nat) : nat := if Nat.eqb c 0 then 0 else if Nat.eqb c n then 1 else S c.
(* The level of the entry e of a globe of dimension k: s_i and t_i are 2i and 2i+1, the top 2k *)
Definition lvl (k e : nat) : nat := Nat.min (Nat.div e 2) k.

(* The disks as free objects, and their generic cells: Dᵏ := μ(X; the globe of dimension k in ( ▸ X)) *)
Definition disk_sig (k : nat) : Ctx K := cx ([star] ++ globe (hom [] 0) 0 1 k).
Definition disk k : Tm K := former (st (mk_st s_form true 0 0)) (d_ctx (disk_sig k) [] d_nil) sub_empty.
Definition dgen k j : Tm K := former (st (mk_st s_gen true 0 j)) (d_ctx (disk_sig k) [] d_nil) sub_empty.

(* The move along cells ≡, at level l ≥ 1: over x y : ⋆ and, for each level i < l,
   p_i, p′_i, e_p : MV_i(p_i) ≡ p′_i, q_i, q′_i, e_q : MV_i(q_i) ≡ q′_i (MV_0 is the identity),
   a cell m : p_{l−1} → q_{l−1} gives MV_l(m) : p′_{l−1} → q′_{l−1}. One coherence.
   At l = 1 this is mv of Core/Structures.v.
   Stated over maps with n inputs, (x₀ … x_{n−1} ▸ y), with the cells in the gap g: the
   objects are 0 … n, the base type P_n the type of maps (x⃗ ▸ y). [move] is n = 1, g = 0. *)
Definition base_ty (n : nat) : Ty K := hom (seq 0 n) n.
Section Move.
Variables (n g : nat).
Definition ty_at (L : list (Ty K)) (pos : nat) : Ty K := nth (pos - S n) L star.
Definition mv_ctx (L : list (Ty K)) (l : nat) : Ctx K :=
  let b := S n + 6 * (l - 1) in cx (repeat star (S n) ++ L ++ [arrg (ty_at L b) (var b) (var (b + 3)) g]).
Definition mv_ty (L : list (Ty K)) (l : nat) : Ty K :=
  let b := S n + 6 * (l - 1) in arrg (ty_at L (b + 1)) (var (b + 1)) (var (b + 4)) g.
Definition level (l : nat) (L : list (Ty K)) : list (Ty K) :=
  let b := S n + 6 * l in let P := base_ty n in match l with
  | 0 => [P; P; eqv P (var b) (var (b + 1)); P; P; eqv P (var (b + 3)) (var (b + 4))]
  | S _ =>
      let bl := S n + 6 * (l - 1) in
      let T := arrg (ty_at L bl) (var bl) (var (bl + 3)) g in
      let T' := arrg (ty_at L (bl + 1)) (var (bl + 1)) (var (bl + 4)) g in
      let MV t := coh_ cell (mv_ctx L l) (mv_ty L l) (sl (map var (seq 0 (S n + 6 * l)) ++ [t])) in
      [T; T'; eqv T' (MV (var b)) (var (b + 1)); T; T'; eqv T' (MV (var (b + 3))) (var (b + 4))] end.
Fixpoint levels (l : nat) : list (Ty K) := match l with 0 => [] | S l' => let L := levels l' in L ++ level l' L end.
Definition move_at (l : nat) (args : list (Tm K)) (m : Tm K) : Tm K :=
  coh_ cell (mv_ctx (levels l) l) (mv_ty (levels l) l) (sl (args ++ [m])).
End Move.
Definition move := move_at 1 0.

(* The trees. Objects X⃗ (0 … a−1), D (a), Y⃗ (a+1 … a+c), A (a+c+1),
   f : (X⃗, D, Y⃗ ▸ A) (a+c+2), then a globe of dimension l in ( ▸ D) from
   a+c+3. The restriction R_l is f with the globe's top cell at the vertex
   below f, a coherence of the tree. *)
Definition t_objs a c := seq 0 a ++ seq (S a) c.
Definition tree_ctx a c l : Ctx K :=
  cx (repeat star (a + c + 2) ++ [hom (seq 0 (a + c + 1)) (a + c + 1)] ++ globe (hom [] a) 0 (a + c + 3) l).
Definition restr_ty a c : Ty K := hom (t_objs a c) (a + c + 1).
(* The positions of the globe of the boundary cell s_i (side false) or t_i (side true) of a globe from b *)
Definition sub_globe (b i : nat) (side : bool) : list nat := seq b (2 * i) ++ [b + 2 * i + (if side then 1 else 0)].
Fixpoint tree_ty a c l : Ty K := match l with
  | 0 => restr_ty a c
  | S l' => let b := a + c + 3 in
      let args side := sl (map var (seq 0 (a + c + 3) ++ sub_globe b l' side)) in
      arrg (subst_ty (tree_ty a c l') (args false))
          (coh_ cell (tree_ctx a c l') (tree_ty a c l') (args false))
          (coh_ cell (tree_ctx a c l') (tree_ty a c l') (args true)) (gap_after (a + c) c) end.

(* The same in the arity, with objects X⃗ (0 … a−1), Y⃗ (a … a+c−1), A (n = a+c) *)
Definition outer_objs a c (D : Tm K) := map var (seq 0 a) ++ [D] ++ map var (seq a c).
Definition XY a c : Tm K := objlist mm (seq 0 (a + c)).
Definition XDY a c k : Tm K := lst (outer_objs a c (disk k)).
Definition mty a c : Ty K := arr star (XY a c) (var (a + c)).
(* f|_{Dᵏ} at the entry e of the globe of Dᵏ *)
Definition gens_at k e : list (Tm K) := map (fun j => dgen k (S j)) (seq 0 (2 * lvl k e) ++ [e]).
Definition restr a c k (f : Tm K) (e : nat) : Tm K :=
  coh_ cell (tree_ctx a c (lvl k e)) (tree_ty a c (lvl k e)) (sl (outer_objs a c (disk k) ++ [var (a + c); f] ++ gens_at k e)).

(* The context of α: X⃗, Y⃗, A, then a k-cell α between multimaps (X⃗, Y⃗ ▸ A),
   with its boundary u_i, v_i (the globe of dimension k in mty from n+1) *)
Definition alpha_ctx k a c : Ctx K := cx (repeat star (S (a + c)) ++ globe (mty a c) (gap_after (a + c) c) (S (a + c)) k).
Definition fmap k a c : Ty K := arr star (XDY a c k) (var (a + c)).
(* The cell of f|_{Dᵏ} ≡ α at the entry e, given the cells ks at the earlier entries:
   at level 0, R(e) ≡ α_e; at level j ≥ 1, MV_j(R(e)) ≡ α_e, moved along the cells at
   the boundary of e *)
Definition kappa_ty k a c (f : Tm K) (e : nat) (ks : list (Tm K)) : Ty K :=
  let n := a + c in let j := lvl k e in
  let T := gty (mty a c) (gap_after n c) (S n) j in
  match j with
  | 0 => eqv T (restr a c k f e) (var (S n + e))
  | S _ =>
      let rest := flat_map (fun i =>
          [restr a c k f (2 * i); var (S n + 2 * i); nth (2 * i) ks (var 0);
           restr a c k f (2 * i + 1); var (S n + 2 * i + 1); nth (2 * i + 1) ks (var 0)]) (seq 0 j) in
      (* in the last gap, the move over x → y with the list X⃗, Y⃗ put for x; in another
         gap, the move over maps with n inputs in that gap *)
      let mv := if Nat.eqb c 0 then move_at 1 0 j ([XY a c; var n] ++ rest) else move_at n (gap_after n c) j (map var (seq 0 (S n)) ++ rest) in
      eqv T (mv (restr a c k f e)) (var (S n + e)) end.
Definition n_cells k := S (2 * k).
Definition lift_tm k a c : Tm K := former (sh (sh_lift k a c)) d_nil (ids (len (alpha_ctx k a c))).
Definition lcell k a c e : Tm K := former (sh (sh_cell k a c e)) d_nil (ids (len (alpha_ctx k a c))).
(* The context of (unit): α's, then f and its cells κ *)
Definition unit_ctx k a c : Ctx K := let m := len (alpha_ctx k a c) in
  cx (repeat star (S (a + c)) ++ globe (mty a c) (gap_after (a + c) c) (S (a + c)) k ++ [fmap k a c] ++
      map (fun e => kappa_ty k a c (var m) e (map (fun i => var (S m + i)) (seq 0 e))) (seq 0 (n_cells k))).
(* The contraction (f, κ) ↦ ([α], the cells of (lift)) *)
Definition lift_sub k a c : Sub K :=
  sl (map var (seq 0 (len (alpha_ctx k a c))) ++ [lift_tm k a c] ++ map (lcell k a c) (seq 0 (n_cells k))).

Definition sh_rows (b : sh_name) (ix : Data K) : option (row K) := match b, ix with
  | sh_lift k a c, d_nil => Some {| premises := []; arity := alpha_ctx k a c; result := fmap k a c |}
  | sh_cell k a c e, d_nil =>
      if Nat.ltb e (n_cells k) then
        Some {| premises := []; arity := alpha_ctx k a c;
                result := kappa_ty k a c (lift_tm k a c) e (map (lcell k a c) (seq 0 e)) |}
      else None
  | sh_unit k a c, d_ty C d_nil =>
        Some {| premises := [is_ty (unit_ctx k a c) C]; arity := extend (unit_ctx k a c) (subst_ty C (lift_sub k a c));
                result := C |}
  | sh_unit_beta k a c, d_ty C d_nil =>
        let C1 := subst_ty C (lift_sub k a c) in let m := len (alpha_ctx k a c) in
        Some {| premises := [is_ty (unit_ctx k a c) C]; arity := extend (alpha_ctx k a c) C1;
                result := eqv C1 (former (sh (sh_unit k a c)) ix (sub_extend (lift_sub k a c) (var m))) (var m) |}
  | _, _ => None end.
End Shape.
