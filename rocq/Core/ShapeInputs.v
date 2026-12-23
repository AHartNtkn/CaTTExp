(* (shape) with inputs beside the shape: the first of the sheet's two lines for
   inputs beside the carrier (spec/kernel-summary.md §6, "Inputs beside the
   carrier"), at k = 0 and k = 1.

     (lift)     α a k-cell between multimaps (X⃗, Y⃗ ▸ A)
                                     ⟹  [α] : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A),   [α]|_{Dᵏ} ≡ α
     (unit)     f : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A) with cells κ : f|_{Dᵏ} ≡ α,
                C a type over these, p : C[[α], the cells of (lift)]
                                     ⟹  p⦃f, κ⦄ : C
     (unit-β)                       ⟹  p⦃[α], the cells of (lift)⦄ ≡ p

   ⟦Dᵏ⟧ is the free object of Core/MultimapStructures.v, the first structure of
   (X; a : ( ▸ X)) at k = 0 and of (X; a, b : ( ▸ X); g : a → b) at k = 1, a
   closed term. f|_{Dᵏ} is read cell by cell:
     - at a point a of Dᵏ, f ∘ ⟪X⃗, a, Y⃗⟫, the coherence over the planar tree
       with the two vertices f and a (Core/PlanarTree.v);
     - at the cell g : a → b (k = 1), the coherence over the tree with the
       vertex f and the cell g at the vertex below it, f ∘ ⟪X⃗, a, Y⃗⟫ →
       f ∘ ⟪X⃗, b, Y⃗⟫, moved along the cells at a and b by one coherence (mv of
       Core/Structures.v).
   So κ has one cell for each cell of Dᵏ. (unit) has the form of (coh′): the
   generic (f, κ) is contracted to ([α], the cells of (lift)), and C is any
   type over them, as the sheet has it (no condition on C).

   X⃗ has a objects and Y⃗ has c. The index is d_nil, except for (unit) and
   (unit-β), whose index carries C (d_ty C d_nil), as a coherence carries
   its type.

   Not here yet: k ≥ 2; α of type ≡ at k = 1 (only u → v); gaps, so the
   sheet's "in the gap after X⃗" is not read (Core has no gaps); the second
   line (a cone of operations on a list); and naturality under definitions.
   The examples check (unit) and (unit-β) at k = 1 only. *)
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

(* The disks as free objects, and their generic cells *)
Definition disk_sig (k : nat) : Ctx K := match k with
  | 0 => cx [star; hom [] 0]
  | _ => cx [star; hom [] 0; hom [] 0; arr (hom [] 0) (var 1) (var 2)] end.
Definition disk k : Tm K := former (st (mk_st s_form true 0 0)) (d_ctx (disk_sig k) [] d_nil) sub_empty.
Definition dgen k j : Tm K := former (st (mk_st s_gen true 0 j)) (d_ctx (disk_sig k) [] d_nil) sub_empty.

(* The trees. Objects X⃗ (0 … a−1), D (a), Y⃗ (a+1 … a+c), A (a+c+1),
   f : (X⃗, D, Y⃗ ▸ A) (a+c+2), s : ( ▸ D) (a+c+3); and for the cell,
   t : ( ▸ D) (a+c+4), g : s → t (a+c+5). *)
Definition t_objs a c := seq 0 a ++ seq (S a) c.
Definition tree_pt a c : Ctx K := extend (extend (stars (a + c + 2)) (hom (seq 0 (a + c + 1)) (a + c + 1))) (hom [] a).
Definition tree_cell a c : Ctx K :=
  extend (extend (tree_pt a c) (hom [] a)) (arr (hom [] a) (var (a + c + 3)) (var (a + c + 4))).
Definition restr_ty a c : Ty K := hom (t_objs a c) (a + c + 1).
Definition restr_in a c x : Tm K := coh_ cell (tree_pt a c) (restr_ty a c) (sl (map var (seq 0 (a + c + 3)) ++ [var x])).
Definition whisk_ty a c : Ty K := arr (restr_ty a c) (restr_in a c (a + c + 3)) (restr_in a c (a + c + 4)).

(* The same in the arity, with objects X⃗ (0 … a−1), Y⃗ (a … a+c−1), A (n = a+c) *)
Definition outer_objs a c (D : Tm K) := map var (seq 0 a) ++ [D] ++ map var (seq a c).
Definition XY a c : Tm K := objlist mm (seq 0 (a + c)).
Definition XDY a c k : Tm K := lst (outer_objs a c (disk k)).
Definition mty a c : Ty K := arr star (XY a c) (var (a + c)).
Definition restr a c k (f x : Tm K) : Tm K :=
  coh_ cell (tree_pt a c) (restr_ty a c) (sl (outer_objs a c (disk k) ++ [var (a + c); f; x])).
Definition whisk a c (f : Tm K) : Tm K :=
  coh_ cell (tree_cell a c) (whisk_ty a c) (sl (outer_objs a c (disk 1) ++ [var (a + c); f; dgen 1 1; dgen 1 2; dgen 1 3])).

(* The context of α: X⃗, Y⃗, A, then α : (X⃗, Y⃗ ▸ A) at k = 0, or u, v : (X⃗, Y⃗ ▸ A), α : u → v at k = 1 *)
Definition alpha_ctx k a c : Ctx K := let n := a + c in match k with
  | 0 => extend (stars (S n)) (mty a c)
  | _ => extend (extend (extend (stars (S n)) (mty a c)) (mty a c)) (arr (mty a c) (var (S n)) (var (S (S n)))) end.
Definition fmap k a c : Ty K := arr star (XDY a c k) (var (a + c)).
(* The types of the cells of f|_{Dᵏ} ≡ α, for f at a term f and the cells at the earlier points
   given by the terms ks (at k = 1, the cells at a and b) *)
Definition kappa_ty k a c (f : Tm K) (e : nat) (ks : list (Tm K)) : Ty K := let n := a + c in match k, e with
  | 0, 0 => eqv (mty a c) (restr a c 0 f (dgen 0 1)) (var (S n))
  | S _, 0 => eqv (mty a c) (restr a c 1 f (dgen 1 1)) (var (S n))
  | S _, 1 => eqv (mty a c) (restr a c 1 f (dgen 1 2)) (var (S (S n)))
  | S _, _ => match ks with
      | [ka; kb] => eqv (arr (mty a c) (var (S n)) (var (S (S n))))
          (Structures.mv cell true (XY a c) (var n) (restr a c 1 f (dgen 1 1)) (var (S n)) ka
                                                (restr a c 1 f (dgen 1 2)) (var (S (S n))) kb (whisk a c f))
          (var (S (S (S n))))
      | _ => star end
  | _, _ => star end.
Definition n_cells k := match k with 0 => 1 | _ => 3 end.
Definition lift_tm k a c : Tm K := former (sh (sh_lift k a c)) d_nil (ids (len (alpha_ctx k a c))).
Definition lcell k a c e : Tm K := former (sh (sh_cell k a c e)) d_nil (ids (len (alpha_ctx k a c))).
(* The context of (unit): α's, then f and its cells κ *)
Definition unit_ctx k a c : Ctx K := let m := len (alpha_ctx k a c) in match k with
  | 0 => extend (extend (alpha_ctx 0 a c) (fmap 0 a c)) (kappa_ty 0 a c (var m) 0 [])
  | _ => extend (extend (extend (extend (alpha_ctx k a c) (fmap k a c))
           (kappa_ty k a c (var m) 0 [])) (kappa_ty k a c (var m) 1 []))
           (kappa_ty k a c (var m) 2 [var (S m); var (S (S m))]) end.
(* The contraction (f, κ) ↦ ([α], the cells of (lift)) *)
Definition lift_sub k a c : Sub K :=
  sl (map var (seq 0 (len (alpha_ctx k a c))) ++ [lift_tm k a c] ++ map (lcell k a c) (seq 0 (n_cells k))).

Definition sh_rows (b : sh_name) (ix : Data K) : option (row K) := match b, ix with
  | sh_lift k a c, d_nil => if Nat.leb k 1 then Some {| premises := []; arity := alpha_ctx k a c; result := fmap k a c |} else None
  | sh_cell k a c e, d_nil =>
      if Nat.leb k 1 && Nat.ltb e (n_cells k) then
        Some {| premises := []; arity := alpha_ctx k a c;
                result := kappa_ty k a c (lift_tm k a c) e (map (lcell k a c) (seq 0 e)) |}
      else None
  | sh_unit k a c, d_ty C d_nil =>
      if Nat.leb k 1 then
        Some {| premises := [is_ty (unit_ctx k a c) C]; arity := extend (unit_ctx k a c) (subst_ty C (lift_sub k a c));
                result := C |}
      else None
  | sh_unit_beta k a c, d_ty C d_nil =>
      if Nat.leb k 1 then
        let C1 := subst_ty C (lift_sub k a c) in let m := len (alpha_ctx k a c) in
        Some {| premises := [is_ty (unit_ctx k a c) C]; arity := extend (alpha_ctx k a c) C1;
                result := eqv C1 (former (sh (sh_unit k a c)) ix (sub_extend (lift_sub k a c) (var m))) (var m) |}
      else None
  | _, _ => None end.
End Shape.
