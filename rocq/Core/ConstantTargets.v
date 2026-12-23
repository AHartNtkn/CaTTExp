(* Two consequences of (nat) that spec/kernel-summary.md §6 uses at once, for a p that is any
   term depending on σ. They need a frame that contains σ (`framed` in Core/Structures.v).

   Over a signature E₀ with q parameters, let σ be a structure and h : σ → τ generic.
     [constant]    p⟨h⟩ ≡ p         if the target of the type B of p is over Γ, σ
     [carried]     p⟨h⟩ ≡ p ; h_X   if p : S → X, for a carrier X
   Both are (nat) at the type of the cell to be found, given at 1_σ by (nat-β). The frame is
   G = (Γ, σ, p). With a frame over Γ alone, p could not occur in the type.

   They give the components of a morphism from cells in the usual form: σ_e ≡ S(h) ; τ_e, or
   σ_e ; h_X ≡ τ_e, in place of the types that `comp_ty` asks for. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.LastLifts.
Import ListNotations.
Section Constant.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
Local Notation Tm := (Tm K). Local Notation Ty := (Ty K). Local Notation Ctx := (Ctx K). Local Notation v := (@var K).
Local Notation under := (FibData.under cell).
Section Prefix.
Context (q : nat) (E0 : Ctx) (B : Ty).
Let n := len E0. Let m := n - q.
Definition here : Data K := d_ctx E0 [] (d_ty B d_nil).
(* p⟨h⟩ and p⟨1⟩ ≡ p, for σ (with Γ), τ, h as lists *)
Definition along (sg ta h : list Tm) (p : Tm) : Tm := former (st (mk_st s_nat true q 0)) here (list_sub (sg ++ ta ++ h ++ [p])).
Definition along_one (sg : list Tm) (p : Tm) : Tm := former (st (mk_st s_nat_beta true q 0)) here (list_sub (sg ++ [p])).
(* The frame Γ, σ, p, and the type of the cell over it, τ and h *)
Definition with_p : Ctx := extend E0 B.
Definition at_generic : Tm := along (map v (seq 0 n)) (map v (seq (S n) m)) (map v (seq (S n + m) m)) (v n).
Definition over_frame (C : Ty) : Data K := d_ctx E0 [] (d_ctx with_p [] (d_sub (ids n) (d_ty C d_nil))).
Definition constant_C : Ty := eqv B at_generic (v n).
Definition constant (sg ta h : list Tm) (p : Tm) : Tm :=
  former (st (mk_st s_nat true q 0)) (over_frame constant_C) (list_sub (sg ++ [p] ++ ta ++ h ++ [along_one sg p])).
End Prefix.
(* The same for a p : S → X into the carrier at the level x of E₀ *)
Section Carried.
Context (q : nat) (E0 : Ctx) (Sr : Tm) (x : nat).
Let n := len E0. Let m := n - q. Let i := x - q.
Definition into_tau : Ty := arr star Sr (v (n + i)).
Definition carried_C : Ty := eqv (arr star Sr (v (S n + i)))
  (along q E0 into_tau (map v (seq 0 n)) (map v (seq (S n) m)) (map v (seq (S n + m) m)) (v n))
  (comp Sr (v x) (v n) (v (S n + i)) (v (S n + m + i))).
(* x ≡ y gives x ≡ y ; 1 *)
Definition then_one (a b f g c : Tm) : Tm :=
  under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] (ob 0 1) (v 2) (comp (v 0) (v 1) (v 3) (v 1) (unit_ star (v 1))) [a; b; f; g; c].
Definition carried (sg ta h : list Tm) (p : Tm) (ones : list Tm) : Tm :=
  let S0 := subst_tm Sr (list_sub sg) in let X := nth x sg (v 0) in
  former (st (mk_st s_nat true q 0)) (d_ctx E0 [] (d_ctx (extend E0 (arr star Sr (v x))) [] (d_sub (ids n) (d_ty carried_C d_nil))))
    (list_sub (sg ++ [p] ++ ta ++ h ++ [then_one S0 X (along q E0 into_tau sg (skipn q sg) ones p) p (along_one q E0 into_tau sg p)])).
End Carried.
End Constant.

(* In the kernel's table: W with x : W → P over N, P, n, and p : N ↓ W → Z *)
Local Notation name := (Kernel.head Empty_set). Local Notation v := (@var name).
Local Notation n_st := (@Kernel.structure Empty_set). Local Notation n_cell := (@Kernel.rule Empty_set).
Local Notation T := Kernel.bare_kernel.
Definition pre2 : Ctx name := ctx_of [star; star; ob 0 1; star; star; ob 4 1].
Definition NW (w x : nat) : Tm name := ext_head n_st true (v 0) (v 1) (v 2) (v w) (v x).
Definition mor2 : Ctx name := extend (ncx n_st n_cell Kernel.bare_same Kernel.multimap 4 pre2 6) (hom (NW 4 5) (v 3)).
Definition row (a k : nat) := map v (seq a k).
Example constant_ok : checks name T 60 mor2 (constant n_st 4 pre2 (hom (NW 4 5) (v 3)) (row 0 6) (row 6 2) (row 8 2) (v 10))
  (eqv (hom (NW 4 5) (v 3)) (along n_st 4 pre2 (hom (NW 4 5) (v 3)) (row 0 6) (row 6 2) (row 8 2) (v 10)) (v 10)) = true.
Proof. vm_compute. reflexivity. Qed.
