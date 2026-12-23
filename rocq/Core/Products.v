(* (prod) of spec/kernel-summary.md §6, "Products": for A₁, …, Aₙ : ⋆, an
   element of Inv of the canonical map P(A₁, …, Aₙ) → A₁ × … × Aₙ, where
     P(A⃗) := μ(X, m : (A₁, …, Aₙ ▸ X), m has mix(P|Q) at every cut),
   A₁ × … × Aₙ is the last structure of (A⃗; X; pᵢ : X → Aᵢ), and the map is
   the lift of the projections. Inv(p) for p : a → b is e : a ≡ b with
   d : |e| ≡ p (Core/Contract.v's arrow_of for |e|). Two heads per n: the
   cell e and the cell d.

   Here: the case n = 0, (A1). P() is the unit μ(X, x : ( ▸ X)), the product
   of no objects is ⊤ = the last structure of (X), and the map is the lift of
   ⊤ at the unit. The case n = 2, (C1′), the other case that is assumed, needs
   the label mix(P|Q) = Inv(□_t) on m, which Core/Multimap.v does not have
   yet ("Settle chapter 8's multimap judgment"); until then every n other
   than 0 is refused. n = 1 is derivable and n ≥ 3 follows from n = 2
   (notes/what-could-still-go.md §3a). The sheet states the rule for every n
   on purpose; n = 0 and n = 2 are the cases that are assumed, and the others
   are not planned as rows.

   Built to the shape of a former of the kernel's table (rocq/Core/Kernel.v,
   notes/port-scope.md "What a former provides"): names with a sound
   equality, and rows over any K given the injections of the heads it writes.
   It is the head [product] of Kernel.v; its rows are natural under
   definitions (ProductsNatural.v, the premise [products] of
   [kernel_natural]), and ProductsExamples.v checks them in the kernel's
   table. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Multimap Core.StructureNames Core.Structures.
Import ListNotations.

Inductive prod_name := pr_eqv (n : nat) | pr_cell (n : nat).
Definition prod_eqb a b := match a, b with
  | pr_eqv n, pr_eqv m | pr_cell n, pr_cell m => Nat.eqb n m | _, _ => false end.
Lemma prod_eqb_sound a b : prod_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; apply PeanoNat.Nat.eqb_eq in e; now subst. Qed.

Section Products.
Context {K : Type} (self : prod_name -> K) (st : st_name -> K) (cell : coh_name -> K) (mm : mm_name -> K).
(* the unit μ(X, x : ( ▸ X)) and ⊤, over the empty context *)
Definition unit_sig : Ctx K := extend (extend empty star) (arr star (objlist mm []) (var 0)).
Definition unit_obj : Tm K := former (st (mk_st s_form true 0 0)) (d_ctx unit_sig [] d_nil) sub_empty.
Definition top_sig : Ctx K := extend empty star.
Definition top_obj : Tm K := former (st (mk_st s_form false 0 0)) (d_ctx top_sig [] d_nil) sub_empty.
(* the canonical map: the lift of ⊤ at the unit *)
Definition to_top : Tm K := former (st (mk_st s_lift false 0 0)) (d_ctx top_sig [] d_nil) (sub_extend sub_empty unit_obj).
Definition a1_eqv : Tm K := former (self (pr_eqv 0)) d_nil sub_empty.
Definition prod_rows (k : prod_name) (ix : Data K) : option (row K) :=
  match k, ix with
  | pr_eqv 0, d_nil => Some {| premises := []; arity := empty; result := eqv star unit_obj top_obj |}
  | pr_cell 0, d_nil => Some {| premises := []; arity := empty;
      result := eqv (arr star unit_obj top_obj) (arrow_of cell star unit_obj top_obj a1_eqv) to_top |}
  | _, _ => None
  end.
End Products.
