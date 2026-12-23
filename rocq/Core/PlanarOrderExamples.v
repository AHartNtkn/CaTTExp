(* The order of Γ₀ is not determined for planar patterns.

   The coherence rule stores Γ₀, A₀ and the order [keep] in which Γ₀ lists the
   variables that are left (Core/Contract.v, [coh_rows_with]). It asks only that
   [keep] lists the variables that are left, in some order ([reordered]). For the
   globular condition only one order passes (Core/ContractOrder.v,
   [contraction_unique]), because a pasting context has no other order. The planar
   condition of Core/PlanarTree.v reads Γ₀ through the types of its entries and
   not through their order, so other orders pass too. Then one Δ, A and one
   substitution have several coherences, all of the same type, that are
   different terms.

   The sheet (spec/kernel-summary.md, "Contraction") lists Γ₀ in the order of Δ.
   These examples are in the kernel's one table (Core/Kernel.v). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.Kernel Core.KernelPlanarExamples.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation rl := (@rule Empty_set).

(* x₀ x₁ x₂ : ⋆, f : (x₀, x₁ ▸ x₂). The coherence f ↦ f of type (x₀, x₁ ▸ x₂), with Γ₀ = Δ,
   and with Γ₀ listing x₁ before x₀. *)
Definition D0 : Ctx K := extend (stars 3) (hom [0; 1] 2).
Definition A0 : Ty K := hom [0; 1] 2.
Definition G1 : Ctx K := extend (stars 3) (hom [1; 0] 2).
Definition t0 : Tm K := former (rl plain_name) (index D0 A0 D0 A0 (ids 4)) (ids 4).
Definition t1 : Tm K := former (rl plain_name) (index D0 A0 G1 (hom [1; 0] 2) (sl [var 1; var 0; var 2; var 3])) (ids 4).
Example both_typed : (accepts D0 t0 A0, accepts D0 t1 A0) = (true, true). Proof. vm_compute. reflexivity. Qed.
Example different : t0 <> t1. Proof. discriminate. Qed.

(* The same with one arrow x → y, read as a multimap with one input *)
Definition Dg : Ctx K := extend (stars 2) (arr star (var 0) (var 1)).
Definition Ag : Ty K := arr star (var 0) (var 1).
Definition tg : Tm K := former (rl plain_name) (index Dg Ag (extend (stars 2) (arr star (var 1) (var 0))) (arr star (var 1) (var 0)) (sl [var 1; var 0; var 2])) (ids 3).
Example arrow_other_order : (accepts Dg (c_ Dg Ag) Ag, accepts Dg tg Ag, eqb_tm _ (same_name _ bare_kernel) (c_ Dg Ag) tg) = (true, true, false). Proof. vm_compute. reflexivity. Qed.

(* With cells at a vertex: the whisker of a 2-cell α : f ⇒ f′ between multimaps (x₀, x₁ ▸ x₂) by
   g : (x₂ ▸ x₃), with Γ₀ listing x₁ before x₀ *)
Definition Wh : Ctx K := extend (extend (extend (extend (stars 4) (hom [0; 1] 2)) (hom [0; 1] 2)) (arr (hom [0; 1] 2) (var 4) (var 5))) (hom [2] 3).
Definition order_swapped := [1; 0; 2; 3; 4; 5; 6; 7].
Definition wh_ty : Ty K := arr (hom [0; 1] 3) (cs (extend (extend (stars 4) (hom [0; 1] 2)) (hom [2] 3)) (hom [0; 1] 3) [var 0; var 1; var 2; var 3; var 4; var 7])
                                         (cs (extend (extend (stars 4) (hom [0; 1] 2)) (hom [2] 3)) (hom [0; 1] 3) [var 0; var 1; var 2; var 3; var 5; var 7]).
Example whisker_other_order : (accepts Wh (c_ Wh wh_ty) wh_ty, accepts Wh (coh_in rl order_swapped Wh wh_ty (ids 8)) wh_ty, eqb_tm _ (same_name _ bare_kernel) (c_ Wh wh_ty) (coh_in rl order_swapped Wh wh_ty (ids 8))) = (true, true, false).
Proof. vm_compute. reflexivity. Qed.
