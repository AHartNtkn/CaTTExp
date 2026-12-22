------------------------------------------------------------------------
-- 3-cells between composites of a chain of 2-cells (ledger S52 (b3)).
--
-- A small toolkit for building, in binder syntax, a 3-cell as a
-- vertical composite of steps, each either
--   * a coherence between two bracketings of the same chain of 2-cells
--     in a hom x → y (`cstep`: one coh over the chain's pasting context
--     Qn, both sides full), or
--   * a given 3-cell Φ on a sub-composite, whiskered into place along a
--     path (`gstep`; right whiskers at `vR` nodes, left at `vL`).
--
-- Composites are trees `E` over the chain's leaves: `vR` is the
-- vertical composite rwT 1 0 of CaTTExp.Derived (the one cylinders
-- use), `vL` the left form lwT 1 0. Every 3-cell carries its boundary
-- explicitly (`C3`), so no type inference is run while building; the
-- certified checker checks the result. Nothing here is proved well
-- typed: it is a term builder, used in CaTTExp.Binder.BrepInit and
-- checked on examples. Its typing in general (all but `cstep`) is in
-- CaTTExp.Binder.BrepInitTPPaste3.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.Paste3 (𝕊 : Signature) where

open Signature 𝕊
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy

private
  v : Nat → Tm
  v = var
  H : Ty
  H = arr ⋆ (v 0) (v 1)

data E : Set where
  lf : Nat → E
  vR vL : E → E → E

-- A 2-cell with its source and target 1-cells.
record Leaf : Set where
  constructor leaf
  field lt ls lu : Tm
open Leaf public

private
  bad : Tm
  bad = coh ε ⋆ ⟨⟩

nthL : List Leaf → Nat → Leaf
nthL [] _              = leaf bad bad bad
nthL (x ∷ _) zero      = x
nthL (_ ∷ xs) (suc n)  = nthL xs n

lenL : List Leaf → Nat
lenL []       = 0
lenL (_ ∷ xs) = suc (lenL xs)

-- The composite of a tree: term, source, target.
ev : Tm → Tm → List Leaf → E → Tm × Tm × Tm
ev x y ls (lf i) = lt (nthL ls i) , ls′ , lu (nthL ls i)
  where ls′ = Leaf.ls (nthL ls i)
ev x y ls (vR e₁ e₂) with ev x y ls e₁ | ev x y ls e₂
... | a , s , m | b , _ , t = Cy.rwT 1 0 a (arr (arr ⋆ x y) s m) t b , s , t
ev x y ls (vL e₁ e₂) with ev x y ls e₁ | ev x y ls e₂
... | a , s , m | b , _ , t = Cy.lwT 1 0 a s b (arr (arr ⋆ x y) m t) , s , t

trm : Tm × Tm × Tm → Tm
trm (a , _ , _) = a

-- The pasting context of a chain of n 2-cells in a hom x → y:
-- x, y, g₀, g₁, u₁ : g₀ ⇒ g₁, …, gₙ, uₙ.
gIx : Nat → Nat
gIx zero    = 2
gIx (suc j) = suc (suc (suc (j + j)))

Qn : Nat → Ctx
Qn zero    = ε ▸ ⋆ ▸ ⋆ ▸ H
Qn (suc n) = Qn n ▸ H ▸ arr H (v (gIx n)) (v (gIx (suc n)))

varLeaves : Nat → List Leaf
varLeaves n = go 0 n
  where
  go : Nat → Nat → List Leaf
  go i zero    = []
  go i (suc k) = leaf (v (suc (gIx (suc i)))) (v (gIx i)) (v (gIx (suc i))) ∷ go (suc i) k

actSub : Tm → Tm → List Leaf → Sub
actSub x y []       = ⟨⟩
actSub x y (l ∷ ls) = go (⟨⟩ ,ₛ x ,ₛ y ,ₛ Leaf.ls l) (l ∷ ls)
  where
  go : Sub → List Leaf → Sub
  go σ []       = σ
  go σ (l ∷ ls) = go (σ ,ₛ lu l ,ₛ lt l) ls

-- A 3-cell with its boundary: term, source and target 2-cells, and their
-- common source and target 1-cells.
record C3 : Set where
  constructor c3
  field ct cs cu h0 h1 : Tm
open C3 public

ty3 : Tm → Tm → C3 → Ty
ty3 x y c = arr (arr (arr ⋆ x y) (h0 c) (h1 c)) (cs c) (cu c)

-- A coherence between two shapes of the same chain.
cstep : Tm → Tm → List Leaf → E → E → C3
cstep x y ls e₁ e₂ =
  c3 (coh (Qn n) (arr (arr H (v 2) (v (gIx n))) (trm (ev (v 0) (v 1) vl e₁)) (trm (ev (v 0) (v 1) vl e₂)))
          (actSub x y ls))
     (trm (ev x y ls e₁)) (trm (ev x y ls e₂)) (Leaf.ls (nthL ls 0)) (snd (snd (ev x y ls e₁)))
  where
  n  = lenL ls
  vl = varLeaves n

data Dir′ : Set where
  L′ R′ : Dir′

-- Φ whiskered into the tree at a path.
whisk : Tm → Tm → List Leaf → E → List Dir′ → C3 → C3
whisk x y ls (vR e₁ e₂) (L′ ∷ p) Φ with whisk x y ls e₁ p Φ | ev x y ls e₂
... | Ψ | (b , _ , t) =
  c3 (Cy.rwT 1 1 (ct Ψ) (ty3 x y Ψ) t b)
     (Cy.rwT 1 0 (cs Ψ) (arr (arr ⋆ x y) (h0 Ψ) (h1 Ψ)) t b)
     (Cy.rwT 1 0 (cu Ψ) (arr (arr ⋆ x y) (h0 Ψ) (h1 Ψ)) t b)
     (h0 Ψ) t
whisk x y ls (vL e₁ e₂) (R′ ∷ p) Φ with ev x y ls e₁ | whisk x y ls e₂ p Φ
... | (a , s , _) | Ψ =
  c3 (Cy.lwT 1 1 a s (ct Ψ) (ty3 x y Ψ))
     (Cy.lwT 1 0 a s (cs Ψ) (arr (arr ⋆ x y) (h0 Ψ) (h1 Ψ)))
     (Cy.lwT 1 0 a s (cu Ψ) (arr (arr ⋆ x y) (h0 Ψ) (h1 Ψ)))
     s (h1 Ψ)
whisk x y ls e _ Φ = Φ

-- Φ at a path, with the new chain and shape after it.
gstep : Tm → Tm → List Leaf → E → List Dir′ → C3 → List Leaf → E → C3
gstep x y ls e p Φ ls′ e′ with whisk x y ls e p Φ
... | Ψ = c3 (ct Ψ) (cs Ψ) (trm (ev x y ls′ e′)) (h0 Ψ) (h1 Ψ)

-- Vertical composite of 3-cells, and of a list of them.
vc3 : Tm → Tm → C3 → C3 → C3
vc3 x y Φ Ψ = c3 (Cy.rwT 2 0 (ct Φ) (ty3 x y Φ) (cu Ψ) (ct Ψ)) (cs Φ) (cu Ψ) (h0 Φ) (h1 Φ)

vcs : Tm → Tm → C3 → List C3 → C3
vcs x y acc []       = acc
vcs x y acc (c ∷ cs) = vcs x y (vc3 x y acc c) cs
