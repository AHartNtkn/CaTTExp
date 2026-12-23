------------------------------------------------------------------------
-- Explicit boundary words of x ⊗ y for globular cells of dimension ≤ 2
-- (ledger E16, increment 5b).
--
-- For φ, ψ cells of λDⁱ, λDʲ (i, j ≤ 2; composition diagrammatic,
-- y #ₖ z = "y then z"; s, t the faces, s₀, t₀ the 0-faces), the atom
-- φ ⊗ ψ of λDⁱ ⊗ λDʲ has source and target (one dimension lower):
--
--   dim φ, dim ψ   source / target
--   1, 0           sφ ⊗ c      /  tφ ⊗ c           (c a point)
--   0, 1           a ⊗ sψ      /  a ⊗ tψ           (a a point)
--   2, 0 ; 0, 2    likewise
--   1, 1           (sφ ⊗ ψ) #₀ (φ ⊗ tψ)
--                / (φ ⊗ sψ) #₀ (tφ ⊗ ψ)
--   2, 1           (sφ ⊗ ψ) #₁ ((φ ⊗ sψ) #₀ (t₀φ ⊗ ψ))
--                / ((s₀φ ⊗ ψ) #₀ (φ ⊗ tψ)) #₁ (tφ ⊗ ψ)
--   1, 2           ((sφ ⊗ ψ) #₀ (φ ⊗ t₀ψ)) #₁ (φ ⊗ tψ)
--                / (φ ⊗ sψ) #₁ ((φ ⊗ s₀ψ) #₀ (tφ ⊗ ψ))
--   2, 2           ((sφ ⊗ ψ) #₁ ((φ ⊗ s₀ψ) #₀ (t₀φ ⊗ tψ)))
--                     #₂ ((φ ⊗ sψ) #₁ ((tφ ⊗ s₀ψ) #₀ (t₀φ ⊗ ψ)))
--                / (((s₀φ ⊗ ψ) #₀ (sφ ⊗ t₀ψ)) #₁ (φ ⊗ tψ))
--                     #₂ (((s₀φ ⊗ sψ) #₀ (φ ⊗ t₀ψ)) #₁ (tφ ⊗ ψ))
--
-- (the lax orientation: ∂(x ⊗ y) = ∂x ⊗ y + (−1)^|x| x ⊗ ∂y, Steiner,
-- Ara–Maltsiniotis). These words are not assumed: `Check.wordSys` turns
-- them into a `WordSys` only after evaluating every word in ν(S) and
-- comparing it with the boundary of the atom, for S = λD¹⊗λD¹,
-- λD²⊗λD¹, λD¹⊗λD², λD²⊗λD². With `ShapeFree.WithWords`, a functor
-- ν(λDⁱ ⊗ λDʲ) → 𝒞 into any setoid ω-category is then exactly a choice
-- of cells for the atoms with these boundaries (up to ≈; existence by
-- `extendW`, uniqueness by the word-independent `ShapeFree.unique`).
-- The reading "index idx u v is the generator u ⊗ v" is the layout
-- convention of CaTTExp.Strict.TensorBasis (first factor = row, rows of
-- odd degree reversed; cf. `gen⊗`), not proved here; what is checked is
-- that the word at each index computes the boundaries of that atom.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Free.GlobeWords where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Expr using (Expr; gen; cmp)
open import CaTTExp.Strict.BdElim using (Sd; σ⁻; σ⁺)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.Examples1 using (arrowS; globeS)
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree using (WordSys)
open import CaTTExp.Strict.GrayTensor.Free.WordCheck

-- A globe's cells in the layout of CaTTExp.Strict.GlobBasis:
-- λD¹ = (x, f, y) (GlobBasis' names), λD² = (a, f, α, g, b) with α : f ⇒ g.
record GDesc : Set where
  field
    n    : Nat
    dim  : Nat → Nat
    s t  : Nat → Nat

arrowD : GDesc
arrowD = record { n = 3 ; dim = d ; s = λ _ → 0 ; t = λ _ → 2 }
  where
  d : Nat → Nat
  d 1 = 1
  d _ = 0

globeD : GDesc
globeD = record { n = 5 ; dim = d ; s = sf ; t = tf }
  where
  d : Nat → Nat
  d 1 = 1
  d 2 = 2
  d 3 = 1
  d _ = 0
  sf tf : Nat → Nat
  sf 2 = 1
  sf _ = 0
  tf 2 = 3
  tf _ = 4

private
  odd : Nat → Bool
  odd zero          = false
  odd (suc zero)    = true
  odd (suc (suc k)) = odd k

  _*_ : Nat → Nat → Nat
  zero  * b = zero
  suc a * b = b + a * b

  -- quotient and remainder by m (m ≥ 1), by repeated subtraction
  divmod : Nat → Nat → Nat × Nat
  divmod m i = go i i
    where
    go : Nat → Nat → Nat × Nat
    go zero    r = 0 , r
    go (suc f) r with r <ℕ m
    ... | true  = 0 , r
    ... | false = let (q , r′) = go f (r ∸ m) in suc q , r′

module Words2 (A B : GDesc) where
  private
    module A = GDesc A
    module B = GDesc B

  -- rows are reversed by the parity of the row index u; TensorBasis
  -- reverses rows of odd degree. The two agree for λD¹ (degrees 0,1,0)
  -- and λD² (0,1,2,1,0), the only descriptions used here.
  idx : Nat → Nat → Nat
  idx u v = u * B.n + (if odd u then B.n ∸ 1 ∸ v else v)

  dec : Nat → Nat × Nat
  dec i = let (u , r) = divmod B.n i in u , (if odd u then B.n ∸ 1 ∸ r else r)

  infixl 4 _⊗_
  _⊗_ : Nat → Nat → Expr Nat
  u ⊗ v = gen (idx u v)

  c₀ c₁ c₂ : Expr Nat → Expr Nat → Expr Nat
  c₀ = cmp 0
  c₁ = cmp 1
  c₂ = cmp 2

  word : Sd → Nat → Nat → Nat → Nat → Expr Nat
  -- φ, ψ, dim φ, dim ψ
  word σ⁻ φ ψ 1 0 = A.s φ ⊗ ψ
  word σ⁺ φ ψ 1 0 = A.t φ ⊗ ψ
  word σ⁻ φ ψ 2 0 = A.s φ ⊗ ψ
  word σ⁺ φ ψ 2 0 = A.t φ ⊗ ψ
  word σ⁻ φ ψ 0 1 = φ ⊗ B.s ψ
  word σ⁺ φ ψ 0 1 = φ ⊗ B.t ψ
  word σ⁻ φ ψ 0 2 = φ ⊗ B.s ψ
  word σ⁺ φ ψ 0 2 = φ ⊗ B.t ψ
  word σ⁻ φ ψ 1 1 = c₀ (A.s φ ⊗ ψ) (φ ⊗ B.t ψ)
  word σ⁺ φ ψ 1 1 = c₀ (φ ⊗ B.s ψ) (A.t φ ⊗ ψ)
  word σ⁻ φ ψ 2 1 = c₁ (A.s φ ⊗ ψ) (c₀ (φ ⊗ B.s ψ) (A.t (A.t φ) ⊗ ψ))
  word σ⁺ φ ψ 2 1 = c₁ (c₀ (A.s (A.s φ) ⊗ ψ) (φ ⊗ B.t ψ)) (A.t φ ⊗ ψ)
  word σ⁻ φ ψ 1 2 = c₁ (c₀ (A.s φ ⊗ ψ) (φ ⊗ B.t (B.t ψ))) (φ ⊗ B.t ψ)
  word σ⁺ φ ψ 1 2 = c₁ (φ ⊗ B.s ψ) (c₀ (φ ⊗ B.s (B.s ψ)) (A.t φ ⊗ ψ))
  word σ⁻ φ ψ 2 2 =
    c₂ (c₁ (A.s φ ⊗ ψ) (c₀ (φ ⊗ B.s (B.s ψ)) (A.t (A.t φ) ⊗ B.t ψ)))
       (c₁ (φ ⊗ B.s ψ) (c₀ (A.t φ ⊗ B.s (B.s ψ)) (A.t (A.t φ) ⊗ ψ)))
  word σ⁺ φ ψ 2 2 =
    c₂ (c₁ (c₀ (A.s (A.s φ) ⊗ ψ) (A.s φ ⊗ B.t (B.t ψ))) (φ ⊗ B.t ψ))
       (c₁ (c₀ (A.s (A.s φ) ⊗ B.s ψ) (φ ⊗ B.t (B.t ψ))) (A.t φ ⊗ ψ))
  word _  φ ψ _ _ = φ ⊗ ψ

  Wn : Sd → Nat → Expr Nat
  Wn s i = let (u , v) = dec i in word s u v (A.dim u) (B.dim v)

-- The four checked word systems.
words11 : WordSys (arrowS ⊗S arrowS)
words11 = Check.wordSys (arrowS ⊗S arrowS) (Words2.Wn arrowD arrowD)

words21 : WordSys (globeS ⊗S arrowS)
words21 = Check.wordSys (globeS ⊗S arrowS) (Words2.Wn globeD arrowD)

words12 : WordSys (arrowS ⊗S globeS)
words12 = Check.wordSys (arrowS ⊗S globeS) (Words2.Wn arrowD globeD)

words22 : WordSys (globeS ⊗S globeS)
words22 = Check.wordSys (globeS ⊗S globeS) (Words2.Wn globeD globeD)
