------------------------------------------------------------------------
-- The globes λDⁿ as shapes, for every n (ledger E16, increment 5c).
--
-- `globeG n` is the globular presentation Σⁿ(point) (CaTTExp.Strict.
-- GlobBasis): 2n+1 generators, listed s₀, s₁, …, s_{n−1}, top,
-- t_{n−1}, …, t₀ (index i < n has degree i, index n degree n, index
-- 2n − i degree i). `globeShape n` is it as a shape of length n + 1.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Globes where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans; ≤-suc; <→≤)
open import CaTTExp.Strict.GlobBasis using (GData; Σg; point)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.Bag using (+-suc)

globeG : Nat → GData
globeG zero    = point
globeG (suc n) = Σg (globeG n)

private
  sound< : ∀ m n → (m <ℕ n) ≡ true → m < n
  sound< zero    (suc n) e = s≤s z≤n
  sound< (suc m) (suc n) e = s≤s (sound< m n e)

-- every generator of globeG n has degree ≤ n
globe-deg : ∀ n i → i < GData.N (globeG n) → GData.gd (globeG n) i ≤ n
globe-deg zero    i       _ = z≤n
globe-deg (suc n) zero    _ = z≤n
globe-deg (suc n) (suc k) l with k <ℕ GData.N (globeG n) in e
... | true  = s≤s (globe-deg n k (sound< k (GData.N (globeG n)) e))
... | false = z≤n

globeShape : Nat → Shape
globeShape n = globS (globeG n) (suc n) (λ i l → s≤s (globe-deg n i l))

globe-N : ∀ n → GData.N (globeG n) ≡ suc (n + n)
globe-N zero    = refl
globe-N (suc n) = cong (λ m → suc (suc m)) (trans (globe-N n) (sym (+-suc n n)))
