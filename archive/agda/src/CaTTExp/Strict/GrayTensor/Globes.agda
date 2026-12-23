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

-- the top generator of λDⁿ is generator n
globe-top< : ∀ n → n < GData.N (globeG n)
globe-top< n = subst (n <_) (sym (globe-N n)) (s≤s (≤+ n n))
  where
  ≤+ : ∀ a b → a ≤ a + b
  ≤+ zero    b = z≤n
  ≤+ (suc a) b = s≤s (≤+ a b)

------------------------------------------------------------------------
-- Which row of a cell each generator stands for: sel n i = (d, b) for
-- the generator of degree d that is the d-source (b = false) or the
-- d-target (b = true); the top generator has d = n.

sel : Nat → Nat → Nat × Bool
sel zero    _       = 0 , false
sel (suc n) zero    = 0 , false
sel (suc n) (suc j) = if j <ℕ GData.N (globeG n) then (suc (fst (sel n j)) , snd (sel n j)) else (0 , true)

private
  complete< : ∀ m n → m < n → (m <ℕ n) ≡ true
  complete< zero    (suc n) _       = refl
  complete< (suc m) (suc n) (s≤s l) = complete< m n l

  irrefl< : ∀ n → (n <ℕ n) ≡ false
  irrefl< zero    = refl
  irrefl< (suc n) = irrefl< n

  1≤0 : 1 ≤ 0 → ⊥
  1≤0 ()

sel-deg : ∀ n i → i < GData.N (globeG n) → GData.gd (globeG n) i ≡ fst (sel n i)
sel-deg zero    i       _ = refl
sel-deg (suc n) zero    _ = refl
sel-deg (suc n) (suc j) l with j <ℕ GData.N (globeG n) in e
... | true  = cong suc (sel-deg n j (sound< j _ e))
... | false = refl

sel-s : ∀ n i → i < GData.N (globeG n) → 1 ≤ GData.gd (globeG n) i →
        sel n (GData.s (globeG n) i) ≡ (GData.gd (globeG n) i ∸ 1 , false)
sel-s zero    i       _ p = ⊥-elim (1≤0 p)
sel-s (suc n) zero    _ p = ⊥-elim (1≤0 p)
sel-s (suc n) (suc j) l p with j <ℕ GData.N (globeG n) in e
... | false = ⊥-elim (1≤0 p)
... | true with GData.gd (globeG n) j in e₂
...   | zero  = refl
...   | suc m rewrite complete< (GData.s (globeG n) j) _ (GData.sN (globeG n) j (sound< j _ e) (subst (1 ≤_) (sym e₂) (s≤s z≤n))) =
        cong (λ q → suc (fst q) , snd q) (trans (sel-s n j (sound< j _ e) (subst (1 ≤_) (sym e₂) (s≤s z≤n))) (cong (λ d → d ∸ 1 , false) e₂))

sel-t : ∀ n i → i < GData.N (globeG n) → 1 ≤ GData.gd (globeG n) i →
        sel n (GData.t (globeG n) i) ≡ (GData.gd (globeG n) i ∸ 1 , true)
sel-t zero    i       _ p = ⊥-elim (1≤0 p)
sel-t (suc n) zero    _ p = ⊥-elim (1≤0 p)
sel-t (suc n) (suc j) l p with j <ℕ GData.N (globeG n) in e
... | false = ⊥-elim (1≤0 p)
... | true with GData.gd (globeG n) j in e₂
...   | zero  rewrite irrefl< (GData.N (globeG n)) = refl
...   | suc m rewrite complete< (GData.t (globeG n) j) _ (GData.tN (globeG n) j (sound< j _ e) (subst (1 ≤_) (sym e₂) (s≤s z≤n))) =
        cong (λ q → suc (fst q) , snd q) (trans (sel-t n j (sound< j _ e) (subst (1 ≤_) (sym e₂) (s≤s z≤n))) (cong (λ d → d ∸ 1 , true) e₂))
