------------------------------------------------------------------------
-- Condition (PW) of spec §9.3: the counterexample to the pointwise
-- model on the lax cotensor, at the level of Steiner complexes.
-- Sources: notes/reviews/init-lax-level-second-reading-2026-12-22.md
-- §1 and its Addendum, and notes/reviews/kernel-soundness-2026-12-22.md
-- §5.
--
-- Δ = (X, x, f, g : X → X, α : f ⇒ g) with α unmarked, and the model
-- A = I ⊗ I: f(y, t) = (y, 0), g(y, t) = (y, 1), α collapses the middle
-- factor. At the edge κ = β ⊗ 0 the pointwise α′ would need a map
-- D¹ ⊗ D¹ → A that sends the first factor to α's direction (A's second
-- factor) and the second factor to κ's (A's first factor). On edges
-- that is the swap of the two factors of D¹ ⊗ D¹ = A.
--
-- Checked here: no map of augmented directed complexes
-- K(D¹) ⊗ K(D¹) → K(D¹) ⊗ K(D¹) acts as the swap on edges.
-- Degree-0 and degree-1 parts are forced. The unique 2-generator e ⊗ e
-- must go to n · (e ⊗ e) for some n : ℕ, the only nonnegative 2-chains
-- (ADC maps preserve the positive cone). n ≥ 0 is load-bearing: n = −1,
-- the Koszul-signed swap, would commute at every edge, so the obstruction
-- is exactly the direction of the cell.
-- Its boundary must be the swap of ∂(e ⊗ e). The coefficient at the
-- edge o₁ ⊗ e is then n on one side and −1 on the other (`no-swap`).
-- The identity on edges passes the same test with n = 1 (`id-ok`), so
-- the test is not vacuous.
-- ∂ is computed by the Leibniz rule ∂(x ⊗ y) = ∂x ⊗ y + (−1)^{|x|} x ⊗ ∂y
-- from ∂e = o₁ − o₀ (`∂⊗`); `∂top` records the result.
--
-- Scope and honesty notes.
--   * Steiner's theorem (strict ω-functors ν(K) → ν(L) out of a strong
--     Steiner K are the ADC maps K → L) is cited, not formalized; it
--     applies since K(D¹) ⊗ K(D¹) is strong Steiner with ν of it
--     D¹ ⊗ D¹ = A. With
--     it, `no-swap` says that there is no strict ω-functor D¹ ⊗ D¹ → A
--     swapping the factors, hence no pointwise α′ at κ, so A/⟦D¹⟧ has no
--     model with pointwise f′, g′ and evaluation maps that are model
--     morphisms. That last step is the review's paper argument.
--   * Strict models only. The (∞,ω) statement is the review's.
--   * No kernel rule is affected (see the review). This module only
--     witnesses why the derived lax-level clause needs (PW).
------------------------------------------------------------------------
module CaTTExp.HIT.LaxCotensorPW where

open import CaTTExp.Prelude

-- The basis of K(D¹): two ends and the edge.
data B1 : Set where
  o₀ o₁ e : B1

deg1 : B1 → Nat
deg1 e = 1
deg1 _ = 0

-- Signed chains as lists of (sign, basis element); true is +.
Chain : Set → Set
Chain A = List (Bool × A)

∂1 : B1 → Chain B1
∂1 e = (true , o₁) ∷ (false , o₀) ∷ []
∂1 _ = []

flip : Nat → Bool → Bool
flip zero    s = s
flip (suc n) s = not (flip n s)

mapC : ∀ {A C : Set} → (A → C) → Chain A → Chain C
mapC f []             = []
mapC f ((s , a) ∷ cs) = (s , f a) ∷ mapC f cs

eqB : Bool → Bool → Bool
eqB true  b = b
eqB false b = not b

signC : ∀ {A : Set} → Bool → Chain A → Chain A
signC s []              = []
signC s ((s′ , a) ∷ cs) = (eqB s s′ , a) ∷ signC s cs

-- The Leibniz rule on K(D¹) ⊗ K(D¹).
∂⊗ : B1 × B1 → Chain (B1 × B1)
∂⊗ (x , y) = mapC (λ a → (a , y)) (∂1 x) ++ signC (flip (deg1 x) true) (mapC (λ b → (x , b)) (∂1 y))

-- The coefficient of a basis element, as a pair (positive, negative).
_==B_ : B1 → B1 → Bool
o₀ ==B o₀ = true
o₁ ==B o₁ = true
e  ==B e  = true
_  ==B _  = false

coef : (B1 × B1) → Chain (B1 × B1) → Nat × Nat
coef a [] = 0 , 0
coef (a , b) ((s , (c , d)) ∷ cs) with (a ==B c) ∧ (b ==B d) | coef (a , b) cs
... | false | r       = r
... | true  | (p , q) = if s then (suc p , q) else (p , suc q)

swap : B1 × B1 → B1 × B1
swap (x , y) = (y , x)

-- n · c as a coefficient: n times the pair.
mul : Nat → Nat → Nat
mul zero    p = 0
mul (suc n) p = p + mul n p

scale : Nat → Nat × Nat → Nat × Nat
scale n (p , q) = (mul n p , mul n q)

-- Equality of formal differences.
_≈_ : Nat × Nat → Nat × Nat → Set
(p , q) ≈ (p′ , q′) = p + q′ ≡ p′ + q

top : B1 × B1
top = (e , e)

-- A map acting as φ on edges sends e ⊗ e to n · (e ⊗ e) and must
-- commute with ∂ at every edge.
CommutesAt : (B1 × B1 → B1 × B1) → Nat → (B1 × B1) → Set
CommutesAt φ n a = scale n (coef a (∂⊗ top)) ≈ coef a (mapC φ (∂⊗ top))

-- The computed boundary: ∂(e ⊗ e) = o₁⊗e − o₀⊗e − e⊗o₁ + e⊗o₀.
∂top : ∂⊗ top ≡ (true , (o₁ , e)) ∷ (false , (o₀ , e)) ∷ (false , (e , o₁)) ∷ (true , (e , o₀)) ∷ []
∂top = refl

mul-0 : ∀ n → mul n 0 ≡ 0
mul-0 zero    = refl
mul-0 (suc n) = mul-0 n

plus1-ne-0 : ∀ x → x + 1 ≡ 0 → ⊥
plus1-ne-0 zero    ()
plus1-ne-0 (suc x) ()

-- No n works for the swap: at o₁ ⊗ e the equation reads n + 1 = 0.
no-swap : ∀ n → ¬ CommutesAt swap n (o₁ , e)
no-swap n h = plus1-ne-0 (mul n 1) (trans h (mul-0 n))

-- The identity on edges commutes at every edge with n = 1.
id-ok : ∀ a → CommutesAt (λ z → z) 1 a
id-ok (o₀ , o₀) = refl
id-ok (o₀ , o₁) = refl
id-ok (o₀ , e)  = refl
id-ok (o₁ , o₀) = refl
id-ok (o₁ , o₁) = refl
id-ok (o₁ , e)  = refl
id-ok (e , o₀)  = refl
id-ok (e , o₁)  = refl
id-ok (e , e)   = refl
