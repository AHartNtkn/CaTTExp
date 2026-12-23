------------------------------------------------------------------------
-- RCProc.StrictTop on small examples (every check is `refl`).
------------------------------------------------------------------------
module CaTTExp.RCProc.StrictTopExamples where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Strict.PsFacts ∅ using (tup)
open import CaTTExp.DerivedBoundary using (rwT; lwT)
open import CaTTExp.Naturality.Whisker using (WQ; cW)
open import CaTTExp.RCProc.StrictTop using (topT)

-- The whisker α ∗₀ h over WQ = (x, y, f, g, α, z, h): its top is α.
_ : topT cW ≡ tup 4 ∷ []
_ = refl

-- A vertical composite of two 2-variables α, β over
-- (x, y, f, g, k, α : f ⇒ g, β : g ⇒ k): its top holds α and β (in Wb's
-- order, which lists levels downward; tops are compared as bags).
Γ₂ : Ctx
Γ₂ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1)
       ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3) ▸ arr (arr ⋆ (var 0) (var 1)) (var 3) (var 4)

αβ : Tm
αβ = rwT 1 0 (var 5) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)) (var 4) (var 6)

_ : topT αβ ≡ tup 6 ∷ tup 5 ∷ []
_ = refl

-- A variable is its own top.
_ : topT (var 2) ≡ tup 2 ∷ []
_ = refl
