------------------------------------------------------------------------
-- CaTTExp.Binder.CylTop on the whisker SUB needs, in the SubOnly
-- kernel (CaTT + SUB over one constant ⊤ : ⋆, under MarksBG, the
-- variable-form coherence case ccV), checked by the certified checker.
--
--   Γ = (L W : ⋆, u0 u1 : W → L, β : u0 ⇒ u1, x0 x1 : ⊤ → W, α : x0 ⇒ x1)
--   t = α ▹ h, with h the bound variable bvar 0 0 : W → L
--       (Sub's wh, i.e. Binder.Cyl.rwT 0 1 over BK 0 1, wK 0 1)
--   D = h ↦ (u0, u1, β), h selected.
--
-- Before Binder.PastingFull, cylT D t was junk here: wK 0 1's ends are
-- composites, which Binder.Pasting's toPureTy rejects. Every check is
-- `refl`.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.FullBGExamples using (𝕊₀; ccV; NK; ⊤c)

module CaTTExp.Binder.CylTopExamples where

open import CaTTExp.Binder.SubOnly 𝕊₀ (λ _ → tt) (λ _ → true) ccV
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 sideD mark
open SC using (wh; whTy)
open import CaTTExp.Naturality.DimOne using (K₁)
open import CaTTExp.Binder.Cyl 𝕊 K₁ using (Datum; datum; junk; cylTy)
open import CaTTExp.Binder.CylTop 𝕊 using (cylT; cylTyT)

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

one : Tm
one = cst ⊤c

L W u0 u1 β x0 x1 α : Tm
L = var 0 ; W = var 1 ; u0 = var 2 ; u1 = var 3 ; β = var 4
x0 = var 5 ; x1 = var 6 ; α = var 7

Γ : Ctx
Γ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ W L ▸ arr ⋆ W L ▸ arr (arr ⋆ W L) u0 u1
      ▸ arr ⋆ one W ▸ arr ⋆ one W ▸ arr (arr ⋆ one W) x0 x1

C : Ty
C = arr (arr ⋆ one W) x0 x1

h : Tm
h = bvar 0 0

t : Tm
t = wh α C L h

A : Ty
A = whTy C L h

D : Datum
D = datum (⟨⟩ ,ₛ u0) (⟨⟩ ,ₛ u1) (_==ℕ 0) (λ _ → β)

-- Not junk.
not-junk : (cylT D t ==Tm junk) ≡ false
not-junk = refl

-- The kernel types it, at b_t → a_t.
typed : tyOf Γ (cylT D t) ≡ just (cylTyT D t A)
typed = refl

-- The same coherence with its type turned forward (a_t → b_t, C1d's
-- direction) is rejected by the kernel's side condition.
open import CaTTExp.Binder.CylTop 𝕊 using (swapTy)

forward : Tm → Tm
forward (coh Q B γ) = coh Q (swapTy B) γ
forward u           = u

pseudo-rejected : tyOf Γ (forward (cylT D t)) ≡ nothing
pseudo-rejected = refl
