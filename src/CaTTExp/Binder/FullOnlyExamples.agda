------------------------------------------------------------------------
-- CaTTExp.Binder.FullOnly instantiated: CaTT + FULL over one constant
-- ⊤ : ⋆, under MarksBG with FULL-mark as its term hook.
--
-- The instance's hypotheses are met (constants have closed types, the
-- equality test on constants is reflexive), so MarkSub and MarkRen
-- hold for this kernel; and a small comprehension is checked:
--   Γ = (L Y : ⋆, f : L → Y),  SubL := Full(L; x. x ; f inv),
-- where FULL-mark makes (p ; ι) ; f inv for a point p : ⊤ → SubL, and
-- not q ; f for a point q : ⊤ → L of Γ.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Syntax as OSyn

module CaTTExp.Binder.FullOnlyExamples where

data NK : Set where
  ⊤c : NK

𝕊₀ : Old.Signature
𝕊₀ = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → OSyn.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  }

open import CaTTExp.Gray.Support 𝕊₀ using (TSet; endsOK; sameDownClosure)
open import CaTTExp.Gray.VarFull 𝕊₀ using (varFull)

-- The variable-form coherence side condition (as in FullBGExamples).
ccV : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → TSet → TSet → Bool
ccV Θ A St Su = endsOK Θ A ∧ (sameDownClosure Θ St Su ∧ (varFull Θ St ∧ varFull Θ Su))

open import CaTTExp.Binder.FullOnly 𝕊₀ (λ _ → tt) (λ _ → true) ccV
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 sideD mark
open import CaTTExp.Binder.Laws 𝕊 using (Closed)
open FC using (tag; comp; fullOf; iotaOf; fullMarksOf)

-- The hypotheses.
closed : Closed
closed ⊤c = tt

markSub′ = markSub closed
markRen′ = markRen closed

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

one : Tm
one = cst ⊤c

-- Γ = (L Y : ⋆, f : L → Y).
Γ : Ctx
Γ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

L Y f : Tm
L = var 0
Y = var 1
f = var 2

-- c(x) := x ; f, for the bound x : ⊤ → L (bound variable 2).
cOf : Tm → Tm
cOf x = comp x (arr ⋆ one L) Y f

Tb : Ctx
Tb = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸ arr ⋆ one L ▸[ minv ∷ [] ] tag (arr ⋆ one Y) (cOf (bvar 0 2))

SubL ιS : Tm
SubL = fullOf Tb
ιS  = iotaOf Tb

_ : tyOf Γ SubL ∷ tyOf Γ ιS ∷ [] ≡ just ⋆ ∷ just (arr ⋆ SubL L) ∷ []
_ = refl

-- A point p : ⊤ → SubL and a point q : ⊤ → L.
Γp : Ctx
Γp = Γ ▸ arr ⋆ one SubL ▸ arr ⋆ one L

p q : Tm
p = var 3
q = var 4

pι : Tm
pι = comp p (arr ⋆ one SubL) L ιS

-- (FULL-mark): c(p ; ι) is inv; c(q) is not.
_ : tyOf Γp (cOf pι) ≡ just (arr ⋆ one Y)
_ = refl

_ : mark Γp minv (cOf pι) ∷ mark Γp minv (cOf q) ∷ [] ≡ true ∷ false ∷ []
_ = refl

-- The mark is read by the term hook, not by a variable's marks.
_ : fullMarksOf (cOf pι) ≡ minv ∷ []
_ = refl
