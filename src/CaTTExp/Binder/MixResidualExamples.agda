------------------------------------------------------------------------
-- Examples for CaTTExp.Binder.MixResidual: the \ᵐ heads typed by the
-- certified checker, the former mark of e^m, the mark of η's Λ^m
-- argument by the closure clause, and the checker rejecting Λ^m on an
-- unmarked body. All by refl.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.MixResidual
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.MixResidualExamples where

data NK : Set where
  ⊤c : NK

base : XBase
base = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → Syntax.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  ; top?      = λ _ → true
  }
  where import CaTTExp.Binder.Syntax NK XF as Syntax

open Marks base coneShape
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open XConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (lstT; allT; evT; lamT; appT; subOf)
import CaTTExp.Binder.CheckWith as CW
module M = CW 𝕊 cattSide mixMark

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = M.infer Γ t >>= λ r → just (fst r)

------------------------------------------------------------------------
-- The context: objects A C X Y (0 … 3), then
--   4  c  : ⟪A, X⟫ → C        mix(A|X)  (gap 0 1 1)
--   5  c₀ : ⟪A, X⟫ → C        unmarked
--   6  f  : ⟪X⟫ → A\ᵐC
--   7  f₂ : ⟪X, Y⟫ → A\ᵐC
--   8  c₂ : ⟪A, X, Y⟫ → C     mix(A|XY) (gap 0 1 2)

A C X Y : Tm
A = var 0
C = var 1
X = var 2
Y = var 3

AC : Tm
AC = allT A C

Γ : Ctx
Γ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆
      ▸[ mmix (gap 0 1 1) ∷ [] ] arr ⋆ (lstT (A ∷ X ∷ [])) C
      ▸ arr ⋆ (lstT (A ∷ X ∷ [])) C
      ▸ arr ⋆ X AC
      ▸ arr ⋆ (lstT (X ∷ Y ∷ [])) AC
      ▸[ mmix (gap 0 1 2) ∷ [] ] arr ⋆ (lstT (A ∷ X ∷ Y ∷ [])) C

c c₀ f f₂ c₂ : Tm
c  = var 4
c₀ = var 5
f  = var 6
f₂ = var 7
c₂ = var 8

-- β and η at given arguments.
betaT : Bool → Tm → Tm → List Tm → Tm → Tm
betaT d A C Φ b = bnd (mr (if d then mBeta else mBetaI) (lengthL Φ)) 0 ε (subOf (A ∷ C ∷ Φ ++ b ∷ []))

etaT : Bool → Tm → Tm → List Tm → Tm → Tm
etaT d A C Φ g = bnd (mr (if d then mEta else mEtaI) (lengthL Φ)) 0 ε (subOf (A ∷ C ∷ Φ ++ g ∷ []))

-- The heads at n = 1 and n = 2.
types : tyOf Γ AC
      ∷ tyOf Γ (evT A C)
      ∷ tyOf Γ (lamT A C (X ∷ []) c)
      ∷ tyOf Γ (lamT A C (X ∷ Y ∷ []) c₂)
      ∷ tyOf Γ (betaT true A C (X ∷ []) c)
      ∷ tyOf Γ (betaT false A C (X ∷ []) c)
      ∷ tyOf Γ (etaT true A C (X ∷ []) f)
      ∷ tyOf Γ (etaT false A C (X ∷ Y ∷ []) f₂)
      ∷ []
      ≡ just ⋆
      ∷ just (arr ⋆ (lstT (A ∷ AC ∷ [])) C)
      ∷ just (arr ⋆ X AC)
      ∷ just (arr ⋆ (lstT (X ∷ Y ∷ [])) AC)
      ∷ just (arr (arr ⋆ (lstT (A ∷ X ∷ [])) C) (appT A C (X ∷ []) (lamT A C (X ∷ []) c)) c)
      ∷ just (arr (arr ⋆ (lstT (A ∷ X ∷ [])) C) c (appT A C (X ∷ []) (lamT A C (X ∷ []) c)))
      ∷ just (arr (arr ⋆ X AC) (lamT A C (X ∷ []) (appT A C (X ∷ []) f)) f)
      ∷ just (arr (arr ⋆ (lstT (X ∷ Y ∷ [])) AC) f₂ (lamT A C (X ∷ Y ∷ []) (appT A C (X ∷ Y ∷ []) f₂)))
      ∷ []
types = refl

-- The former mark of e^m, and the marks of ⟪A, f⟫ ; e^m by closure.
marks : mixMark Γ (mmix (gap 0 1 1)) (evT A C)
      ∷ mixMark Γ (mmix (gap 0 1 1)) (appT A C (X ∷ []) f)
      ∷ mixMark Γ (mmix (gap 0 1 2)) (appT A C (X ∷ Y ∷ []) f₂)
      ∷ [] ≡ true ∷ true ∷ true ∷ []
marks = refl

-- No others: a wrong block, an inv mark, the unmarked body.
nonmarks : mixMark Γ (mmix (gap 0 1 2)) (evT A C)
         ∷ mixMark Γ minv (evT A C)
         ∷ mixMark Γ (mmix (gap 0 1 2)) (appT A C (X ∷ []) f)
         ∷ mixMark Γ (mmix (gap 0 1 1)) c₀
         ∷ [] ≡ false ∷ false ∷ false ∷ false ∷ []
nonmarks = refl

-- Λ^m of η's argument is accepted: its body's mark is certified by the
-- closure clause. Λ^m of the unmarked c₀ is rejected.
certified : tyOf Γ (lamT A C (X ∷ []) (appT A C (X ∷ []) f))
          ∷ tyOf Γ (lamT A C (X ∷ Y ∷ []) (appT A C (X ∷ Y ∷ []) f₂))
          ∷ tyOf Γ (lamT A C (X ∷ []) c₀)
          ∷ []
          ≡ just (arr ⋆ X AC)
          ∷ just (arr ⋆ (lstT (X ∷ Y ∷ [])) AC)
          ∷ nothing
          ∷ []
certified = refl
