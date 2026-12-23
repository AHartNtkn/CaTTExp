------------------------------------------------------------------------
-- Chapter 6's limit heads as BREP's Δ-empty instance, checked (ledger
-- S52 (b)). For each term t of CaTTExp.Binder.LimHeadsExamples (lim
-- and its universal cone, with the specified cone shape), LimHeads'
-- certified checker types t at some A, and BREP's certified checker
-- types the translation tr t (CaTTExp.Binder.BrepLim) at exactly tr A
-- (`agree`). Diagrams: the arrow, two points (the product), the empty
-- diagram (⊤), and a globular 2-cell (x, y, f, g, α : f ⇒ g), all of
-- whose cone cells are checked. Rejections carry over: no fourth leg
-- over the arrow, no selector 1 for ∀.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.LimHeads using (LimF; limF; legF)
import CaTTExp.Binder.LimHeadsExamples as LE
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.Brep

module CaTTExp.Binder.BrepLimExamples where

import CaTTExp.Binder.Syntax P.K LimF as S

base : Base
base = record
  { K         = P.K
  ; _==K_     = λ ()
  ; ==K-sound = λ ()
  ; ty        = λ ()
  ; Valid     = λ ()
  ; valid?    = λ ()
  ; top?      = λ ()
  }

𝕊 = brepSig base coneShape

open import CaTTExp.Binder.Signature
open Signature 𝕊 using (Ctx; Tm; Ty; _==Ty_; varMark)
open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark
open import CaTTExp.Binder.BrepLim P.K (λ ()) (λ ()) (λ ()) coneShape

tyB : Ctx → Tm → Maybe Ty
tyB Γ t = infer Γ t >>= λ r → just (fst r)

eqM : Maybe Ty → Maybe Ty → Bool
eqM (just A) (just B) = A ==Ty B
eqM _        _        = false

agree : S.Ctx → S.Tm → Bool
agree Γ t = eqM (LE.inferTy Γ t >>= λ A → just (trTy A)) (tyB (trCtx Γ) (trTm t))

typesB : S.Ctx → S.Tm → Bool
typesB Γ t = is-just (tyB (trCtx Γ) (trTm t))

-- The arrow F : A → B.
_ : agree LE.Θ LE.L ∷ agree LE.Θ (LE.leg 0) ∷ agree LE.Θ (LE.leg 1) ∷ agree LE.Θ (LE.leg 2) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : typesB LE.Θ (LE.leg 3) ∷ typesB LE.Θ (S.bnd (limF LE.Arr) 1 S.ε LE.γ) ∷ [] ≡ false ∷ false ∷ []
_ = refl

-- ⊤ (the empty diagram) and the product.
_ : agree S.ε (S.bnd (limF P.ε) 0 S.ε S.⟨⟩) ∷
    agree (S.ε S.▸ S.⋆ S.▸ S.⋆) LE.Prod ∷
    agree (S.ε S.▸ S.⋆ S.▸ S.⋆) (S.bnd (legF LE.Two) 0 S.ε (S.⟨⟩ S.,ₛ S.var 0 S.,ₛ S.var 1)) ∷
    agree (S.ε S.▸ S.⋆ S.▸ S.⋆) (S.bnd (legF LE.Two) 1 S.ε (S.⟨⟩ S.,ₛ S.var 0 S.,ₛ S.var 1)) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- A 2-cell: x, y : ⋆, f, g : x → y, α : f ⇒ g.
D2 : P.Ctx
D2 = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1) P.▸ P.arr P.⋆ (P.var 0) (P.var 1)
         P.▸ P.arr (P.arr P.⋆ (P.var 0) (P.var 1)) (P.var 2) (P.var 3)

Γ2 : S.Ctx
Γ2 = S.ε S.▸ S.⋆ S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 0) (S.var 1) S.▸ S.arr S.⋆ (S.var 0) (S.var 1)
         S.▸ S.arr (S.arr S.⋆ (S.var 0) (S.var 1)) (S.var 2) (S.var 3)

γ2 : S.Sub
γ2 = S.fresh 0 5

_ : agree Γ2 (S.bnd (limF D2) 0 S.ε γ2) ∷ agree Γ2 (S.bnd (legF D2) 0 S.ε γ2) ∷
    agree Γ2 (S.bnd (legF D2) 1 S.ε γ2) ∷ agree Γ2 (S.bnd (legF D2) 2 S.ε γ2) ∷
    agree Γ2 (S.bnd (legF D2) 3 S.ε γ2) ∷ agree Γ2 (S.bnd (legF D2) 4 S.ε γ2) ∷
    typesB Γ2 (S.bnd (legF D2) 5 S.ε γ2) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl
