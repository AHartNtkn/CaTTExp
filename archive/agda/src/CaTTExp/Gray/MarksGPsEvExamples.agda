------------------------------------------------------------------------
-- Examples for the ps evidence layer (Gray.MarksGPsEvidence), evaluated
-- over the kernel's variable-form judgment (cc = ccV). Every verdict is
-- computed by `refl`.
--
-- Context Γ: the interchanger context HComp
--   x0 y1 f2 f'3 α4 : f ⇒ f'   z5 g6 g'7 β8 : g ⇒ g'
-- extended by a second 2-cell β′9 : g ⇒ g' marked ps and an invertible
-- 3-cell θ10 : β ⇛ β′ marked inv. β itself is unmarked.
------------------------------------------------------------------------
module CaTTExp.Gray.MarksGPsEvExamples where

open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅)
open Signature ∅
open import CaTTExp.Gray.CohCaseVarSound using (ccV)
import CaTTExp.Gray.SupportG ∅ ccV as SG
open import CaTTExp.Gray.MarksG ∅ ccV
open import CaTTExp.Gray.MarksGSaturation ccV
open import CaTTExp.Gray.MarksGPsEvidence ccV
open import CaTTExp.CheckWith ∅ SG.sideG using (checkCtx)
open import CaTTExp.Gray.Examples using (HComp; ichTy)

gg′ : Ty
gg′ = arr (arr ⋆ (v 1) (v 5)) (v 6) (v 7)

Γ : Ctx
Γ = HComp ▸ gg′ ▸ arr gg′ (v 8) (v 9)

_ : is-just (checkCtx Γ) ≡ true
_ = refl

β β′ θ ich : Tm
β  = v 8
β′ = v 9
θ  = v 10
ich = coh HComp ichTy (idₛ HComp)

ms : Marks
ms = (9 , mps) ∷ (10 , minv) ∷ []

-- the defect: β is equivalent to a ps cell but not derivably ps, and
-- the interchanger α ⊗ β is therefore not derivably inv by (PS-fac)
_ : (ms , Γ) ⊢ β ps ≡ false
_ = refl
_ : (ms , Γ) ⊢ ich inv ≡ false
_ = refl

-- the repair: β ps by conjugation along θ (either direction of θ is
-- accepted; here θ : β ⇛ β′)
evβ : PEv
evβ = conj θ β′ (base jud) pjud

_ : checkPv ms Γ β evβ ≡ true
_ = refl

-- and through can-intro, (PS-fac) now makes the interchanger inv,
-- and then (INV⇒PS) ps
_ : checkIv ms Γ ich (canIP [] ((8 , evβ) ∷ [])) ≡ true
_ = refl
_ : checkPv ms Γ ich (pinv (canIP [] ((8 , evβ) ∷ []))) ≡ true
_ = refl
_ : checkPv ms Γ ich (pcan [] ((8 , evβ) ∷ [])) ≡ true
_ = refl

-- wrong evidence is rejected
-- (i) the target is not ps (no mark on β′)
_ : checkPv ((10 , minv) ∷ []) Γ β evβ ≡ false
_ = refl
-- (ii) θ not invertible (no mark on θ)
_ : checkPv ((9 , mps) ∷ []) Γ β evβ ≡ false
_ = refl
-- (iii) θ does not connect β to the claimed t′ (α in place of β′)
-- (α marked ps here, so only the boundary test fails)
_ : checkPv ((4 , mps) ∷ ms) Γ β (conj θ (v 4) (base jud) pjud) ≡ false
_ = refl
-- (iv) θ does not have β as a boundary (conjugating α along θ)
_ : checkPv ms Γ (v 4) (conj θ β′ (base jud) pjud) ≡ false
_ = refl
-- (v) ps evidence on the earlier factor α does not give (PS-fac)
--     (one-sidedness is kept)
_ : checkIv ((4 , mps) ∷ []) Γ ich (canIP [] ((4 , pjud) ∷ [])) ≡ false
_ = refl

-- the other direction: θ′11 : β′ ⇛ β in the extended context Γ′
Γ′ : Ctx
Γ′ = Γ ▸ arr gg′ (v 9) (v 8)

_ : is-just (checkCtx Γ′) ≡ true
_ = refl

_ : checkPv ((9 , mps) ∷ (11 , minv) ∷ []) Γ′ β (conj (v 11) β′ (base jud) pjud) ≡ true
_ = refl
