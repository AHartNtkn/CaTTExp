------------------------------------------------------------------------
-- uni's TP case (BrepInitTPUniArgs.UniCase.uni-tp) at ℕ's sort X, end
-- to end: the translated INIT term bnd uni 0 Δℕ ts has the translated
-- INIT type, at ts = (X, z, s) followed twice by rec's components at it
-- (a model morphism from the initial algebra), with the translated
-- arguments checked against the translated telescope by the certified
-- argument checker.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.BrepInitCohExamples using (base; 𝕊)

module CaTTExp.Binder.BrepInitTPUniExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.BrepInitTPExamples
open import CaTTExp.Binder.Typing 𝕊 using (cattSide; varMark)
open import CaTTExp.Binder.TypingWith 𝕊 cattSide varMark
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark using (checkArgs)
open import CaTTExp.Binder.PureSide 𝕊 using (cattSide-pure)
open import CaTTExp.Binder.Init using (Former; rec; recY; uni)
open import CaTTExp.Binder.BrepInitTPCone base using (cell0)
import CaTTExp.Binder.BrepInitTPRen 𝕊 cattSide varMark as R
import CaTTExp.Binder.InitExamples as IE
open import CaTTExp.Binder.InitExamples using (⊤c)

import CaTTExp.Binder.BrepInitTPUniArgs βℕ coneShape
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) (λ _ _ _ → var 0) as UA

module IS = UA.I
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound (CBase.top? base) coneShape CF _==CF_ ==CF-sound old
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as BIx
open BIx.Translation (λ _ _ _ → var 0) using (trSub; trCtx; trTm; trTy)

hℕ : IS.Sub
hℕ = IS.⟨⟩ IS.,ₛ IS.bnd rec 0 IE.Δℕ tsℕ IS.,ₛ IS.bnd recY 1 IE.Δℕ tsℕ IS.,ₛ IS.bnd recY 2 IE.Δℕ tsℕ

tsU : IS.Sub
tsU = tsℕ IS.++ₛ hℕ IS.++ₛ hℕ

argsU : Γℕ ⊢args trSub tsU ∶ trCtx (IC.args uni 0 IE.Δℕ)
argsU = fromJust (checkArgs 60 Γℕ wfΓℕ (trSub tsU) (trCtx (IC.args uni 0 IE.Δℕ))) tt

ishℕ : ∀ i → T (i <ℕ IS.len IE.Δℕ) → UA.IShape IE.Δℕ i
ishℕ zero                _ = UA.iSort refl tt
ishℕ (suc zero)          _ = UA.iCst 0 ⊤c refl tt tt refl refl
ishℕ (suc (suc zero))    _ = UA.iSrt 0 0 refl tt tt tt tt refl refl refl
ishℕ (suc (suc (suc i))) ()

uniX : Γℕ ⊢tm trTm (IS.bnd uni 0 IE.Δℕ tsU) ∶ trTy (IS.opTy 0 tsU (IC.res uni 0 IE.Δℕ))
uniX = UA.UniCase.uni-tp cattSide varMark (λ _ → tt) (λ Q A s u p → subst T (sym (cattSide-pure Q A s u)) p)
         (λ {_} {_} {_} {t} r d _ p → R.varMark-ren {t = t} r d p) R.varMark-self cell0
         {Γℕ} {IE.Δℕ} tt tt tt refl tt wfΓℕΔ tt refl tt ishℕ entsΓℕ tt
         {0} tt tt refl tt refl refl refl refl refl {tsU} argsU
