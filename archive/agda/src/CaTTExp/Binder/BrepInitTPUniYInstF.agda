------------------------------------------------------------------------
-- S52(b4), uni_y: `BrepInitTPUniYInst.generic-inst` over BrepCoh's
-- full signature, now that (b1′) is complete (`BrepCohLaws.cohSig-laws`,
-- conditional on reflexivity of the constants' equality). Both the
-- generic typing and the argument typing are over cohSig, so the
-- restricted-signature caveat of `generic-inst` is gone: cohSigOn with
-- every former allowed is cohSig by definition.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh using (CBase; CF; cohSig)
open import CaTTExp.Binder.BrepCohLaws using (cohSig-laws)
import CaTTExp.Binder.Laws as Laws
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPUniYInstF
  (base : CBase) (==K-refl : ∀ k → T (CBase._==K_ base k k)) (shape : P.Ctx → Maybe P.Ctx)
  (side : Syntax.Ctx (CBase.K base) CF → Syntax.Ty (CBase.K base) CF →
          Syntax.Tm (CBase.K base) CF → Syntax.Tm (CBase.K base) CF → Bool)
  (mark : Syntax.Ctx (CBase.K base) CF → BM.Mark → Syntax.Tm (CBase.K base) CF → Bool)
  where

𝕊F : Signature
𝕊F = cohSig base shape

open Signature 𝕊F
open import CaTTExp.Binder.TypingWith 𝕊F side mark
open import CaTTExp.Binder.Rename 𝕊F side mark using (MarkRen)
open import CaTTExp.Binder.Subst 𝕊F side mark using (MarkSub; MarkVar)
open Laws 𝕊F using (Closed)
import CaTTExp.Binder.BrepInitTPUniYInst base shape (λ _ → true) side mark as UI

module _ (closed : Closed) (mren : MarkRen) (msub : MarkSub) (mvar : MarkVar) where

  generic-instF : ∀ {Γ′ Tel R G τ} → T (scTel? 0 Tel) → T (scTy? 0 R) →
                  openTel 0 Tel ⊢tm G ∶ opTy 0 (fresh 0 (len Tel)) R →
                  Γ′ ⊢args τ ∶ Tel →
                  Γ′ ⊢tm G [ τ ]tm ∶ opTy 0 τ R
  generic-instF = UI.generic-inst closed (cohSig-laws base ==K-refl shape) mren msub mvar
