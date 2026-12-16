------------------------------------------------------------------------
-- S52(b4) step 2 on an example: CaTTExp.Binder.BrepInitTP's lemmas at
-- ℕ = (X : ⋆, z : ⊤ → X, s : X → X) over BREP with BrepCoh at
-- coneShape, with the certified checker's side condition and marks.
-- The opened telescope's well-formedness comes from the certified
-- checker (`ctx?`); everything else is the lemmas.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.InitExamples using (⊤c)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.BrepInitCohExamples using (base; 𝕊)

module CaTTExp.Binder.BrepInitTPExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide; varMark)
open import CaTTExp.Binder.TypingWith 𝕊 cattSide varMark
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark using (ctx?)
open import CaTTExp.Binder.BrepInitTP base coneShape cattSide varMark

fromJust : {A : Set} (m : Maybe A) → T (is-just m) → A
fromJust (just a) _ = a

Δℕ : Ctx
Δℕ = ε ▸ ⋆ ▸ arr ⋆ (cst ⊤c) (bvar 0 0) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)

wfℕ : (ε ⧺ openTel 0 Δℕ) ⊢ctx
wfℕ = fromJust (ctx? (ε ⧺ openTel 0 Δℕ)) tt

-- μ: ∀ℕ.X : ⋆.
μℕ : ε ⊢tm allXt Δℕ 0 ∶ ⋆
μℕ = allX-wf tt tt wfℕ tt tt tt tt refl

-- η at z : ⊤ → X: Λz : ⊤ → ∀ℕ.X.
ηz : ε ⊢tm lamOpK Δℕ 1 0 ⊤c ∶ opTy 0 ⟨⟩ (arr ⋆ (cst ⊤c) (allXt Δℕ 0))
ηz = lamOpK-wf tt tt wfℕ tt refl tt tt tt tt refl refl refl tt refl

-- It is BrepInit's lamOp at z.
-- The triangle and law arguments are placeholders: lamOp does not use them.
open AtBrepInitLam (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0)
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound (CBase.top? base) coneShape CF _==CF_ ==CF-sound old
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as BI
lamOp-z : BI.lamOp Δℕ 1 ≡ lamOpK Δℕ 1 0 ⊤c
lamOp-z = lamOpK≡ Δℕ 1 0 ⊤c refl refl
