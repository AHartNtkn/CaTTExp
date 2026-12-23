------------------------------------------------------------------------
-- Ledger S70 (b): a constant with an open type. The Signature record
-- does not force constant types to be closed. With ty c = x → x (it
-- mentions variable 0), the variable check accepts over (x : ⋆) the
-- "coherence" c ⇒ 1ₓ, which is not a coherence of the pasting context
-- (c is a fixed former, not one of its cells). The repaired cattSide
-- (CaTTExp.Binder.Typing) admits a constant only if its type is
-- closed, so it rejects the term.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Syntax

module CaTTExp.Binder.CohHeadFreeOpen where

data One : Set where
  c : One

data Zero : Set where


𝕊₁ : Signature
𝕊₁ = record
  { K = One ; _==K_ = λ _ _ → true ; ==K-sound = λ { c c _ → refl }
  ; B = Zero ; _==B_ = λ () ; ==B-sound = λ ()
  ; ty = λ _ → Syntax.arr ⋆₁ (Syntax.var 0) (Syntax.var 0)
  ; Valid = λ _ → ⊤ ; valid? = λ _ → just tt
  ; bside = λ () ; bargs = λ () ; bres = λ ()
  }
  where
  module Syntax = CaTTExp.Binder.Syntax One Zero
  ⋆₁ = Syntax.⋆

open Signature 𝕊₁ renaming (Tm to Tm′; Ty to Ty′; Ctx to Ctx′)
open import CaTTExp.Binder.Typing 𝕊₁ using () renaming (varSide to varSide₁; cattSide to cattSide₁)
import CaTTExp.Binder.CheckWith 𝕊₁ varSide₁ varMark as Old₁
import CaTTExp.Binder.CheckWith 𝕊₁ cattSide₁ varMark as New₁

D0′ : Ctx′
D0′ = ε ▸ ⋆

idx : Tm′
idx = coh D0′ (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ var 0)

CTy : Ty′
CTy = arr (arr ⋆ (var 0) (var 0)) (cst c) idx

badc : Tm′
badc = coh D0′ CTy (⟨⟩ ,ₛ var 0)

open-accepted : (Old₁.infer D0′ badc >>= λ r → just (fst r)) ≡ just CTy
open-accepted = refl

open-rejected : (New₁.infer D0′ badc >>= λ r → just (fst r)) ≡ nothing
open-rejected = refl
