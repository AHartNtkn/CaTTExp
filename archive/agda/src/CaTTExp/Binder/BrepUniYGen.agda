------------------------------------------------------------------------
-- uni_y's generic cell at the example base (BrepInitCohExamples' base,
-- LimHeadsExamples' coneShape): the instance of CaTTExp.Binder.
-- BrepUniYGenG, which holds the construction and its documentation.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepInitCohExamples using (𝕊; base)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepUniYMemo using (Memo)

module CaTTExp.Binder.BrepUniYGen (Δ : Signature.Ctx 𝕊) (yE : Nat) (Γ : Signature.Ctx 𝕊) (M : Memo) where

open import CaTTExp.Binder.BrepUniYGenG base coneShape Δ yE Γ M public
