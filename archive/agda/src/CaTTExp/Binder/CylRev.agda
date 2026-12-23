------------------------------------------------------------------------
-- Reverse naturality cylinders in binder syntax (ledger S52 (b3)).
--
-- CaTTExp.Binder.Cyl's cylinder t↑ : a_t → b_t of a term built from
-- 1-dimensional coherences, run backwards: t↓ : b_t → a_t, for a datum
-- whose components at the selected 1-cells are read reversed
-- (th y : b_y → a_y; the components at objects, 1-cells, keep their
-- direction). Variables go to th; a coherence over pure Q, B goes to
-- the reverse filler CaTTExp.Naturality.DimOneRev.K₁R, substituted by
-- the lifted arguments, the touched ones lifted by t↓ recursively.
-- This is Cyl's `cyl` with K₁R in place of the filler family.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
open import CaTTExp.Naturality.DimOne using (K₁)
open import CaTTExp.Naturality.DimOneRev using (K₁R)

module CaTTExp.Binder.CylRev (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Binder.Pasting 𝕊 using (embTm; toPure; toPureTy)
open import CaTTExp.Binder.Cyl 𝕊 K₁ using (Datum; mm; mp; th; touched; mask; liftOne; junk)

fillKR : Ctx → Ty → _ → Tm
fillKR Q B Y with toPure Q | toPureTy B
... | just Q₀ | just B₀ = embTm (K₁R Q₀ B₀ Y)
... | _       | _       = junk

mutual
  cylR : Datum → Tm → Tm
  cylR D (var _)       = junk
  cylR D (bvar e i)    = if e ==ℕ 0 then th D i else junk
  cylR D (coh Q B γ)   = fillKR Q B (mask D γ) [ liftSR D γ ]tm
  cylR D (cst _)       = junk
  cylR D (bnd _ _ _ _) = junk

  liftSR : Datum → Sub → Sub
  liftSR D ⟨⟩       = ⟨⟩
  liftSR D (γ ,ₛ t) = liftOne (liftSR D γ) (opTm 0 (mm D) t) (opTm 0 (mp D) t) (cylR D t) (touched D t)
