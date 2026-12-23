------------------------------------------------------------------------
-- The other inverse law of a composite's two cylinders, in the binder
-- syntax (ledger S79 (c″)).
--
-- CaTTExp.Binder.CylInv gives t↓ ; t↑ ⇛ id. With, for every entry i
-- that is a 1-cell, a 3-cell la i : th D i ; th DR i ⇛ id (in BREP:
-- β's other law β⁻ ; β ⇛ id taken with D's component β⁻), this gives
--
--   lawCylR D DR la t : t↑ ; t↓ ⇛ id.
--
-- For t = coh Q B γ it is the pure law of
-- CaTTExp.Naturality.DimOneInvR (over DimOne's cylinder context
-- extended by e↓, ι′_e for each touched edge e of Q), substituted by
-- Cyl's liftS D γ followed by, for each touched edge, CylRev's reverse
-- cylinder of its image and (recursively) the law at its image.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Naturality.DimOneInvR as DIR

module CaTTExp.Binder.CylInvR (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Binder.Pasting 𝕊 using (embTm; toPure; toPureTy)
open import CaTTExp.Binder.Cyl 𝕊 K₁ using (Datum; mm; mp; th; touched; mask; liftS; junk)
open import CaTTExp.Binder.CylRev 𝕊 using (cylR)
open import CaTTExp.Binder.CylInv 𝕊 using (isEdgePos)

invKFR : Ctx → Ty → _ → Tm
invKFR Q B Y with toPure Q | toPureTy B
... | just Q₀ | just B₀ = embTm (DIR.GenericR.invKR Q₀ B₀ Y)
... | _       | _       = junk

module _ (D DR : Datum) (la : Nat → Tm) where
  mutual
    lawCylR : Tm → Tm
    lawCylR (var _)       = junk
    lawCylR (bvar e i)    = if e ==ℕ 0 then la i else junk
    lawCylR (coh Q B γ)   = invKFR Q B (mask D γ) [ liftS D γ ++ₛ extS γ ]tm
    lawCylR (cst _)       = junk
    lawCylR (bnd _ _ _ _) = junk

    extS : Sub → Sub
    extS ⟨⟩       = ⟨⟩
    extS (γ ,ₛ t) = if isEdgePos (lenₛ γ) ∧ touched D t
                    then extS γ ,ₛ cylR DR t ,ₛ lawCylR t
                    else extS γ
