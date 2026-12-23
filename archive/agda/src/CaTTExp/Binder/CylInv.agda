------------------------------------------------------------------------
-- The inverse law of a composite's two cylinders, in the binder
-- syntax (ledger S52 (b3)). The other law, t↑ ; t↓ ⇛ id, is
-- CaTTExp.Binder.CylInvR.
--
-- For a term t built from the entries by 1-dimensional coherences,
-- Cyl's cylinder t↑ (DimOne's K₁, the edge cylinders from the datum D)
-- and CylRev's reverse cylinder t↓ (K₁R, the reversed edge cylinders
-- from DR) satisfy
--
--   lawCyl D DR la t : t↓ ; t↑ ⇛ id,
--
-- given, for every entry i that is a 1-cell, a 3-cell la i : th DR i ;
-- th D i ⇛ id (in BREP: β's law β⁻ ; β ⇛ id, BrepCoh's `law lawL
-- pBeta`). For t = coh Q B γ it is the pure law of
-- CaTTExp.Naturality.DimOneInv (over DimOne's cylinder context extended
-- by e↓, ι_e for each touched edge e of Q), substituted by Cyl's
-- liftS D γ followed by, for each touched edge, CylRev's reverse
-- cylinder of its image and (recursively) the law at its image.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Naturality.DimOneInv as DI

module CaTTExp.Binder.CylInv (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Binder.Pasting 𝕊 using (embTm; toPure; toPureTy)
open import CaTTExp.Binder.Cyl 𝕊 K₁ using (Datum; mm; mp; th; touched; mask; liftS; junk)
open import CaTTExp.Binder.CylRev 𝕊 using (cylR)

invKF : Ctx → Ty → _ → Tm
invKF Q B Y with toPure Q | toPureTy B
... | just Q₀ | just B₀ = embTm (DI.Generic.invK Q₀ B₀ Y)
... | _       | _       = junk

-- The positions of a chain context's edges: 2, 4, 6, ….
isEdgePos : Nat → Bool
isEdgePos zero          = false
isEdgePos (suc zero)    = false
isEdgePos (suc (suc p)) = evenN p
  where
  evenN : Nat → Bool
  evenN zero          = true
  evenN (suc zero)    = false
  evenN (suc (suc q)) = evenN q

module _ (D DR : Datum) (la : Nat → Tm) where
  mutual
    lawCyl : Tm → Tm
    lawCyl (var _)       = junk
    lawCyl (bvar e i)    = if e ==ℕ 0 then la i else junk
    lawCyl (coh Q B γ)   = invKF Q B (mask D γ) [ liftS D γ ++ₛ extS γ ]tm
    lawCyl (cst _)       = junk
    lawCyl (bnd _ _ _ _) = junk

    extS : Sub → Sub
    extS ⟨⟩       = ⟨⟩
    extS (γ ,ₛ t) = if isEdgePos (lenₛ γ) ∧ touched D t
                    then extS γ ,ₛ cylR DR t ,ₛ lawCyl t
                    else extS γ
