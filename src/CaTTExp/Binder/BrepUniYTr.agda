------------------------------------------------------------------------
-- The translation of INIT into BREP with BrepCoh, uni_y included
-- (ledger S52 (b3), B.1 step 5; notes/brep-uni-y.md).
--
-- BrepInit's translation takes the image of uni_y as a parameter
-- (`Translation`). Here it is CaTTExp.Binder.BrepUniYGen's cell, built
-- once in the generic context ΓB Δ of uni_y's arguments (a model σ and
-- model morphisms h, h′ out of the generic model, as BREP telescopes:
-- `morPreB`, INIT's `morTel` with the generic model ηL in place of
-- INIT's η) and then instantiated at the actual arguments by
-- substitution.
--
-- Covered: y an operation X_j → X_i between sorts (any j, i), or from
-- an X-free source C → X_i (e.g. ℕ's z), in a closed map-only
-- telescope. A telescope with parameters is not covered: ΓB has no
-- room for them, so a parameter would be read as an entry of ΓB
-- (ledger S52 (b4)(i), notes/brep-type-preservation.md). What is checked is in
-- CaTTExp.Binder.BrepUniYExamples.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Init using (Former)
open import CaTTExp.Binder.InitExamples using (NK; ⊤c)
open import CaTTExp.Binder.Brep using (pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.BrepInitCohExamples using (𝕊)
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.BrepUniYTr where

open Signature 𝕊
import CaTTExp.Binder.BrepInit NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  CF _==CF_ ==CF-sound old
  (λ Tel σ → bnd (cell pTri bwd pt) 0 Tel σ) (λ Tel → bnd (law lawL pEta pt) 0 Tel ⟨⟩)
  (λ Tel σ → bnd (cell pTri fwd pt) 0 Tel σ) (λ Tel σ → bnd (law lawL pBeta pt) 0 Tel σ) as BI
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy
import CaTTExp.Binder.BrepUniYGen as UG
import CaTTExp.Binder.Paste3 𝕊 as P3
open import CaTTExp.Binder.BrepUniYMemo using (Memo)

bvPreB : Nat → Sub
bvPreB zero    = ⟨⟩
bvPreB (suc k) = bvPreB k ,ₛ bvar 0 k

entryTyB : Ctx → Nat → Ty
entryTyB Δ k with lookup Δ k
... | just A  = A
... | nothing = ⋆

-- Component k of a model morphism from the generic model ηL to the
-- model given by the first len Δ arguments, its components bvar 0 (o + i):
-- the cylinder of entry k (INIT's `morEntry`, ηL for INIT's η).
morEntryB : Ctx → Nat → Nat → Ty
morEntryB Δ o k = Cy.cylTy (Cy.datum (BI.genModel Δ) (bvPreB (len Δ)) (λ _ → true) (λ i → bvar 0 (o + i)))
                           (bvar 0 k) (entryTyB Δ k)

morPreB : Ctx → Nat → Nat → Ctx
morPreB Δ o zero    = ε
morPreB Δ o (suc k) = morPreB Δ o k ▸ morEntryB Δ o k

-- uni_y's arguments: the model, h, h′; opened.
ΓB : Ctx → Ctx
ΓB Δ = openTel 0 (Δ ⧺ morPreB Δ (len Δ) (len Δ) ⧺ morPreB Δ (len Δ + len Δ) (len Δ))

-- The memo (BrepUniYMemo) is computed by the same module, which does
-- not read its own memo parameter there (`dummy` is never forced), and
-- passed back in.
dummy : Memo
dummy = record { mS3 = nothing ; mS4 = nothing ; mdL = j ; mLawR = j ; mcYX = j ; mcYh′ = j
               ; mRL = [] ; mQL = [] ; mcb = j ; mca = j }
  where j = P3.c3 BI.junk BI.junk BI.junk BI.junk BI.junk

memoOf : Ctx → Nat → Memo
memoOf Δ y = UG.memo Δ y (ΓB Δ) dummy

uniYAt : Ctx → Nat → Ctx → Memo → Sub → Tm
uniYAt Δ y Γ M ts = UG.uniYTm Δ y Γ M [ ts ]tm

uniYB : Nat → Ctx → Sub → Tm
uniYB y Δ ts = uniYAt Δ y (ΓB Δ) (memoOf Δ y) ts

open BI.Translation uniYB public
