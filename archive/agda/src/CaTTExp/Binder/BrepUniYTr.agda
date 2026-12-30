------------------------------------------------------------------------
-- The translation of INIT into BREP with BrepCoh, uni_y included
-- (ledger S52 (b3), B.1 step 5; notes/archive/brep-uni-y.md).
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
-- an X-free source C → X_i (e.g. ℕ's z), in a map-only telescope. A
-- telescope with parameters (free variables of Δ, from the ambient
-- context Γp) uses `In Γp`'s translation: the generic context is Γp
-- followed by the arguments (ledger S52 (b4)(i)); `trTm` below is the
-- closed case Γp = ε. What is checked is in
-- CaTTExp.Binder.BrepUniYExamples.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Init using (Former)
open import CaTTExp.Binder.InitExamples using (NK; ⊤c)
open import CaTTExp.Binder.Brep using (pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.BrepInitCohExamples using (𝕊; base)
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.BrepUniYTr where

open Signature 𝕊
import CaTTExp.Binder.BrepInit NK (λ _ _ → true) (CBase.==K-sound base) (λ _ → true) coneShape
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

-- uni_y's arguments: the model, h, h′; opened after the ambient
-- context Γp, whose variables are Δ's parameters (ε for a closed Δ).
ΓBp : Ctx → Ctx → Ctx
ΓBp Γp Δ = Γp ⧺ openTel (len Γp) (Δ ⧺ morPreB Δ (len Δ) (len Δ) ⧺ morPreB Δ (len Δ + len Δ) (len Δ))

ΓB : Ctx → Ctx
ΓB Δ = ΓBp ε Δ

-- The memo (BrepUniYMemo) is computed by the same module, which does
-- not read its own memo parameter there (`dummy` is never forced), and
-- passed back in.
dummy : Memo
dummy = record { mS3 = nothing ; mS4 = nothing ; mdL = j ; mLawR = j ; mcYX = j ; mcYh′ = j
               ; mRL = [] ; mQL = [] ; mcb = j ; mca = j }
  where j = P3.c3 BI.junk BI.junk BI.junk BI.junk BI.junk

memoOfp : Ctx → Ctx → Nat → Memo
memoOfp Γp Δ y = UG.memo Δ y (ΓBp Γp Δ) dummy

memoOf : Ctx → Nat → Memo
memoOf = memoOfp ε

uniYAt : Ctx → Nat → Ctx → Memo → Sub → Tm
uniYAt Δ y Γ M ts = UG.uniYTm Δ y Γ M [ ts ]tm

-- In ambient context Γp: the generic cell over ΓBp Γp Δ, instantiated
-- at the identity on Γp followed by the arguments.
uniYBp : Ctx → Nat → Ctx → Sub → Tm
uniYBp Γp y Δ ts = uniYAt Δ y (ΓBp Γp Δ) (memoOfp Γp Δ y) (fresh 0 (len Γp) ++ₛ ts)

uniYB : Nat → Ctx → Sub → Tm
uniYB = uniYBp ε

-- The translation of a term in ambient context Γp (S52 (b4)(i)).
-- Precondition: every uni_y occurrence in the translated term sits in a
-- context that starts with exactly Γp (already translated), and its
-- telescope's free variables are below len Γp. BrepInit's Translation
-- passes no context to the image, so a wrong Γp gives an ill-scoped
-- term (which the checker then rejects) rather than an error here.
module In (Γp : Ctx) = BI.Translation (uniYBp Γp)

open BI.Translation uniYB public
