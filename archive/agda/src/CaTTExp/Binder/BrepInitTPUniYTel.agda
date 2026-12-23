------------------------------------------------------------------------
-- S52(b4), uni_y item (i): INIT's argument telescope for uni_y,
-- translated, is BrepUniYTr's generic argument telescope.
--
-- INIT's model-morphism entry k (`morEntry Δ o k`, the cylinder of
-- entry k over the datum (η, bvar prefix, every entry selected,
-- components bvar 0 (o + i))) translates to the BREP cylinder over
-- (generic model ηL, bvar prefix, …) (`morEntryB`, BrepUniYTr's
-- definition, restated here over any base): `tr-morEntry`, for a
-- binder-free Δ, by `BrepInitTPTrCyl.tr-cylTy` and tr η-prefix = ηL
-- (`tr-ηPre`). Hence `tr-args`: tr (Δ ⧺ morTel Δ |Δ| ⧺ morTel Δ 2|Δ|)
-- = tr Δ ⧺ morPreB (tr Δ) |Δ| ⧺ morPreB (tr Δ) 2|Δ|, the telescope
-- BrepUniYTr opens as ΓB (tr Δ).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; uniY; module Construction)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.BrepInitTPUniYTel
  (β : Base) (shape : P.Ctx → Maybe P.Ctx)
  (triBF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawEtaLF : Syntax.Ctx (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (triFF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawBetaLF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (uY : Nat → Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  where

open Base β
module I = Syntax K Former
open Syntax K CF
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI
open BI.Translation uY using (trTy; trTm; trCtx; trSub)
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY
  using (len-tr; lookup-tr; sorts-tr; mapM; bf-lookup)
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY public using (bfTy; bfTm; bfCtx; bfSub)
open import CaTTExp.Binder.BrepInitTPBF β shape triBF lawEtaLF triFF lawBetaLF uY using (⧺-tr)
open import CaTTExp.Binder.BrepInitTPTrCyl β shape triBF lawEtaLF triFF lawBetaLF uY
  using (𝕊B; trD; tr-cylTy)
open import CaTTExp.Binder.BrepInitTPTrCyl β shape triBF lawEtaLF triFF lawBetaLF uY public using (module IC)
import CaTTExp.Binder.Cyl 𝕊B K₁ as Cy

------------------------------------------------------------------------
-- BrepUniYTr's telescope, over any base.

bvPreB : Nat → Sub
bvPreB zero    = ⟨⟩
bvPreB (suc k) = bvPreB k ,ₛ bvar 0 k

mtyB : Maybe Ty → Ty
mtyB nothing  = ⋆
mtyB (just A) = A

entryTyB : Ctx → Nat → Ty
entryTyB Δ k = mtyB (lookup Δ k)

morEntryB : Ctx → Nat → Nat → Ty
morEntryB Δ o k = Cy.cylTy (Cy.datum (BI.genModel Δ) (bvPreB (len Δ)) (λ _ → true) (λ i → bvar 0 (o + i)))
                           (bvar 0 k) (entryTyB Δ k)

-- morEntryB at an equal bvar prefix and entry type (to bridge separate
-- but equal definitions of these).
morEntryB-ext : ∀ D o k b A → b ≡ bvPreB (len D) → A ≡ entryTyB D k →
                Cy.cylTy (Cy.datum (BI.genModel D) b (λ _ → true) (λ i → bvar 0 (o + i))) (bvar 0 k) A
                ≡ morEntryB D o k
morEntryB-ext D o k b A refl refl = refl

morPreB : Ctx → Nat → Nat → Ctx
morPreB Δ o zero    = ε
morPreB Δ o (suc k) = morPreB Δ o k ▸ morEntryB Δ o k

------------------------------------------------------------------------
-- The pieces of the datum.

private
  ifTm-tr : ∀ c (x y : I.Tm) → trTm (if c then x else y) ≡ (if c then trTm x else trTm y)
  ifTm-tr true  x y = refl
  ifTm-tr false x y = refl

tr-ηPre : ∀ Δ M → trSub (IC.ηPre Δ M) ≡ BI.genPre (trCtx Δ) M
tr-ηPre Δ zero    = refl
tr-ηPre Δ (suc M) =
  cong₂ _,ₛ_ (tr-ηPre Δ M)
    (trans (ifTm-tr (M <ℕ IC.sorts Δ) _ _)
           (cong (λ s → if M <ℕ s then BI.allX (trCtx Δ) M else BI.genOp (trCtx Δ) M) (sym (sorts-tr Δ))))

tr-bvPreB : ∀ M → trSub (IC.bvPre M) ≡ bvPreB M
tr-bvPreB zero    = refl
tr-bvPreB (suc M) = cong (_,ₛ bvar 0 M) (tr-bvPreB M)

tr-entryTy : ∀ Δ k → trTy (IC.entryTy Δ k) ≡ entryTyB (trCtx Δ) k
tr-entryTy Δ k rewrite lookup-tr Δ k with I.lookup Δ k
... | just A  = refl
... | nothing = refl

bf-entryTy : ∀ Δ k → T (bfCtx Δ) → T (bfTy (IC.entryTy Δ k))
bf-entryTy Δ k p with I.lookup Δ k in e
... | just A  = bf-lookup Δ k A p e
... | nothing = tt

------------------------------------------------------------------------
-- The entries and telescopes.

tr-morEntry : ∀ Δ o k → T (bfCtx Δ) → trTy (IC.morEntry Δ o k) ≡ morEntryB (trCtx Δ) o k
tr-morEntry Δ o k p =
  trans (tr-cylTy (IC.morD Δ (λ i → I.bvar 0 (o + i))) (I.bvar 0 k) (IC.entryTy Δ k) tt (bf-entryTy Δ k p))
        (cong₂ (λ D A → Cy.cylTy D (bvar 0 k) A) dEq (tr-entryTy Δ k))
  where
  dEq : trD (IC.morD Δ (λ i → I.bvar 0 (o + i)))
        ≡ Cy.datum (BI.genModel (trCtx Δ)) (bvPreB (len (trCtx Δ))) (λ _ → true) (λ i → bvar 0 (o + i))
  dEq rewrite len-tr Δ | tr-ηPre Δ (I.len Δ) | tr-bvPreB (I.len Δ) = refl

tr-morPre : ∀ Δ o M → T (bfCtx Δ) → trCtx (IC.morPre Δ o M) ≡ morPreB (trCtx Δ) o M
tr-morPre Δ o zero    p = refl
tr-morPre Δ o (suc M) p = cong₂ _▸_ (tr-morPre Δ o M p) (tr-morEntry Δ o M p)

-- INIT's uni_y argument telescope, translated.
tr-args : ∀ y Δ → T (bfCtx Δ) →
          trCtx (IC.args uniY y Δ)
          ≡ trCtx Δ ⧺ morPreB (trCtx Δ) (len (trCtx Δ)) (len (trCtx Δ))
                     ⧺ morPreB (trCtx Δ) (len (trCtx Δ) + len (trCtx Δ)) (len (trCtx Δ))
tr-args y Δ p rewrite ⧺-tr (Δ I.⧺ IC.morTel Δ (I.len Δ)) (IC.morTel Δ (I.len Δ + I.len Δ))
                    | ⧺-tr Δ (IC.morTel Δ (I.len Δ))
                    | tr-morPre Δ (I.len Δ) (I.len Δ) p | tr-morPre Δ (I.len Δ + I.len Δ) (I.len Δ) p
                    | len-tr Δ = refl
