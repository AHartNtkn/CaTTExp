------------------------------------------------------------------------
-- S52(b4), uni_y item (i) at BrepUniYTr's instance: for every
-- binder-free INIT telescope Δ, BrepUniYTr's generic argument context
-- ΓB (tr Δ) is INIT's uni_y argument telescope, translated by
-- BrepUniYTr's own translation, opened in the empty context. This is
-- the context `BrepInitTPUniYInst.generic-inst` takes as openTel 0 Tel.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.Brep using (pt)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.BrepInitCohExamples using (base; 𝕊)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; uniY; module Construction; Base)
open import CaTTExp.Binder.BrepInitTPExamples using (βℕ)

module CaTTExp.Binder.BrepInitTPUniYTelX where

import CaTTExp.Binder.Syntax (Base.K βℕ) CF as S

open Signature 𝕊
import CaTTExp.Binder.BrepUniYTr as U
import CaTTExp.Binder.BrepInitTPUniYTel βℕ coneShape
  (λ Tel σ → bnd (cell pTri bwd pt) 0 Tel σ) (λ Tel → bnd (law lawL pEta pt) 0 Tel ⟨⟩)
  (λ Tel σ → bnd (cell pTri fwd pt) 0 Tel σ) (λ Tel σ → bnd (law lawL pBeta pt) 0 Tel σ)
  U.uniYB as UT

ε⧺ : ∀ Ξ → ε ⧺ Ξ ≡ Ξ
ε⧺ ε             = refl
ε⧺ (Ξ ▸[ ms ] A) = cong (λ Z → Z ▸[ ms ] A) (ε⧺ Ξ)

bv-eq : ∀ M → U.bvPreB M ≡ UT.bvPreB M
bv-eq zero    = refl
bv-eq (suc M) = cong (_,ₛ bvar 0 M) (bv-eq M)

entU : ∀ D k A → lookup D k ≡ just A → U.entryTyB D k ≡ A
entU D k A e rewrite e = refl
entU′ : ∀ D k → lookup D k ≡ nothing → U.entryTyB D k ≡ ⋆
entU′ D k e rewrite e = refl

ent-eq : ∀ D k → U.entryTyB D k ≡ UT.entryTyB D k
ent-eq D k = go (lookup D k) refl
  where
  go : ∀ r → lookup D k ≡ r → U.entryTyB D k ≡ UT.entryTyB D k
  go (just A) e = trans (entU D k A e) (cong UT.mtyB (sym e))
  go nothing  e = trans (entU′ D k e) (cong UT.mtyB (sym e))

mor-eq : ∀ D o k → U.morEntryB D o k ≡ UT.morEntryB D o k
mor-eq D o k = UT.morEntryB-ext D o k (U.bvPreB (len D)) (U.entryTyB D k) (bv-eq (len D)) (ent-eq D k)

pre-eq : ∀ D o k → U.morPreB D o k ≡ UT.morPreB D o k
pre-eq D o zero    = refl
pre-eq D o (suc k) = cong₂ _▸_ (pre-eq D o k) (mor-eq D o k)

-- Item (i) at BrepUniYTr's instance.
ΓB-tr : ∀ y Δ → T (UT.bfCtx Δ) → U.ΓB (U.trCtx Δ) ≡ openTel 0 (U.trCtx (UT.IC.args uniY y Δ))
ΓB-tr y Δ p =
  trans (ε⧺ _)
  (trans (cong (openTel 0) (cong₂ (λ X Y → D ⧺ X ⧺ Y) (pre-eq D m m) (pre-eq D (m + m) m)))
         (cong (openTel 0) (sym (UT.tr-args y Δ p))))
  where
  D = U.trCtx Δ
  m = len D
