------------------------------------------------------------------------
-- S52(b4) step 2: rec_y at an operation y, in BREP + BrepCoh. BrepInit
-- translates INIT's rec_y at the model σ to β_σ on η's telescope,
-- j1Op y σ = bnd (brep kBeta pt) 0 (lamTel y) σ, at operations (no
-- boundary correction: BrepInitSubst.j1Cell-map). Its type is BREP's
-- β type at a map body: (Λ ; π_σ) ⇒ body[σ], of type W[σ] → σ_k.
--
-- β's telescope is η's, so its opened-telescope premise is η's
-- (lamTelC-ctx, lamTelK-ctx in BrepInitTP; lamTelS-wf in
-- BrepInitTPLam), and the arguments are a model σ of Δ. For each of
-- the three source kinds (parameter, constant, sort):
--
--   beta?-side, beta?-args (= Δ), beta?-res (the β type), beta?-wf.
--
-- The result types are stated as opTy 0 σ of the β type over Δ, as the
-- binder rule produces it. Checked at ℕ in BrepInitTPExamples.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPBeta
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.SyntaxLemmas K CF
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.BrepInitTP b shape side mark
open import CaTTExp.Binder.BrepInitTPLam b shape side mark
open CohConstruction K _==K_ ==K-sound top? shape
  using (shapeOK; ncells; comp; boundOK)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; bvPre)
open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)

private
  isSortEq : ∀ k s → T (k <ℕ s) → (k <ℕ s) ≡ true
  isSortEq k s p = T→≡ p

------------------------------------------------------------------------
-- The three telescopes and β on them.

betaOn : Ctx → Sub → Tm
betaOn Tel σ = bnd (old (brep kBeta pt)) 0 Tel σ

-- BREP's β type at a map body c : W → X_k over Δ (before opening at σ).
betaTy : Ctx → Nat → Tm → Tm → Tm → Ty
betaTy Δ k W lam c =
  arr (arr ⋆ W (bvar 0 k)) (comp lam (arr ⋆ W (allXt Δ k)) (bvar 0 k) (legXt Δ k (bvPre (len Δ)))) c

------------------------------------------------------------------------
-- Parameter source.

betaC-side′ : ∀ Δ y k c → ncells pt ≡ 1 → T (shapeOK pt) → T (positive Δ) →
              T (k <ℕ len Δ) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
              bside (old (brep kBeta pt)) 0 (lamTelC Δ y k c) ≡ true
betaC-side′ Δ y k c nc sh pos km ym ks
  rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | ==ℕ-refl′ c
        | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ym | T→≡ ks | ==ℕ-refl′ c | ==ℕ-refl′ k = refl

betaC-args : ∀ Δ y k c → ncells pt ≡ 1 → bargs (old (brep kBeta pt)) 0 (lamTelC Δ y k c) ≡ Δ
betaC-args Δ y k c nc rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | ==ℕ-refl′ c = refl

betaC-res : ∀ Δ y k c → ncells pt ≡ 1 →
            bres (old (brep kBeta pt)) 0 (lamTelC Δ y k c) ≡ betaTy Δ k (var c) (lamOpC Δ y k c) (bvar 0 y)
betaC-res Δ y k c nc rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | ==ℕ-refl′ c = refl

betaC-wf : ∀ {Γ Δ y k c σ} →
           T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
           (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
           T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
           T (k <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
           lookup Δ k ≡ just ⋆ →
           lookup Δ y ≡ just (arr ⋆ (var c) (bvar 0 k)) →
           T (c <ℕ len Γ) → lookup Γ c ≡ just ⋆ →
           Γ ⊢args σ ∶ Δ →
           Γ ⊢tm betaOn (lamTelC Δ y k c) σ ∶ opTy 0 σ (betaTy Δ k (var c) (lamOpC Δ y k c) (bvar 0 y))
betaC-wf {Γ} {Δ} {y} {k} {c} {σ} sc lc wf sh nc pos ky ym ks lk ly cΓ lc′ as =
  subst (Γ ⊢tm betaOn (lamTelC Δ y k c) σ ∶_) (cong (opTy 0 σ) (betaC-res Δ y k c nc)) (bnd-wf
    (∧T (∧T (∧T sc tt) (∧T cΓ cΓ)) (∧T (∧T cΓ tt) tt))
    (∧T (∧T (∧T lc tt) tt) tt)
    (lamTelC-ctx sc lc wf sh nc pos ky ym ks lk ly cΓ lc′)
    (subst T (sym (betaC-side′ Δ y k c nc sh pos (<-trans k y (len Δ) ky ym) ym ks)) tt)
    (subst (Γ ⊢args σ ∶_) (sym (betaC-args Δ y k c nc)) as))

------------------------------------------------------------------------
-- Constant source.

betaK-side′ : ∀ Δ y k κ → (κ ==K κ) ≡ true → ncells pt ≡ 1 → T (shapeOK pt) → T (positive Δ) →
              T (k <ℕ len Δ) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
              bside (old (brep kBeta pt)) 0 (lamTelK Δ y k κ) ≡ true
betaK-side′ Δ y k κ Kr nc sh pos km ym ks
  rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | Kr
        | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ym | T→≡ ks | ==ℕ-refl′ k | Kr = refl

betaK-args : ∀ Δ y k κ → (κ ==K κ) ≡ true → ncells pt ≡ 1 → bargs (old (brep kBeta pt)) 0 (lamTelK Δ y k κ) ≡ Δ
betaK-args Δ y k κ Kr nc rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | Kr = refl

betaK-res : ∀ Δ y k κ → (κ ==K κ) ≡ true → ncells pt ≡ 1 →
            bres (old (brep kBeta pt)) 0 (lamTelK Δ y k κ) ≡ betaTy Δ k (cst κ) (lamOpK Δ y k κ) (bvar 0 y)
betaK-res Δ y k κ Kr nc rewrite nc | ==ℕ-refl′ k | ==ℕ-refl′ y | Kr = refl

betaK-wf : ∀ {Γ Δ y k κ σ} →
           T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
           (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
           T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
           T (k <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
           lookup Δ k ≡ just ⋆ →
           lookup Δ y ≡ just (arr ⋆ (cst κ) (bvar 0 k)) →
           (κ ==K κ) ≡ true → Valid κ → ty κ ≡ ⋆ →
           Γ ⊢args σ ∶ Δ →
           Γ ⊢tm betaOn (lamTelK Δ y k κ) σ ∶ opTy 0 σ (betaTy Δ k (cst κ) (lamOpK Δ y k κ) (bvar 0 y))
betaK-wf {Γ} {Δ} {y} {k} {κ} {σ} sc lc wf sh nc pos ky ym ks lk ly Kr vκ tyκ as =
  subst (Γ ⊢tm betaOn (lamTelK Δ y k κ) σ ∶_) (cong (opTy 0 σ) (betaK-res Δ y k κ Kr nc)) (bnd-wf
    (∧T (∧T (∧T sc tt) tt) tt)
    (∧T (∧T (∧T lc tt) tt) tt)
    (lamTelK-ctx sc lc wf sh nc pos ky ym ks lk ly Kr vκ tyκ)
    (subst T (sym (betaK-side′ Δ y k κ Kr nc sh pos (<-trans k y (len Δ) ky ym) ym ks)) tt)
    (subst (Γ ⊢args σ ∶_) (sym (betaK-args Δ y k κ Kr nc)) as))

------------------------------------------------------------------------
-- Sort source.

betaS-side′ : ∀ Δ y k j → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) →
              T (k <ℕ len Δ) → T (j <ℕ len Δ) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
              bside (old (brep kBeta pt)) 0 (lamTelS Δ y k j) ≡ true
betaS-side′ Δ y k j nc e lc sh pos km jm ym ks
  rewrite nc | e | ==ℕ-refl′ k | ==ℕ-refl′ j | ==ℕ-refl′ y | bvPre-≈ (len Δ)
        | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ jm | T→≡ ym | T→≡ ks
        | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | bbPre (len Δ) (len Δ) (<-self (len Δ))
        | e | ==ℕ-refl′ j | ==ℕ-refl′ k = refl

betaS-args : ∀ Δ y k j → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true →
             bargs (old (brep kBeta pt)) 0 (lamTelS Δ y k j) ≡ Δ
betaS-args Δ y k j nc e
  rewrite nc | e | ==ℕ-refl′ k | ==ℕ-refl′ j | ==ℕ-refl′ y | bvPre-≈ (len Δ) = refl

betaS-res : ∀ Δ y k j → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true →
            bres (old (brep kBeta pt)) 0 (lamTelS Δ y k j) ≡ betaTy Δ k (allXt Δ j) (lamOpS Δ y k j) (lamBodyS Δ y k j)
betaS-res Δ y k j nc e
  rewrite nc | e | ==ℕ-refl′ k | ==ℕ-refl′ j | ==ℕ-refl′ y | bvPre-≈ (len Δ) = refl

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → CohConstruction.cellTy K _==K_ ==K-sound top? shape pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X) where

  betaS-wf : ∀ {Γ Δ y k j σ} →
             T (R.nbCtx Γ) → T (R.nbCtx Δ) → (Δ ==Ctx Δ) ≡ true →
             T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
             (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
             T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
             T (k <ℕ y) → T (j <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) → T (j <ℕ sorts Δ) →
             lookup Δ k ≡ just ⋆ → lookup Δ j ≡ just ⋆ →
             lookup Δ y ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
             Γ ⊢args σ ∶ Δ →
             Γ ⊢tm betaOn (lamTelS Δ y k j) σ ∶ opTy 0 σ (betaTy Δ k (allXt Δ j) (lamOpS Δ y k j) (lamBodyS Δ y k j))
  betaS-wf {Γ} {Δ} {y} {k} {j} {σ} nΓ nΔ e sc lc wf sh nc pos ky jy ym ks js lk lj ly as =
    let (scL , lcL , wfL) = lamTelS-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos ky jy ym ks js lk lj ly in
    subst (Γ ⊢tm betaOn (lamTelS Δ y k j) σ ∶_) (cong (opTy 0 σ) (betaS-res Δ y k j nc e))
      (bnd-wf scL lcL wfL
        (subst T (sym (betaS-side′ Δ y k j nc e lc sh pos (<-trans k y (len Δ) ky ym) (<-trans j y (len Δ) jy ym) ym ks)) tt)
        (subst (Γ ⊢args σ ∶_) (sym (betaS-args Δ y k j nc e)) as))

  -- The same for any Γ, given the re-opening of Δ (as inside a telescope).
  betaS-wfO : ∀ {Γ Δ y k j σ} →
              Reo closed sp mren selfm cell0 Γ Δ → (Δ ==Ctx Δ) ≡ true →
              T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
              (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
              T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
              T (k <ℕ y) → T (j <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) → T (j <ℕ sorts Δ) →
              lookup Δ k ≡ just ⋆ → lookup Δ j ≡ just ⋆ →
              lookup Δ y ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
              Γ ⊢args σ ∶ Δ →
              Γ ⊢tm betaOn (lamTelS Δ y k j) σ ∶ opTy 0 σ (betaTy Δ k (allXt Δ j) (lamOpS Δ y k j) (lamBodyS Δ y k j))
  betaS-wfO {Γ} {Δ} {y} {k} {j} {σ} ro e sc lc wf sh nc pos ky jy ym ks js lk lj ly as =
    let (scL , lcL , wfL) = lamTelS-wfO closed sp mren selfm cell0 ro e sc lc wf sh nc pos ky jy ym ks js lk lj ly in
    subst (Γ ⊢tm betaOn (lamTelS Δ y k j) σ ∶_) (cong (opTy 0 σ) (betaS-res Δ y k j nc e))
      (bnd-wf scL lcL wfL
        (subst T (sym (betaS-side′ Δ y k j nc e lc sh pos (<-trans k y (len Δ) ky ym) (<-trans j y (len Δ) jy ym) ym ks)) tt)
        (subst (Γ ⊢args σ ∶_) (sym (betaS-args Δ y k j nc e)) as))
