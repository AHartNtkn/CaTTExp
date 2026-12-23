------------------------------------------------------------------------
-- S52(b4), step 2, uni (second block): BREP's η and η⁻ at the identity
-- of L = ∀Δ.X_k, for a sort k: the steps etaAt (idT L) and
-- etaIAt (idT L) of BrepInit's e (π_gen ≅ id_L, J2's middle).
--
--   etaId k  : Λ(id_L ; π_k) ⇒ id_L        (kEta)
--   etaIId k : id_L ⇒ Λ(id_L ; π_k)        (kEtaI)
--
-- on the telescope θtel k ▸ tag ⋆ L ▸ tag (L → L) id_L, for binder-free
-- Γ and Δ (L is re-opened inside the telescope by BrepInitTPRen).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPEta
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
  using (bvPre-≈; lc-bbTel; lc-mTel; bbPre; sct-up; sc-bvPre; lc-bvPre; opSub-bvPre; cong₅)
open CohConstruction K _==K_ ==K-sound top? shape
  using (boundOK; shapeOK; tag; ncells; comp; lamOf; cellTy)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; bvPre)
open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
import CaTTExp.Binder.BrepInitTPCoh b shape side mark as TC
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as BI

idL : Ctx → Nat → Tm
idL Δ k = BI.idT (allXt Δ k)

etaTelId : Ctx → Nat → Ctx
etaTelId Δ k = Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ (allXt Δ k) ▸ tag (arr ⋆ (allXt Δ k) (allXt Δ k)) (idL Δ k)

-- Λ(id_L ; π_k), BrepInit's lamMap iX.
lamIdπ : Ctx → Nat → Tm
lamIdπ Δ k = lamOf (Δ ▸ tag ⋆ (bvar 0 k)) (allXt Δ k) (arr ⋆ (allXt Δ k) (bvar 0 k))
               (comp (idL Δ k) (arr ⋆ (allXt Δ k) (allXt Δ k)) (bvar 0 k) (legXt Δ k (bvPre (len Δ))))

etaOn etaIOn : Ctx → Tm
etaOn  Tel = bnd (old (brep kEta pt))  0 Tel ⟨⟩
etaIOn Tel = bnd (old (brep kEtaI pt)) 0 Tel ⟨⟩

-- These are BrepInit's etaAt (idT L) and etaIAt (idT L), and lamIdπ is its lamMap iX.
etaAt≡ : ∀ Δ k → BI.etaAt Δ k (BI.idT (BI.allX Δ k)) ≡ etaOn (etaTelId Δ k)
etaAt≡ Δ k = refl
etaIAt≡ : ∀ Δ k → BI.etaIAt Δ k (BI.idT (BI.allX Δ k)) ≡ etaIOn (etaTelId Δ k)
etaIAt≡ Δ k = refl
lamMap≡ : ∀ Δ k → BI.lamMap Δ k (BI.iX Δ k) ≡ lamIdπ Δ k
lamMap≡ Δ k = refl

etaId-side′ : ∀ Δ k → (Δ ==Ctx Δ) ≡ true → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) →
              T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
              bside (old (brep kEta pt)) 0 (etaTelId Δ k) ≡ true
etaId-side′ Δ k e lc sh pos km ks
  rewrite e | ==ℕ-refl′ k
        | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
        | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | e | ==ℕ-refl′ k = refl

etaIId-side′ : ∀ Δ k → (Δ ==Ctx Δ) ≡ true → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) →
               T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
               bside (old (brep kEtaI pt)) 0 (etaTelId Δ k) ≡ true
etaIId-side′ Δ k e lc sh pos km ks
  rewrite e | ==ℕ-refl′ k
        | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
        | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | e | ==ℕ-refl′ k = refl

etaId-args : ∀ Δ k → (Δ ==Ctx Δ) ≡ true → bargs (old (brep kEta pt)) 0 (etaTelId Δ k) ≡ ε
etaId-args Δ k e rewrite e | ==ℕ-refl′ k = refl

etaIId-args : ∀ Δ k → (Δ ==Ctx Δ) ≡ true → bargs (old (brep kEtaI pt)) 0 (etaTelId Δ k) ≡ ε
etaIId-args Δ k e rewrite e | ==ℕ-refl′ k = refl

etaId-res : ∀ Δ k → (Δ ==Ctx Δ) ≡ true →
            bres (old (brep kEta pt)) 0 (etaTelId Δ k)
            ≡ arr (arr ⋆ (allXt Δ k) (allXt Δ k)) (lamIdπ Δ k) (idL Δ k)
etaId-res Δ k e rewrite e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl

etaIId-res : ∀ Δ k → (Δ ==Ctx Δ) ≡ true →
             bres (old (brep kEtaI pt)) 0 (etaTelId Δ k)
             ≡ arr (arr ⋆ (allXt Δ k) (allXt Δ k)) (idL Δ k) (lamIdπ Δ k)
etaIId-res Δ k e rewrite e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl

------------------------------------------------------------------------
-- The binder rule at the identity of L.

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) where

  etaTelId-wf : ∀ {Γ Δ k} →
                T (R.nbCtx Γ) → T (R.nbCtx Δ) →
                T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
                (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
                T (shapeOK pt) → T (positive Δ) →
                T (k <ℕ len Δ) → T (k <ℕ sorts Δ) → lookup Δ k ≡ just ⋆ →
                T (scTel? (len Γ) (etaTelId Δ k)) × T (lcTel? 1 (etaTelId Δ k)) ×
                (Γ ⧺ openTel (len Γ) (etaTelId Δ k)) ⊢ctx
  etaTelId-wf {Γ} {Δ} {k} nΓ nΔ sc lc wf sh pos km ks lk = scL , lcL , wfL
    where
    n = len Γ
    m = len Δ
    Γ₀ = Γ ⧺ openTel n Δ
    vk L : Tm
    vk = var (n + k)
    L  = allXt Δ k
    Γ₁ = Γ₀ ▸ arr ⋆ vk vk
    Γ₂ = Γ₁ ▸ arr ⋆ L L

    lcθ : T (lcTel? 1 (Δ ▸ tag ⋆ (bvar 0 k)))
    lcθ = ∧T lc tt
    lcL′ : T (lcTm? 0 L)
    lcL′ = ∧T lcθ tt

    vk-wf : Γ₀ ⊢tm vk ∶ ⋆
    vk-wf = var-wf wf (lookup-open Γ Δ k km lk)

    L-at : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ₀ ⧺ Ξ) ⊢tm L ∶ ⋆
    L-at Ξ w = allX-wf {Γ₀ ⧺ Ξ} {Δ} {k}
      (subst (λ G → T (scTel? (len G) Δ)) (sym (R.⧺-assoc Γ (openTel n Δ) Ξ)) (sct-up Γ (openTel n Δ ⧺ Ξ) Δ sc))
      lc
      (subst (λ G → (G ⧺ openTel (len G) Δ) ⊢ctx) (sym (R.⧺-assoc Γ (openTel n Δ) Ξ))
        (R.reopen closed mren Γ (openTel n Δ ⧺ Ξ) Δ nΓ nΔ sc wf (subst _⊢ctx (R.⧺-assoc Γ (openTel n Δ) Ξ) w)))
      sh pos km ks lk

    wf₁ : Γ₁ ⊢ctx
    wf₁ = ▸-wf wf (arr-wf vk-wf vk-wf)
    wf₂ : Γ₂ ⊢ctx
    wf₂ = ▸-wf wf₁ (arr-wf (L-at (ε ▸ arr ⋆ vk vk) wf₁) (L-at (ε ▸ arr ⋆ vk vk) wf₁))

    id-wf : Γ₂ ⊢tm BI.idT L ∶ arr ⋆ L L
    id-wf = TC.idT-wf sp (L-at (ε ▸ arr ⋆ vk vk ▸ arr ⋆ L L) wf₂)

    F0 F1 F2 : Sub
    F0 = fresh n m
    F1 = fresh n (suc m)
    F2 = fresh n (suc (suc m))

    E : (Γ₀ ▸ arr ⋆ (opTm 0 F0 (bvar 0 k)) (opTm 0 F0 (bvar 0 k))
            ▸ arr ⋆ (opTm 0 F1 L) (opTm 0 F1 L)
            ▸ arr (arr ⋆ (opTm 0 F2 L) (opTm 0 F2 L)) (BI.idT (opTm 0 F2 L)) (BI.idT (opTm 0 F2 L)))
        ≡ (Γ₂ ▸ arr (arr ⋆ L L) (BI.idT L) (BI.idT L))
    E rewrite pickOr-fresh n m k (bvar 0 k) km | opTm-lc 0 F1 L lcL′ | opTm-lc 0 F2 L lcL′ = refl

    wfL : (Γ ⧺ openTel n (etaTelId Δ k)) ⊢ctx
    wfL = subst _⊢ctx (sym E) (▸-wf wf₂ (arr-wf id-wf id-wf))

    scL : T (scTel? n (etaTelId Δ k))
    scL = subst T (sym eq) tt
      where
      eq : scTel? n (etaTelId Δ k) ≡ true
      eq rewrite T→≡ sc = refl

    lcL : T (lcTel? 1 (etaTelId Δ k))
    lcL = subst T (sym eq) tt
      where
      eq : lcTel? 1 (etaTelId Δ k) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) = refl

  etaId-wf : ∀ {Γ Δ k} →
             T (R.nbCtx Γ) → T (R.nbCtx Δ) → (Δ ==Ctx Δ) ≡ true →
             T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
             (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
             T (shapeOK pt) → T (positive Δ) →
             T (k <ℕ len Δ) → T (k <ℕ sorts Δ) → lookup Δ k ≡ just ⋆ →
             Γ ⊢tm etaOn (etaTelId Δ k) ∶ arr (arr ⋆ (allXt Δ k) (allXt Δ k)) (lamIdπ Δ k) (idL Δ k)
  etaId-wf {Γ} {Δ} {k} nΓ nΔ e sc lc wf sh pos km ks lk =
    let (scL , lcL , wfL) = etaTelId-wf nΓ nΔ sc lc wf sh pos km ks lk in
    subst (Γ ⊢tm etaOn (etaTelId Δ k) ∶_) (trans (cong (opTy 0 ⟨⟩) (etaId-res Δ k e)) (opTy-lc 0 ⟨⟩ _ (lcR e lc)))
      (bnd-wf scL lcL wfL
        (subst T (sym (etaId-side′ Δ k e lc sh pos km ks)) tt)
        (subst (Γ ⊢args ⟨⟩ ∶_) (sym (etaId-args Δ k e)) (⟨⟩-a (prefix-wf Γ (openTel (len Γ) Δ) wf))))
    where
    lcR : (Δ ==Ctx Δ) ≡ true → T (lcTel? 1 Δ) →
          T (lcTy? 0 (arr (arr ⋆ (allXt Δ k) (allXt Δ k)) (lamIdπ Δ k) (idL Δ k)))
    lcR e lc = subst T (sym eq) tt
      where
      eq : lcTy? 0 (arr (arr ⋆ (allXt Δ k) (allXt Δ k)) (lamIdπ Δ k) (idL Δ k)) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 (len Δ) tt = refl

  etaIId-wf : ∀ {Γ Δ k} →
              T (R.nbCtx Γ) → T (R.nbCtx Δ) → (Δ ==Ctx Δ) ≡ true →
              T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
              (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
              T (shapeOK pt) → T (positive Δ) →
              T (k <ℕ len Δ) → T (k <ℕ sorts Δ) → lookup Δ k ≡ just ⋆ →
              Γ ⊢tm etaIOn (etaTelId Δ k) ∶ arr (arr ⋆ (allXt Δ k) (allXt Δ k)) (idL Δ k) (lamIdπ Δ k)
  etaIId-wf {Γ} {Δ} {k} nΓ nΔ e sc lc wf sh pos km ks lk =
    let (scL , lcL , wfL) = etaTelId-wf nΓ nΔ sc lc wf sh pos km ks lk in
    subst (Γ ⊢tm etaIOn (etaTelId Δ k) ∶_) (trans (cong (opTy 0 ⟨⟩) (etaIId-res Δ k e)) (opTy-lc 0 ⟨⟩ _ (lcR e lc)))
      (bnd-wf scL lcL wfL
        (subst T (sym (etaIId-side′ Δ k e lc sh pos km ks)) tt)
        (subst (Γ ⊢args ⟨⟩ ∶_) (sym (etaIId-args Δ k e)) (⟨⟩-a (prefix-wf Γ (openTel (len Γ) Δ) wf))))
    where
    lcR : (Δ ==Ctx Δ) ≡ true → T (lcTel? 1 Δ) →
          T (lcTy? 0 (arr (arr ⋆ (allXt Δ k) (allXt Δ k)) (idL Δ k) (lamIdπ Δ k)))
    lcR e lc = subst T (sym eq) tt
      where
      eq : lcTy? 0 (arr (arr ⋆ (allXt Δ k) (allXt Δ k)) (idL Δ k) (lamIdπ Δ k)) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 (len Δ) tt = refl

------------------------------------------------------------------------
-- Λ(id_L ; π_k) : L → L, the 1-cell between η and the cone in e.

lamTelIdπ : Ctx → Nat → Ctx
lamTelIdπ Δ k = Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ (allXt Δ k)
                  ▸ tag (arr ⋆ (allXt Δ k) (bvar 0 k))
                        (comp (idL Δ k) (arr ⋆ (allXt Δ k) (allXt Δ k)) (bvar 0 k) (legXt Δ k (bvPre (len Δ))))

lamIdπ≡ : ∀ Δ k → lamIdπ Δ k ≡ bnd (old (brep kLam pt)) 0 (lamTelIdπ Δ k) ⟨⟩
lamIdπ≡ Δ k = refl

lamIdπ-side′ : ∀ Δ k → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) →
               T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
               bside (old (brep kLam pt)) 0 (lamTelIdπ Δ k) ≡ true
lamIdπ-side′ Δ k nc e lc sh pos km ks
  rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ)
        | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
        | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | bbPre (len Δ) (len Δ) (<-self (len Δ)) | e | ==ℕ-refl′ k = refl

lamIdπ-args : ∀ Δ k → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true → bargs (old (brep kLam pt)) 0 (lamTelIdπ Δ k) ≡ ε
lamIdπ-args Δ k nc e rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl

lamIdπ-res : ∀ Δ k → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true →
             bres (old (brep kLam pt)) 0 (lamTelIdπ Δ k) ≡ arr ⋆ (allXt Δ k) (allXt Δ k)
lamIdπ-res Δ k nc e rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X) where

  lamIdπ-wf : ∀ {Γ Δ k} →
              T (R.nbCtx Γ) → T (R.nbCtx Δ) → (Δ ==Ctx Δ) ≡ true →
              T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
              (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
              T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
              T (k <ℕ len Δ) → T (k <ℕ sorts Δ) → lookup Δ k ≡ just ⋆ →
              Γ ⊢tm lamIdπ Δ k ∶ arr ⋆ (allXt Δ k) (allXt Δ k)
  lamIdπ-wf {Γ} {Δ} {k} nΓ nΔ e sc lc wf sh nc pos km ks lk =
    subst (Γ ⊢tm lamIdπ Δ k ∶_) (trans (cong (opTy 0 ⟨⟩) (lamIdπ-res Δ k nc e)) (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt lcL′) lcL′)))
      (bnd-wf scL lcL wfL
        (subst T (sym (lamIdπ-side′ Δ k nc e lc sh pos km ks)) tt)
        (subst (Γ ⊢args ⟨⟩ ∶_) (sym (lamIdπ-args Δ k nc e)) (⟨⟩-a (prefix-wf Γ (openTel (len Γ) Δ) wf))))
    where
    n = len Γ
    m = len Δ
    Γ₀ = Γ ⧺ openTel n Δ
    vk L h′ body′ : Tm
    vk = var (n + k)
    L  = allXt Δ k
    h′ = legXt Δ k (fresh n m)
    body′ = comp (BI.idT L) (arr ⋆ L L) vk h′
    Γ₁ = Γ₀ ▸ arr ⋆ vk vk
    Γ₂ = Γ₁ ▸ arr ⋆ L L
    Ξ₂ : Ctx
    Ξ₂ = ε ▸ arr ⋆ vk vk ▸ arr ⋆ L L

    lcθ : T (lcTel? 1 (Δ ▸ tag ⋆ (bvar 0 k)))
    lcθ = ∧T lc tt
    lcL′ : T (lcTm? 0 L)
    lcL′ = ∧T lcθ tt

    lookup-ext : ∀ Ξ i → T (i <ℕ m) → lookup (Γ₀ ⧺ Ξ) (n + i) ≡ lookup Γ₀ (n + i)
    lookup-ext Ξ i p = R.lookup-preB closed mren Γ₀ Ξ (n + i)
      (subst (λ z → T ((n + i) <ℕ z)) (sym (trans (len-⧺ Γ (openTel n Δ)) (cong (n +_) (len-openTel n Δ))))
             (<-plus n i m p))
      where
      <-plus : ∀ a i m → T (i <ℕ m) → T ((a + i) <ℕ (a + m))
      <-plus zero    i m p = p
      <-plus (suc a) i m p = <-plus a i m p

    vk-at : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ₀ ⧺ Ξ) ⊢tm vk ∶ ⋆
    vk-at Ξ w = var-wf w (trans (lookup-ext Ξ k km) (lookup-open Γ Δ k km lk))

    reo : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → ((Γ₀ ⧺ Ξ) ⧺ openTel (len (Γ₀ ⧺ Ξ)) Δ) ⊢ctx
    reo Ξ w = subst (λ G → (G ⧺ openTel (len G) Δ) ⊢ctx) (sym (R.⧺-assoc Γ (openTel n Δ) Ξ))
        (R.reopen closed mren Γ (openTel n Δ ⧺ Ξ) Δ nΓ nΔ sc wf (subst _⊢ctx (R.⧺-assoc Γ (openTel n Δ) Ξ) w))
    scΞ : ∀ Ξ → T (scTel? (len (Γ₀ ⧺ Ξ)) Δ)
    scΞ Ξ = subst (λ G → T (scTel? (len G) Δ)) (sym (R.⧺-assoc Γ (openTel n Δ) Ξ)) (sct-up Γ (openTel n Δ ⧺ Ξ) Δ sc)

    L-at : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ₀ ⧺ Ξ) ⊢tm L ∶ ⋆
    L-at Ξ w = allX-wf {Γ₀ ⧺ Ξ} {Δ} {k} (scΞ Ξ) lc (reo Ξ w) sh pos km ks lk

    wf₁ : Γ₁ ⊢ctx
    wf₁ = ▸-wf wf (arr-wf (vk-at ε wf) (vk-at ε wf))
    wf₂ : Γ₂ ⊢ctx
    wf₂ = ▸-wf wf₁ (arr-wf (L-at (ε ▸ arr ⋆ vk vk) wf₁) (L-at (ε ▸ arr ⋆ vk vk) wf₁))

    h-wf : Γ₂ ⊢tm h′ ∶ arr ⋆ L vk
    h-wf = subst (Γ₂ ⊢tm h′ ∶_) eT (legX-wf {Γ₂} {Δ} {k} {fresh n m} (scΞ Ξ₂) lc (reo Ξ₂ wf₂)
      sh (subst (λ c → T (0 <ℕ c)) (sym nc) tt) pos km ks lk (R.open-args selfm Γ Δ Ξ₂ wf₂))
      where
      eT : opTy 0 (fresh n m) (cellTy pt 0 (bvar 0 k ∷ allXt Δ k ∷ [])) ≡ arr ⋆ L vk
      eT = trans (cong (opTy 0 (fresh n m)) (cell0 (bvar 0 k) (allXt Δ k)))
                 (cong₂ (arr ⋆) (opTm-lc 0 (fresh n m) L lcL′) (pickOr-fresh n m k (bvar 0 k) km))

    body-wf : Γ₂ ⊢tm body′ ∶ arr ⋆ L vk
    body-wf = TC.comp-wf sp (L-at Ξ₂ wf₂) (L-at Ξ₂ wf₂) (vk-at Ξ₂ wf₂) (TC.idT-wf sp (L-at Ξ₂ wf₂)) h-wf

    F0 F1 F2 : Sub
    F0 = fresh n m
    F1 = fresh n (suc m)
    F2 = fresh n (suc (suc m))
    m<2 : ∀ i → T (i <ℕ m) → T (i <ℕ suc (suc m))
    m<2 i p = <-trans i m (suc (suc m)) p (<-trans m (suc m) (suc (suc m)) (<-self m) (<-self (suc m)))

    eh : opTm 0 F2 (legXt Δ k (bvPre m)) ≡ h′
    eh = cong₂ (bnd (old (brep kLeg pt)) 0)
               (opTel-lc 1 (shSub 0 F2) (Δ ▸ tag ⋆ (bvar 0 k)) lcθ)
               (opSub-bvPre n (suc (suc m)) m (<-trans m (suc m) (suc (suc (suc m))) (<-self m)
                                                (<-trans (suc m) (suc (suc m)) (suc (suc (suc m))) (<-self (suc m)) (<-self (suc (suc m))))))

    E : (Γ₀ ▸ arr ⋆ (opTm 0 F0 (bvar 0 k)) (opTm 0 F0 (bvar 0 k))
            ▸ arr ⋆ (opTm 0 F1 L) (opTm 0 F1 L)
            ▸ arr (arr ⋆ (opTm 0 F2 L) (opTm 0 F2 (bvar 0 k)))
                  (comp (BI.idT (opTm 0 F2 L)) (arr ⋆ (opTm 0 F2 L) (opTm 0 F2 L)) (opTm 0 F2 (bvar 0 k)) (opTm 0 F2 (legXt Δ k (bvPre m))))
                  (comp (BI.idT (opTm 0 F2 L)) (arr ⋆ (opTm 0 F2 L) (opTm 0 F2 L)) (opTm 0 F2 (bvar 0 k)) (opTm 0 F2 (legXt Δ k (bvPre m)))))
        ≡ (Γ₂ ▸ arr (arr ⋆ L vk) body′ body′)
    E = cong₅ (λ a w₁ w₂ c bd → Γ₀ ▸ arr ⋆ a a ▸ arr ⋆ w₁ w₁ ▸ arr (arr ⋆ w₂ c) bd bd)
              (pickOr-fresh n m k (bvar 0 k) km)
              (opTm-lc 0 F1 L lcL′) (opTm-lc 0 F2 L lcL′)
              (pickOr-fresh n (suc (suc m)) k (bvar 0 k) (m<2 k km))
              (cong₅ (λ l c h (_ _ : Tm) → comp (BI.idT l) (arr ⋆ l l) c h)
                     (opTm-lc 0 F2 L lcL′) (pickOr-fresh n (suc (suc m)) k (bvar 0 k) (m<2 k km)) eh
                     (refl {x = L}) (refl {x = L}))

    wfL : (Γ ⧺ openTel n (lamTelIdπ Δ k)) ⊢ctx
    wfL = subst _⊢ctx (sym E) (▸-wf wf₂ (arr-wf body-wf body-wf))

    scL : T (scTel? n (lamTelIdπ Δ k))
    scL = subst T (sym eq) tt
      where
      eq : scTel? n (lamTelIdπ Δ k) ≡ true
      eq rewrite T→≡ sc | sc-bvPre n m = refl

    lcL : T (lcTel? 1 (lamTelIdπ Δ k))
    lcL = subst T (sym eq) tt
      where
      eq : lcTel? 1 (lamTelIdπ Δ k) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl
