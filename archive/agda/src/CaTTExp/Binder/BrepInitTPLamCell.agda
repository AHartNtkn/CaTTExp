------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 2b): Λ at the bodies of BrepInit's e and
-- e⁻ that involve only the leg π_X = π_k at the variable model, for a
-- sort k of a binder-free Δ in a binder-free Γ (L = ∀Δ.X_k):
--
--   lamπ-wf  : Λ(π_X) : L → L                      (lamMap πX)
--   lamRu-wf : Λ(ru) : Λ(id_L ; π_X) ⇒ Λ(π_X)       (lamCell iX πX (ru …))
--   lamLu-wf : Λ(lu) : Λ(π_X) ⇒ Λ(id_L ; π_X)       (lamCell πX iX (lu …))
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPLamCell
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

module Names (Δ : Ctx) (k : Nat) where
  L πX iX : Tm
  L  = allXt Δ k
  πX = legXt Δ k (bvPre (len Δ))
  iX = comp (BI.idT L) (arr ⋆ L L) (bvar 0 k) πX
  θ : Ctx
  θ = Δ ▸ tag ⋆ (bvar 0 k)

  lamπTel lamRuTel lamLuTel : Ctx
  lamπTel  = θ ▸ tag ⋆ L ▸ tag (arr ⋆ L (bvar 0 k)) πX
  lamRuTel = θ ▸ tag ⋆ L ▸ tag (arr (arr ⋆ L (bvar 0 k)) iX πX) (BI.ru L (bvar 0 k) πX)
  lamLuTel = θ ▸ tag ⋆ L ▸ tag (arr (arr ⋆ L (bvar 0 k)) πX iX) (BI.lu L (bvar 0 k) πX)

  lamOn : Ctx → Tm
  lamOn Tel = bnd (old (brep kLam pt)) 0 Tel ⟨⟩

  Λ : Tm → Tm
  Λ a = lamOf θ L (arr ⋆ L (bvar 0 k)) a

open Names public

-- These are BrepInit's terms.
lamπ≡ : ∀ Δ k → BI.lamMap Δ k (BI.πX Δ k) ≡ lamOn Δ k (lamπTel Δ k)
lamπ≡ Δ k = refl
lamRu≡ : ∀ Δ k → BI.lamCell Δ k (BI.iX Δ k) (BI.πX Δ k) (BI.ru (BI.L Δ k) (bvar 0 k) (BI.πX Δ k)) ≡ lamOn Δ k (lamRuTel Δ k)
lamRu≡ Δ k = refl
lamLu≡ : ∀ Δ k → BI.lamCell Δ k (BI.πX Δ k) (BI.iX Δ k) (BI.lu (BI.L Δ k) (bvar 0 k) (BI.πX Δ k)) ≡ lamOn Δ k (lamLuTel Δ k)
lamLu≡ Δ k = refl

module _ (Δ : Ctx) (k : Nat) (nc : ncells pt ≡ 1) (e : (Δ ==Ctx Δ) ≡ true) (lc : T (lcTel? 1 Δ))
         (sh : T (shapeOK pt)) (pos : T (positive Δ)) (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) where

  lamπ-side′ : bside (old (brep kLam pt)) 0 (lamπTel Δ k) ≡ true
  lamπ-side′
    rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ)
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | bbPre (len Δ) (len Δ) (<-self (len Δ)) | e | ==ℕ-refl′ k = refl

  lamRu-side′ : bside (old (brep kLam pt)) 0 (lamRuTel Δ k) ≡ true
  lamRu-side′
    rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ)
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | bbPre (len Δ) (len Δ) (<-self (len Δ)) | e | ==ℕ-refl′ k = refl

  lamLu-side′ : bside (old (brep kLam pt)) 0 (lamLuTel Δ k) ≡ true
  lamLu-side′
    rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ)
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | bbPre (len Δ) (len Δ) (<-self (len Δ)) | e | ==ℕ-refl′ k = refl

  lamπ-args : bargs (old (brep kLam pt)) 0 (lamπTel Δ k) ≡ ε
  lamπ-args rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl
  lamRu-args : bargs (old (brep kLam pt)) 0 (lamRuTel Δ k) ≡ ε
  lamRu-args rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl
  lamLu-args : bargs (old (brep kLam pt)) 0 (lamLuTel Δ k) ≡ ε
  lamLu-args rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl

  lamπ-res : bres (old (brep kLam pt)) 0 (lamπTel Δ k) ≡ arr ⋆ (L Δ k) (L Δ k)
  lamπ-res rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl
  lamRu-res : bres (old (brep kLam pt)) 0 (lamRuTel Δ k) ≡ arr (arr ⋆ (L Δ k) (L Δ k)) (Λ Δ k (iX Δ k)) (Λ Δ k (πX Δ k))
  lamRu-res rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl
  lamLu-res : bres (old (brep kLam pt)) 0 (lamLuTel Δ k) ≡ arr (arr ⋆ (L Δ k) (L Δ k)) (Λ Δ k (πX Δ k)) (Λ Δ k (iX Δ k))
  lamLu-res rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) = refl

------------------------------------------------------------------------
-- The opened telescope: Γ₂ = Γ ⧺ open Δ ▸ (X_k → X_k) ▸ (L → L), with
-- L and the opened leg h′ = π_k at the opened variables typed there.

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X) where

  module Opened {Γ Δ k} (nΓ : T (R.nbCtx Γ)) (nΔ : T (R.nbCtx Δ))
         (sc : T (scTel? (len Γ) Δ)) (lc : T (lcTel? 1 Δ)) (wf : (Γ ⧺ openTel (len Γ) Δ) ⊢ctx)
         (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive Δ))
         (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) (lk : lookup Δ k ≡ just ⋆) where
    n = len Γ
    m = len Δ
    Γ₀ = Γ ⧺ openTel n Δ
    vk Lt h′ : Tm
    vk = var (n + k)
    Lt = allXt Δ k
    h′ = legXt Δ k (fresh n m)
    Γ₂ = Γ₀ ▸ arr ⋆ vk vk ▸ arr ⋆ Lt Lt
    Ξ₂ : Ctx
    Ξ₂ = ε ▸ arr ⋆ vk vk ▸ arr ⋆ Lt Lt

    lcθ : T (lcTel? 1 (Δ ▸ tag ⋆ (bvar 0 k)))
    lcθ = ∧T lc tt
    lcL′ : T (lcTm? 0 Lt)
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

    L-at : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ₀ ⧺ Ξ) ⊢tm Lt ∶ ⋆
    L-at Ξ w = allX-wf {Γ₀ ⧺ Ξ} {Δ} {k} (scΞ Ξ) lc (reo Ξ w) sh pos km ks lk

    wf₁ : (Γ₀ ▸ arr ⋆ vk vk) ⊢ctx
    wf₁ = ▸-wf wf (arr-wf (vk-at ε wf) (vk-at ε wf))
    wf₂ : Γ₂ ⊢ctx
    wf₂ = ▸-wf wf₁ (arr-wf (L-at (ε ▸ arr ⋆ vk vk) wf₁) (L-at (ε ▸ arr ⋆ vk vk) wf₁))

    dL : Γ₂ ⊢tm Lt ∶ ⋆
    dL = L-at Ξ₂ wf₂
    dk : Γ₂ ⊢tm vk ∶ ⋆
    dk = vk-at Ξ₂ wf₂

    h-wf : Γ₂ ⊢tm h′ ∶ arr ⋆ Lt vk
    h-wf = subst (Γ₂ ⊢tm h′ ∶_) eT (legX-wf {Γ₂} {Δ} {k} {fresh n m} (scΞ Ξ₂) lc (reo Ξ₂ wf₂)
      sh (subst (λ c → T (0 <ℕ c)) (sym nc) tt) pos km ks lk (R.open-args selfm Γ Δ Ξ₂ wf₂))
      where
      eT : opTy 0 (fresh n m) (cellTy pt 0 (bvar 0 k ∷ allXt Δ k ∷ [])) ≡ arr ⋆ Lt vk
      eT = trans (cong (opTy 0 (fresh n m)) (cell0 (bvar 0 k) (allXt Δ k)))
                 (cong₂ (arr ⋆) (opTm-lc 0 (fresh n m) Lt lcL′) (pickOr-fresh n m k (bvar 0 k) km))

    iX′ : Tm
    iX′ = comp (BI.idT Lt) (arr ⋆ Lt Lt) vk h′
    iX-wf : Γ₂ ⊢tm iX′ ∶ arr ⋆ Lt vk
    iX-wf = TC.comp-wf sp dL dL dk (TC.idT-wf sp dL) h-wf

    F0 F1 F2 : Sub
    F0 = fresh n m
    F1 = fresh n (suc m)
    F2 = fresh n (suc (suc m))
    m<2 : ∀ i → T (i <ℕ m) → T (i <ℕ suc (suc m))
    m<2 i p = <-trans i m (suc (suc m)) p (<-trans m (suc m) (suc (suc m)) (<-self m) (<-self (suc m)))

    oL1 : opTm 0 F1 Lt ≡ Lt
    oL1 = opTm-lc 0 F1 Lt lcL′
    oL2 : opTm 0 F2 Lt ≡ Lt
    oL2 = opTm-lc 0 F2 Lt lcL′
    ok0 : opTm 0 F0 (bvar 0 k) ≡ vk
    ok0 = pickOr-fresh n m k (bvar 0 k) km
    ok2 : opTm 0 F2 (bvar 0 k) ≡ vk
    ok2 = pickOr-fresh n (suc (suc m)) k (bvar 0 k) (m<2 k km)
    eh : opTm 0 F2 (legXt Δ k (bvPre m)) ≡ h′
    eh = cong₂ (bnd (old (brep kLeg pt)) 0)
               (opTel-lc 1 (shSub 0 F2) (Δ ▸ tag ⋆ (bvar 0 k)) lcθ)
               (opSub-bvPre n (suc (suc m)) m (<-trans m (suc m) (suc (suc (suc m))) (<-self m)
                                                (<-trans (suc m) (suc (suc m)) (suc (suc (suc m))) (<-self (suc m)) (<-self (suc (suc m))))))
    eiX : opTm 0 F2 (comp (BI.idT Lt) (arr ⋆ Lt Lt) (bvar 0 k) (legXt Δ k (bvPre m))) ≡ iX′
    eiX = cong₅ (λ l c h (_ _ : Tm) → comp (BI.idT l) (arr ⋆ l l) c h) oL2 ok2 eh (refl {x = Lt}) (refl {x = Lt})

    -- The opened telescope with last entry tag A t, as Γ₂ ▸ tag A′ t′.
    lastE : ∀ A t A′ t′ → opTy 0 F2 A ≡ A′ → opTm 0 F2 t ≡ t′ →
            (Γ ⧺ openTel n (Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ Lt ▸ tag A t)) ≡ (Γ₂ ▸ arr A′ t′ t′)
    lastE A t A′ t′ eA et = cong₅ (λ a w₁ X c (_ : Tm) → Γ₀ ▸ arr ⋆ a a ▸ arr ⋆ w₁ w₁ ▸ arr X c c)
                                  ok0 oL1 eA et (refl {x = Lt})

    scT : ∀ A t → scTy? n A ≡ true → scTm? n t ≡ true → T (scTel? n (Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ Lt ▸ tag A t))
    scT A t a c = subst T (sym eq) tt
      where
      eq : scTel? n (Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ Lt ▸ tag A t) ≡ true
      eq rewrite T→≡ sc | a | c = refl

    lcT : ∀ A t → lcTy? 1 A ≡ true → lcTm? 1 t ≡ true → T (lcTel? 1 (Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ Lt ▸ tag A t))
    lcT A t a c = subst T (sym eq) tt
      where
      eq : lcTel? 1 (Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ Lt ▸ tag A t) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | a | c = refl

  private
    finish : ∀ {Γ Tel R} → T (scTel? (len Γ) Tel) → T (lcTel? 1 Tel) → (Γ ⧺ openTel (len Γ) Tel) ⊢ctx →
             bside (old (brep kLam pt)) 0 Tel ≡ true → bargs (old (brep kLam pt)) 0 Tel ≡ ε →
             bres (old (brep kLam pt)) 0 Tel ≡ R → T (lcTy? 0 R) → Γ ⊢ctx →
             Γ ⊢tm bnd (old (brep kLam pt)) 0 Tel ⟨⟩ ∶ R
    finish {Γ} {Tel} {R} scL lcL wfL sd ag rs lR wΓ =
      subst (Γ ⊢tm bnd (old (brep kLam pt)) 0 Tel ⟨⟩ ∶_) (trans (cong (opTy 0 ⟨⟩) rs) (opTy-lc 0 ⟨⟩ R lR))
        (bnd-wf scL lcL wfL (subst T (sym sd) tt) (subst (Γ ⊢args ⟨⟩ ∶_) (sym ag) (⟨⟩-a wΓ)))

  module _ {Γ Δ k} (nΓ : T (R.nbCtx Γ)) (nΔ : T (R.nbCtx Δ)) (e : (Δ ==Ctx Δ) ≡ true)
           (sc : T (scTel? (len Γ) Δ)) (lc : T (lcTel? 1 Δ)) (wf : (Γ ⧺ openTel (len Γ) Δ) ⊢ctx)
           (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive Δ))
           (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) (lk : lookup Δ k ≡ just ⋆) where
    open Opened {Γ} {Δ} {k} nΓ nΔ sc lc wf sh nc pos km ks lk
    private
      wΓ : Γ ⊢ctx
      wΓ = prefix-wf Γ (openTel (len Γ) Δ) wf
      scπ : scTm? n (πX Δ k) ≡ true
      scπ rewrite T→≡ sc | sc-bvPre n m = refl
      lcπ : lcTm? 1 (πX Δ k) ≡ true
      lcπ rewrite T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl
      scLt : scTm? n Lt ≡ true
      scLt rewrite T→≡ sc = refl
      lcLt : lcTm? 1 Lt ≡ true
      lcLt rewrite T→≡ (lcTel-suc Δ lc) = refl

    lamπ-wf : Γ ⊢tm lamOn Δ k (lamπTel Δ k) ∶ arr ⋆ (L Δ k) (L Δ k)
    lamπ-wf = finish
      (scT (arr ⋆ (L Δ k) (bvar 0 k)) (πX Δ k) (subst (λ z → (z ∧ true) ≡ true) (sym scLt) refl) scπ)
      (lcT (arr ⋆ (L Δ k) (bvar 0 k)) (πX Δ k) (subst (λ z → (z ∧ true) ≡ true) (sym lcLt) refl) lcπ)
      (subst _⊢ctx (sym (lastE (arr ⋆ (L Δ k) (bvar 0 k)) (πX Δ k) (arr ⋆ Lt vk) h′ (cong₂ (arr ⋆) oL2 ok2) eh)) (▸-wf wf₂ (arr-wf h-wf h-wf)))
      (lamπ-side′ Δ k nc e lc sh pos km ks) (lamπ-args Δ k nc e lc sh pos km ks) (lamπ-res Δ k nc e lc sh pos km ks)
      (∧T (∧T tt lcL′) lcL′) wΓ

    private
      ruA luA : Ty
      ruA = arr (arr ⋆ (L Δ k) (bvar 0 k)) (iX Δ k) (πX Δ k)
      luA = arr (arr ⋆ (L Δ k) (bvar 0 k)) (πX Δ k) (iX Δ k)
      ru₀ lu₀ : Tm
      ru₀ = BI.ru (L Δ k) (bvar 0 k) (πX Δ k)
      lu₀ = BI.lu (L Δ k) (bvar 0 k) (πX Δ k)

      scRuA : scTy? n ruA ≡ true
      scRuA rewrite T→≡ sc | sc-bvPre n m = refl
      scLuA : scTy? n luA ≡ true
      scLuA rewrite T→≡ sc | sc-bvPre n m = refl
      scRu : scTm? n ru₀ ≡ true
      scRu rewrite T→≡ sc | sc-bvPre n m = refl
      scLu : scTm? n lu₀ ≡ true
      scLu rewrite T→≡ sc | sc-bvPre n m = refl
      lcRuA : lcTy? 1 ruA ≡ true
      lcRuA rewrite T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl
      lcLuA : lcTy? 1 luA ≡ true
      lcLuA rewrite T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl
      lcRu : lcTm? 1 ru₀ ≡ true
      lcRu rewrite T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl
      lcLu : lcTm? 1 lu₀ ≡ true
      lcLu rewrite T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl
      lcRes₁ : lcTy? 0 (arr (arr ⋆ (L Δ k) (L Δ k)) (Λ Δ k (iX Δ k)) (Λ Δ k (πX Δ k))) ≡ true
      lcRes₁ rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl
      lcRes₂ : lcTy? 0 (arr (arr ⋆ (L Δ k) (L Δ k)) (Λ Δ k (πX Δ k)) (Λ Δ k (iX Δ k))) ≡ true
      lcRes₂ rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl

      ru′-wf : Γ₂ ⊢tm BI.ru Lt vk h′ ∶ arr (arr ⋆ Lt vk) iX′ h′
      ru′-wf = TC.ru-wf sp dL dk h-wf
      lu′-wf : Γ₂ ⊢tm BI.lu Lt vk h′ ∶ arr (arr ⋆ Lt vk) h′ iX′
      lu′-wf = TC.lu-wf sp dL dk h-wf

    lamRu-wf : Γ ⊢tm lamOn Δ k (lamRuTel Δ k) ∶ arr (arr ⋆ (L Δ k) (L Δ k)) (Λ Δ k (iX Δ k)) (Λ Δ k (πX Δ k))
    lamRu-wf = finish
      (scT ruA ru₀ scRuA scRu) (lcT ruA ru₀ lcRuA lcRu)
      (subst _⊢ctx (sym (lastE ruA ru₀ (arr (arr ⋆ Lt vk) iX′ h′) (BI.ru Lt vk h′)
          (cong₅ (λ l c a b′ (_ : Tm) → arr (arr ⋆ l c) a b′) oL2 ok2 eiX eh (refl {x = Lt}))
          (cong₅ (λ l c h (_ _ : Tm) → BI.ru l c h) oL2 ok2 eh (refl {x = Lt}) (refl {x = Lt}))))
        (▸-wf wf₂ (arr-wf ru′-wf ru′-wf)))
      (lamRu-side′ Δ k nc e lc sh pos km ks) (lamRu-args Δ k nc e lc sh pos km ks) (lamRu-res Δ k nc e lc sh pos km ks)
      (subst T (sym lcRes₁) tt) wΓ

    lamLu-wf : Γ ⊢tm lamOn Δ k (lamLuTel Δ k) ∶ arr (arr ⋆ (L Δ k) (L Δ k)) (Λ Δ k (πX Δ k)) (Λ Δ k (iX Δ k))
    lamLu-wf = finish
      (scT luA lu₀ scLuA scLu) (lcT luA lu₀ lcLuA lcLu)
      (subst _⊢ctx (sym (lastE luA lu₀ (arr (arr ⋆ Lt vk) h′ iX′) (BI.lu Lt vk h′)
          (cong₅ (λ l c a b′ (_ : Tm) → arr (arr ⋆ l c) a b′) oL2 ok2 eh eiX (refl {x = Lt}))
          (cong₅ (λ l c h (_ _ : Tm) → BI.lu l c h) oL2 ok2 eh (refl {x = Lt}) (refl {x = Lt}))))
        (▸-wf wf₂ (arr-wf lu′-wf lu′-wf)))
      (lamLu-side′ Δ k nc e lc sh pos km ks) (lamLu-args Δ k nc e lc sh pos km ks) (lamLu-res Δ k nc e lc sh pos km ks)
      (subst T (sym lcRes₂) tt) wΓ
