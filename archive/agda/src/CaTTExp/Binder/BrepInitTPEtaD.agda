------------------------------------------------------------------------
-- S83 / S52(b4): the derived η (Brep.etaD: Λ on cells, kLamU, of
-- β_{f;π}) at a map f : L → L, L = ∀Δ.X_k, typed in the same setting
-- as BrepInitTPEtaGen's primitive η (binder-free Γ, Δ; f typed in
-- every extension of Γ ⧺ open Δ), with the same type
-- Λ(f ; π_X) ⇒ f. So it can replace BrepInit's etaAt.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.BrepInitTPEtaD
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  (triBF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  (lawEtaLF : Signature.Ctx (cohSig b shape) → Signature.Tm (cohSig b shape))
  (triFF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  (lawBetaLF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.SyntaxLemmas K CF
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.Scoping (cohSig b shape) side mark using (tm-lc)
open import CaTTExp.Binder.BrepInitTP b shape side mark
open import CaTTExp.Binder.BrepInitTPLam b shape side mark
  using (bvPre-≈; lc-bbTel; lc-mTel; lc-bbTm; lc-bbSub; lc-mTm; lc-mSub; bbPre; sct-up; sc-bvPre; lc-bvPre; opSub-bvPre; cong₅)
open CohConstruction K _==K_ ==K-sound top? shape
  using (boundOK; shapeOK; tag; ncells; comp; lamOf; cellTy; etaDTel; lamUBody)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; bvPre)
open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
import CaTTExp.Binder.BrepInitTPCoh b shape side mark as TC
open import CaTTExp.Binder.BrepInitTPEtaGen b shape side mark triBF lawEtaLF triFF lawBetaLF
  using (L; πX; fπ; lamTelF; lamF; lamF-side′; lamF-args; lamF-res; tm-sc′; lamF-wf)

------------------------------------------------------------------------
-- The terms.

module NamesD (Δ : Ctx) (k : Nat) where
  Tθk : Ctx
  Tθk = Δ ▸ tag ⋆ (bvar 0 k)

  βF : Tm → Sub → Tm
  βF f σ = bnd (old (brep kBeta pt)) 0 (lamTelF Δ k f) σ

  etaDTelF : Tm → Ctx
  etaDTelF f = etaDTel Tθk (len Δ) (bvar 0 k) (L Δ k) f

  etaDOn : Tm → Tm
  etaDOn f = bnd (old (brep kLamU pt)) 0 (etaDTelF f) ⟨⟩

  -- the telescope spelled out
  etaDTelF≡ : ∀ f → etaDTelF f ≡ Tθk ▸ tag ⋆ (L Δ k) ▸ tag (arr ⋆ (L Δ k) (L Δ k)) (lamF Δ k f)
                                      ▸ tag (arr ⋆ (L Δ k) (L Δ k)) f
                                      ▸ tag (lamUBody (L Δ k) (L Δ k) (bvar 0 k) (πX Δ k) (lamF Δ k f) f) (βF f (bvPre (len Δ)))
  etaDTelF≡ f = refl

open NamesD public

------------------------------------------------------------------------
-- Side condition, arguments, result.

module _ (Δ : Ctx) (k : Nat) (f : Tm) (lcf : T (lcTm? 0 f)) (e : (Δ ==Ctx Δ) ≡ true) (ef : (f ==Tm f) ≡ true) where

  etaD-side′ : ncells pt ≡ 1 → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
               bside (old (brep kLamU pt)) 0 (etaDTelF Δ k f) ≡ true
  etaD-side′ nc lc sh pos km ks
    rewrite nc | e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ)
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | lc-bbTm 0 (len Δ) f lcf | lc-mTm 0 f lcf
          | bbPre (len Δ) (len Δ) (<-self (len Δ)) | e | ==ℕ-refl′ k
          | lc-bbTel 2 (len Δ) Δ (lcTel-suc Δ lc) | lc-bbTm 1 (len Δ) f (lcTm-suc f lcf)
          | lc-bbSub 1 (len Δ) (bvPre (len Δ)) (subst T (sym (lc-bvPre 1 (len Δ) tt)) tt)
          | lc-mTel 2 Δ (lcTel-suc Δ lc) | lc-mTm 1 f (lcTm-suc f lcf)
          | lc-mSub 1 (bvPre (len Δ)) (subst T (sym (lc-bvPre 1 (len Δ) tt)) tt)
          | ef | bvPre-≈ (len Δ) = refl

  etaD-args : bargs (old (brep kLamU pt)) 0 (etaDTelF Δ k f) ≡ ε
  etaD-args rewrite e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ) | e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ) = refl

  etaD-res : bres (old (brep kLamU pt)) 0 (etaDTelF Δ k f) ≡ arr (arr ⋆ (L Δ k) (L Δ k)) (lamF Δ k f) f
  etaD-res rewrite e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ) | e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ) = refl

  βF-side′ : ncells pt ≡ 1 → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
             bside (old (brep kBeta pt)) 0 (lamTelF Δ k f) ≡ true
  βF-side′ nc lc sh pos km ks
    rewrite nc | e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ)
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | lc-bbTm 0 (len Δ) f lcf
          | bbPre (len Δ) (len Δ) (<-self (len Δ)) | e | ==ℕ-refl′ k = refl

  βF-args : ncells pt ≡ 1 → bargs (old (brep kBeta pt)) 0 (lamTelF Δ k f) ≡ Δ
  βF-args nc rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) | ef = refl

  βF-res : ncells pt ≡ 1 → bres (old (brep kBeta pt)) 0 (lamTelF Δ k f)
           ≡ arr (arr ⋆ (L Δ k) (bvar 0 k)) (comp (lamF Δ k f) (arr ⋆ (L Δ k) (L Δ k)) (bvar 0 k) (πX Δ k)) (fπ Δ k f)
  βF-res nc rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) | ef = refl

------------------------------------------------------------------------
-- Typing, for a map f : L → L typed in every extension of Γ ⧺ open Δ.
-- Λ(f ; π_X) and β_{f;π} are typed in every extension of Γ ⧺ open Δ
-- (not only in Γ), since they are tags of the derived η's telescope.

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X)
         {Γ Δ : Ctx} {k : Nat} {f : Tm}
         (nΓ : T (R.nbCtx Γ)) (nΔ : T (R.nbCtx Δ)) (e : (Δ ==Ctx Δ) ≡ true) (ef : (f ==Tm f) ≡ true)
         (sc : T (scTel? (len Γ) Δ)) (lc : T (lcTel? 1 Δ)) (wf : (Γ ⧺ openTel (len Γ) Δ) ⊢ctx)
         (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive Δ))
         (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) (lk : lookup Δ k ≡ just ⋆)
         (scf : T (scTm? (len Γ) f))
         (fat : ∀ Ξ → ((Γ ⧺ openTel (len Γ) Δ) ⧺ Ξ) ⊢ctx →
                ((Γ ⧺ openTel (len Γ) Δ) ⧺ Ξ) ⊢tm f ∶ arr ⋆ (allXt Δ k) (allXt Δ k)) where

  private
    n = len Γ
    m = len Δ
    Lt = allXt Δ k
    O₀ = openTel n Δ
    Γ₀ = Γ ⧺ O₀

    lcf : T (lcTm? 0 f)
    lcf = tm-lc (fat ε wf)
    lcθ : T (lcTel? 1 (Δ ▸ tag ⋆ (bvar 0 k)))
    lcθ = ∧T lc tt
    lcL′ : T (lcTm? 0 Lt)
    lcL′ = ∧T lcθ tt

    <-plus : ∀ a i m → T (i <ℕ m) → T ((a + i) <ℕ (a + m))
    <-plus zero    i m p = p
    <-plus (suc a) i m p = <-plus a i m p

    m<2 : ∀ i → T (i <ℕ m) → T (i <ℕ suc (suc m))
    m<2 i p = <-trans i m (suc (suc m)) p (<-trans m (suc m) (suc (suc m)) (<-self m) (<-self (suc m)))

    fZ : ∀ Y → (Γ ⧺ (O₀ ⧺ Y)) ⊢ctx → (Γ ⧺ (O₀ ⧺ Y)) ⊢tm f ∶ arr ⋆ Lt Lt
    fZ Y w = subst (λ C → C ⊢tm f ∶ arr ⋆ Lt Lt) (R.⧺-assoc Γ O₀ Y) (fat Y (subst _⊢ctx (sym (R.⧺-assoc Γ O₀ Y)) w))

    reoZ : ∀ Z → (Γ ⧺ Z) ⊢ctx → ((Γ ⧺ Z) ⧺ openTel (len (Γ ⧺ Z)) Δ) ⊢ctx
    reoZ Z w = R.reopen closed mren Γ Z Δ nΓ nΔ sc wf w

    LZ : ∀ Z → (Γ ⧺ Z) ⊢ctx → (Γ ⧺ Z) ⊢tm Lt ∶ ⋆
    LZ Z w = allX-wf {Γ ⧺ Z} {Δ} {k} (sct-up Γ Z Δ sc) lc (reoZ Z w) sh pos km ks lk

  -- The opened-telescope premise of Λ(f ; π_X) and β_{f;π} in Γ ⧺ (O₀ ⧺ Ξ).
  lamTel-at : ∀ Ξ → (Γ ⧺ (O₀ ⧺ Ξ)) ⊢ctx →
              T (scTel? (len (Γ ⧺ (O₀ ⧺ Ξ))) (lamTelF Δ k f)) × T (lcTel? 1 (lamTelF Δ k f)) ×
              ((Γ ⧺ (O₀ ⧺ Ξ)) ⧺ openTel (len (Γ ⧺ (O₀ ⧺ Ξ))) (lamTelF Δ k f)) ⊢ctx
  lamTel-at Ξ w = scL , lcL , wfL
    where
    Z = O₀ ⧺ Ξ
    G = Γ ⧺ Z
    nG = len G
    O = openTel nG Δ
    H₀ = G ⧺ O
    vk : Tm
    vk = var (nG + k)

    eqH : ∀ Y → H₀ ⧺ Y ≡ Γ ⧺ ((Z ⧺ O) ⧺ Y)
    eqH Y = trans (cong (_⧺ Y) (R.⧺-assoc Γ Z O)) (R.⧺-assoc Γ (Z ⧺ O) Y)
    eqF : ∀ Y → H₀ ⧺ Y ≡ Γ ⧺ (O₀ ⧺ ((Ξ ⧺ O) ⧺ Y))
    eqF Y = trans (eqH Y) (cong (Γ ⧺_) (trans (cong (_⧺ Y) (R.⧺-assoc O₀ Ξ O)) (R.⧺-assoc O₀ (Ξ ⧺ O) Y)))

    LH : ∀ Y → (H₀ ⧺ Y) ⊢ctx → (H₀ ⧺ Y) ⊢tm Lt ∶ ⋆
    LH Y w′ = subst (λ C → C ⊢tm Lt ∶ ⋆) (sym (eqH Y)) (LZ ((Z ⧺ O) ⧺ Y) (subst _⊢ctx (eqH Y) w′))
    fH : ∀ Y → (H₀ ⧺ Y) ⊢ctx → (H₀ ⧺ Y) ⊢tm f ∶ arr ⋆ Lt Lt
    fH Y w′ = subst (λ C → C ⊢tm f ∶ arr ⋆ Lt Lt) (sym (eqF Y)) (fZ ((Ξ ⧺ O) ⧺ Y) (subst _⊢ctx (eqF Y) w′))

    lenH : len H₀ ≡ nG + m
    lenH = trans (len-⧺ G O) (cong (nG +_) (len-openTel nG Δ))
    vkH : ∀ Y → (H₀ ⧺ Y) ⊢ctx → (H₀ ⧺ Y) ⊢tm vk ∶ ⋆
    vkH Y w′ = var-wf w′ (trans (R.lookup-preB closed mren H₀ Y (nG + k)
                                  (subst (λ z → T ((nG + k) <ℕ z)) (sym lenH) (<-plus nG k m km)))
                                (lookup-open G Δ k km lk))

    w₀ : H₀ ⊢ctx
    w₀ = reoZ Z w
    Ξ₁ Ξ₂ : Ctx
    Ξ₁ = ε ▸ arr ⋆ vk vk
    Ξ₂ = Ξ₁ ▸ arr ⋆ Lt Lt
    w₁ : (H₀ ⧺ Ξ₁) ⊢ctx
    w₁ = ▸-wf w₀ (arr-wf (vkH ε w₀) (vkH ε w₀))
    w₂ : (H₀ ⧺ Ξ₂) ⊢ctx
    w₂ = ▸-wf w₁ (arr-wf (LH Ξ₁ w₁) (LH Ξ₁ w₁))

    h′ : Tm
    h′ = legXt Δ k (fresh nG m)
    h-wf : (H₀ ⧺ Ξ₂) ⊢tm h′ ∶ arr ⋆ Lt vk
    h-wf = subst ((H₀ ⧺ Ξ₂) ⊢tm h′ ∶_) eT
      (legX-wf {H₀ ⧺ Ξ₂} {Δ} {k} {fresh nG m} scH lc reoH sh (subst (λ c → T (0 <ℕ c)) (sym nc) tt)
               pos km ks lk (R.open-args selfm G Δ Ξ₂ w₂))
      where
      scH : T (scTel? (len (H₀ ⧺ Ξ₂)) Δ)
      scH = subst (λ C → T (scTel? (len C) Δ)) (sym (eqH Ξ₂)) (sct-up Γ ((Z ⧺ O) ⧺ Ξ₂) Δ sc)
      reoH : ((H₀ ⧺ Ξ₂) ⧺ openTel (len (H₀ ⧺ Ξ₂)) Δ) ⊢ctx
      reoH = subst (λ C → (C ⧺ openTel (len C) Δ) ⊢ctx) (sym (eqH Ξ₂)) (reoZ ((Z ⧺ O) ⧺ Ξ₂) (subst _⊢ctx (eqH Ξ₂) w₂))
      eT : opTy 0 (fresh nG m) (cellTy pt 0 (bvar 0 k ∷ allXt Δ k ∷ [])) ≡ arr ⋆ Lt vk
      eT = trans (cong (opTy 0 (fresh nG m)) (cell0 (bvar 0 k) (allXt Δ k)))
                 (cong₂ (arr ⋆) (opTm-lc 0 (fresh nG m) Lt lcL′) (pickOr-fresh nG m k (bvar 0 k) km))

    body′ : Tm
    body′ = comp f (arr ⋆ Lt Lt) vk h′
    body-wf : (H₀ ⧺ Ξ₂) ⊢tm body′ ∶ arr ⋆ Lt vk
    body-wf = TC.comp-wf sp (LH Ξ₂ w₂) (LH Ξ₂ w₂) (vkH Ξ₂ w₂) (fH Ξ₂ w₂) h-wf

    F0 F1 F2 : Sub
    F0 = fresh nG m
    F1 = fresh nG (suc m)
    F2 = fresh nG (suc (suc m))

    eh : opTm 0 F2 (legXt Δ k (bvPre m)) ≡ h′
    eh = cong₂ (bnd (old (brep kLeg pt)) 0)
               (opTel-lc 1 (shSub 0 F2) (Δ ▸ tag ⋆ (bvar 0 k)) lcθ)
               (opSub-bvPre nG (suc (suc m)) m (<-trans m (suc m) (suc (suc (suc m))) (<-self m)
                                                (<-trans (suc m) (suc (suc m)) (suc (suc (suc m))) (<-self (suc m)) (<-self (suc (suc m))))))

    E : (H₀ ▸ arr ⋆ (opTm 0 F0 (bvar 0 k)) (opTm 0 F0 (bvar 0 k))
            ▸ arr ⋆ (opTm 0 F1 Lt) (opTm 0 F1 Lt)
            ▸ arr (arr ⋆ (opTm 0 F2 Lt) (opTm 0 F2 (bvar 0 k)))
                  (comp (opTm 0 F2 f) (arr ⋆ (opTm 0 F2 Lt) (opTm 0 F2 Lt)) (opTm 0 F2 (bvar 0 k)) (opTm 0 F2 (legXt Δ k (bvPre m))))
                  (comp (opTm 0 F2 f) (arr ⋆ (opTm 0 F2 Lt) (opTm 0 F2 Lt)) (opTm 0 F2 (bvar 0 k)) (opTm 0 F2 (legXt Δ k (bvPre m)))))
        ≡ ((H₀ ⧺ Ξ₂) ▸ arr (arr ⋆ Lt vk) body′ body′)
    E = cong₅ (λ a w₁ w₂ c bd → H₀ ▸ arr ⋆ a a ▸ arr ⋆ w₁ w₁ ▸ arr (arr ⋆ w₂ c) bd bd)
              (pickOr-fresh nG m k (bvar 0 k) km)
              (opTm-lc 0 F1 Lt lcL′) (opTm-lc 0 F2 Lt lcL′)
              (pickOr-fresh nG (suc (suc m)) k (bvar 0 k) (m<2 k km))
              (cong₅ (λ g l c h (_ : Tm) → comp g (arr ⋆ l l) c h)
                     (opTm-lc 0 F2 f lcf)
                     (opTm-lc 0 F2 Lt lcL′) (pickOr-fresh nG (suc (suc m)) k (bvar 0 k) (m<2 k km)) eh
                     (refl {x = Lt}))

    wfL : (G ⧺ openTel nG (lamTelF Δ k f)) ⊢ctx
    wfL = subst _⊢ctx (sym E) (▸-wf w₂ (arr-wf body-wf body-wf))

    scfG : T (scTm? nG f)
    scfG = tm-sc′ (fZ Ξ w)

    scL : T (scTel? nG (lamTelF Δ k f))
    scL = subst T (sym eq) tt
      where
      eq : scTel? nG (lamTelF Δ k f) ≡ true
      eq rewrite T→≡ (sct-up Γ Z Δ sc) | T→≡ scfG | sc-bvPre nG m = refl

    lcL : T (lcTel? 1 (lamTelF Δ k f))
    lcL = subst T (sym eq) tt
      where
      eq : lcTel? 1 (lamTelF Δ k f) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | T→≡ (lcTm-suc f lcf) | lc-bvPre 1 m tt = refl

  private
    lcRes : T (lcTm? 0 (lamF Δ k f))
    lcRes = subst T (sym eq) tt
      where
      eq : lcTm? 0 (lamF Δ k f) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | T→≡ (lcTm-suc f lcf) | lc-bvPre 1 m tt = refl

    vk h₀ : Tm
    vk = var (n + k)
    h₀ = legXt Δ k (fresh n m)

    βTyO : Ty
    βTyO = arr (arr ⋆ Lt vk) (comp (lamF Δ k f) (arr ⋆ Lt Lt) vk h₀) (comp f (arr ⋆ Lt Lt) vk h₀)

  -- Λ(f ; π_X) : L → L in every extension.
  lamF-at : ∀ Ξ → (Γ ⧺ (O₀ ⧺ Ξ)) ⊢ctx → (Γ ⧺ (O₀ ⧺ Ξ)) ⊢tm lamF Δ k f ∶ arr ⋆ Lt Lt
  lamF-at Ξ w =
    let (scL , lcL , wfL) = lamTel-at Ξ w in
    subst ((Γ ⧺ (O₀ ⧺ Ξ)) ⊢tm lamF Δ k f ∶_)
      (trans (cong (opTy 0 ⟨⟩) (lamF-res Δ k f lcf e ef nc)) (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt lcL′) lcL′)))
      (bnd-wf scL lcL wfL
        (subst T (sym (lamF-side′ Δ k f lcf e ef nc lc sh pos km ks)) tt)
        (subst ((Γ ⧺ (O₀ ⧺ Ξ)) ⊢args ⟨⟩ ∶_) (sym (lamF-args Δ k f lcf e ef nc)) (⟨⟩-a w)))

  -- β_{f;π} at the generic model (the outer Δ's variables) in every
  -- extension: Λ(f ; π_X) ; π ⇒ f ; π.
  βF-at : ∀ Ξ → (Γ ⧺ (O₀ ⧺ Ξ)) ⊢ctx → (Γ ⧺ (O₀ ⧺ Ξ)) ⊢tm βF Δ k f (fresh n m) ∶ βTyO
  βF-at Ξ w =
    let (scL , lcL , wfL) = lamTel-at Ξ w in
    subst ((Γ ⧺ (O₀ ⧺ Ξ)) ⊢tm βF Δ k f (fresh n m) ∶_)
      (trans (cong (opTy 0 (fresh n m)) (βF-res Δ k f lcf e ef nc)) eTy)
      (bnd-wf scL lcL wfL
        (subst T (sym (βF-side′ Δ k f lcf e ef nc lc sh pos km ks)) tt)
        (subst ((Γ ⧺ (O₀ ⧺ Ξ)) ⊢args fresh n m ∶_) (sym (βF-args Δ k f lcf e ef nc))
          (subst (λ C → C ⊢args fresh n m ∶ Δ) (R.⧺-assoc Γ O₀ Ξ)
            (R.open-args selfm Γ Δ Ξ (subst _⊢ctx (sym (R.⧺-assoc Γ O₀ Ξ)) w)))))
    where
    eh0 : opTm 0 (fresh n m) (legXt Δ k (bvPre m)) ≡ h₀
    eh0 = cong₂ (bnd (old (brep kLeg pt)) 0)
                (opTel-lc 1 (shSub 0 (fresh n m)) (Δ ▸ tag ⋆ (bvar 0 k)) lcθ)
                (opSub-bvPre n m m (<-self m))
    eTy : opTy 0 (fresh n m) (arr (arr ⋆ Lt (bvar 0 k)) (comp (lamF Δ k f) (arr ⋆ Lt Lt) (bvar 0 k) (πX Δ k)) (fπ Δ k f))
          ≡ βTyO
    eTy rewrite opTm-lc 0 (fresh n m) Lt lcL′ | pickOr-fresh n m k (bvar 0 k) km | eh0
              | opTm-lc 0 (fresh n m) (lamF Δ k f) lcRes | opTm-lc 0 (fresh n m) f lcf = refl

  ----------------------------------------------------------------------
  -- The derived η at f: Λ(f ; π_X) ⇒ f, the primitive η's type
  -- (BrepInitTPEtaGen.etaF-wf).

  private
    u : Tm
    u = lamF Δ k f
    βo : Tm
    βo = βF Δ k f (fresh n m)

    toZ : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ ⧺ (O₀ ⧺ Ξ)) ⊢ctx
    toZ Ξ w = subst _⊢ctx (R.⧺-assoc Γ O₀ Ξ) w
    fromZ : ∀ Ξ {t A} → (Γ ⧺ (O₀ ⧺ Ξ)) ⊢tm t ∶ A → (Γ₀ ⧺ Ξ) ⊢tm t ∶ A
    fromZ Ξ {t} {A} d = subst (λ C → C ⊢tm t ∶ A) (sym (R.⧺-assoc Γ O₀ Ξ)) d

    lenΓ₀ : len Γ₀ ≡ n + m
    lenΓ₀ = trans (len-⧺ Γ O₀) (cong (n +_) (len-openTel n Δ))
    vk-at : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ₀ ⧺ Ξ) ⊢tm vk ∶ ⋆
    vk-at Ξ w = var-wf w (trans (R.lookup-preB closed mren Γ₀ Ξ (n + k)
                                  (subst (λ z → T ((n + k) <ℕ z)) (sym lenΓ₀) (<-plus n k m km)))
                                (lookup-open Γ Δ k km lk))
    L-at : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ₀ ⧺ Ξ) ⊢tm Lt ∶ ⋆
    L-at Ξ w = fromZ Ξ (LZ (O₀ ⧺ Ξ) (toZ Ξ w))

    Ξ₁ Ξ₂ Ξ₃ Ξ₄ : Ctx
    Ξ₁ = ε ▸ arr ⋆ vk vk
    Ξ₂ = Ξ₁ ▸ arr ⋆ Lt Lt
    Ξ₃ = Ξ₂ ▸ arr (arr ⋆ Lt Lt) u u
    Ξ₄ = Ξ₃ ▸ arr (arr ⋆ Lt Lt) f f

    w₁ : (Γ₀ ⧺ Ξ₁) ⊢ctx
    w₁ = ▸-wf wf (arr-wf (vk-at ε wf) (vk-at ε wf))
    w₂ : (Γ₀ ⧺ Ξ₂) ⊢ctx
    w₂ = ▸-wf w₁ (arr-wf (L-at Ξ₁ w₁) (L-at Ξ₁ w₁))
    u₂ : (Γ₀ ⧺ Ξ₂) ⊢tm u ∶ arr ⋆ Lt Lt
    u₂ = fromZ Ξ₂ (lamF-at Ξ₂ (toZ Ξ₂ w₂))
    w₃ : (Γ₀ ⧺ Ξ₃) ⊢ctx
    w₃ = ▸-wf w₂ (arr-wf u₂ u₂)
    w₄ : (Γ₀ ⧺ Ξ₄) ⊢ctx
    w₄ = ▸-wf w₃ (arr-wf (fat Ξ₃ w₃) (fat Ξ₃ w₃))
    β₄ : (Γ₀ ⧺ Ξ₄) ⊢tm βo ∶ βTyO
    β₄ = fromZ Ξ₄ (βF-at Ξ₄ (toZ Ξ₄ w₄))

    up : ∀ a c → T (a <ℕ c) → T (a <ℕ suc c)
    up a c p = <-trans a c (suc c) p (<-self c)
    m<4 : T (k <ℕ suc (suc (suc (suc m))))
    m<4 = up k _ (up k _ (up k _ (up k m km)))
    m<5 : T (m <ℕ suc (suc (suc (suc (suc m)))))
    m<5 = up m _ (up m _ (up m _ (up m _ (<-self m))))

    F4 : Sub
    F4 = fresh n (suc (suc (suc (suc m))))

    lcLam : T (lcTel? 1 (lamTelF Δ k f))
    lcLam = fst (snd (lamTel-at ε (toZ ε wf)))

    mkE : Tm → Tm → Tm → Tm → Tm → Tm → Ty → Tm → Ctx
    mkE a l1 l2 u2 l3 f3 A b =
      Γ₀ ▸ arr ⋆ a a ▸ arr ⋆ l1 l1 ▸ arr (arr ⋆ l2 l2) u2 u2 ▸ arr (arr ⋆ l3 l3) f3 f3 ▸ arr A b b
    congE : ∀ {a a′ l1 l1′ l2 l2′ u2 u2′ l3 l3′ f3 f3′ A A′ b b′} →
            a ≡ a′ → l1 ≡ l1′ → l2 ≡ l2′ → u2 ≡ u2′ → l3 ≡ l3′ → f3 ≡ f3′ → A ≡ A′ → b ≡ b′ →
            mkE a l1 l2 u2 l3 f3 A b ≡ mkE a′ l1′ l2′ u2′ l3′ f3′ A′ b′
    congE refl refl refl refl refl refl refl refl = refl

    eh4 : opTm 0 F4 (legXt Δ k (bvPre m)) ≡ h₀
    eh4 = cong₂ (bnd (old (brep kLeg pt)) 0)
                (opTel-lc 1 (shSub 0 F4) (Δ ▸ tag ⋆ (bvar 0 k)) lcθ)
                (opSub-bvPre n (suc (suc (suc (suc m)))) m m<5)
    eA : opTy 0 F4 (lamUBody (L Δ k) (L Δ k) (bvar 0 k) (πX Δ k) u f) ≡ βTyO
    eA = cong₅ (λ l z u′ f′ h → arr (arr ⋆ l z) (comp u′ (arr ⋆ l l) z h) (comp f′ (arr ⋆ l l) z h))
               (opTm-lc 0 F4 Lt lcL′) (pickOr-fresh n (suc (suc (suc (suc m)))) k (bvar 0 k) m<4)
               (opTm-lc 0 F4 u lcRes) (opTm-lc 0 F4 f lcf) eh4
    eb : opTm 0 F4 (βF Δ k f (bvPre m)) ≡ βo
    eb = cong₂ (bnd (old (brep kBeta pt)) 0)
               (opTel-lc 1 (shSub 0 F4) (lamTelF Δ k f) lcLam)
               (opSub-bvPre n (suc (suc (suc (suc m)))) m m<5)

    E : Γ ⧺ openTel n (etaDTelF Δ k f) ≡ (Γ₀ ⧺ Ξ₄) ▸ arr βTyO βo βo
    E = congE (pickOr-fresh n m k (bvar 0 k) km)
              (opTm-lc 0 (fresh n (suc m)) Lt lcL′)
              (opTm-lc 0 (fresh n (suc (suc m))) Lt lcL′) (opTm-lc 0 (fresh n (suc (suc m))) u lcRes)
              (opTm-lc 0 (fresh n (suc (suc (suc m)))) Lt lcL′) (opTm-lc 0 (fresh n (suc (suc (suc m)))) f lcf)
              eA eb

    wfE : (Γ ⧺ openTel n (etaDTelF Δ k f)) ⊢ctx
    wfE = subst _⊢ctx (sym E) (▸-wf w₄ (arr-wf β₄ β₄))

  etaD-wf : Γ ⊢tm etaDOn Δ k f ∶ arr (arr ⋆ Lt Lt) (lamF Δ k f) f
  etaD-wf =
    subst (Γ ⊢tm etaDOn Δ k f ∶_)
      (trans (cong (opTy 0 ⟨⟩) (etaD-res Δ k f lcf e ef)) (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt (∧T lcL′ lcL′)) (∧T lcRes lcf))))
      (bnd-wf scE lcE wfE
        (subst T (sym (etaD-side′ Δ k f lcf e ef nc lc sh pos km ks)) tt)
        (subst (Γ ⊢args ⟨⟩ ∶_) (sym (etaD-args Δ k f lcf e ef)) (⟨⟩-a (prefix-wf Γ O₀ wf))))
    where
    scE : T (scTel? n (etaDTelF Δ k f))
    scE = subst T (sym eq) tt
      where
      eq : scTel? n (etaDTelF Δ k f) ≡ true
      eq rewrite T→≡ sc | T→≡ scf | sc-bvPre n m | T→≡ sc | T→≡ scf | sc-bvPre n m = refl
    lcE : T (lcTel? 1 (etaDTelF Δ k f))
    lcE = subst T (sym eq) tt
      where
      eq : lcTel? 1 (etaDTelF Δ k f) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | T→≡ (lcTm-suc f lcf) | lc-bvPre 1 m tt
               | T→≡ (lcTel-suc Δ (lcTel-suc Δ lc)) | T→≡ (lcTm-suc f (lcTm-suc f lcf)) | lc-bvPre 2 m tt = refl

  ----------------------------------------------------------------------
  -- η⁻ as (DES)'s left inverse of the derived η: f ⇒ Λ(f ; π_X), the
  -- primitive η⁻'s type (BrepInitTPEtaGen.etaIF-wf). It needs f typed
  -- in Γ itself and the mark judgment to accept the derived η as inv
  -- (expected under the integrated kernel's marks, where kLamU is inv
  -- when its body β is and β is inv; not checked here).

  etaIDOn : Tm
  etaIDOn = bnd (dz (Des.des Des.linvK 2)) 0 ε (⟨⟩ ,ₛ Lt ,ₛ Lt ,ₛ lamF Δ k f ,ₛ f ,ₛ etaDOn Δ k f)

  module _ (fΓ : Γ ⊢tm f ∶ arr ⋆ Lt Lt)
           (invη : T (mark Γ BM.minv (etaDOn Δ k f))) where

    etaID-wf : Γ ⊢tm etaIDOn ∶ arr (arr ⋆ Lt Lt) f (lamF Δ k f)
    etaID-wf =
      bnd-wf tt tt w (subst T (sym refl) tt)
        (,-a (,-a (,-a (,-a (,-a (⟨⟩-a w) LΓ tt) LΓ tt) lamΓ tt) fΓ tt) etaD-wf (∧T invη tt))
      where
      w : Γ ⊢ctx
      w = prefix-wf Γ O₀ wf
      LΓ : Γ ⊢tm Lt ∶ ⋆
      LΓ = allX-wf {Γ} {Δ} {k} sc lc wf sh pos km ks lk
      lamΓ : Γ ⊢tm lamF Δ k f ∶ arr ⋆ Lt Lt
      lamΓ = lamF-wf closed sp mren selfm cell0 nΓ nΔ e ef sc lc wf sh nc pos km ks lk scf fat
