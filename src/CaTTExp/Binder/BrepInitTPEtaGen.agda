------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 4a): BREP's η, η⁻ and Λ(f ; π_X) at any
-- map f : L → L (L = ∀Δ.X_k, k a sort) that is typed in every
-- extension of Γ ⧺ open Δ, for binder-free Γ and Δ; then at
-- f = π_gen, the leg at BrepInit's generic model:
--
--   etaF-wf  : Λ(f ; π_X) ⇒ f        (BrepInit's etaAt f)
--   etaIF-wf : f ⇒ Λ(f ; π_X)        (etaIAt f)
--   lamF-wf  : Λ(f ; π_X) : L → L    (lamMap (f ; π_X))
--
-- At f = π_gen these are the steps etaAt πg, etaIAt πg and lamMap gX of
-- BrepInit's e and e⁻ (J2's middle).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPEtaGen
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
  using (bvPre-≈; lc-bbTel; lc-mTel; lc-bbTm; lc-mTm; bbPre; sct-up; sc-bvPre; lc-bvPre; opSub-bvPre; cong₅)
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
  triBF lawEtaLF triFF lawBetaLF as BI
import CaTTExp.Binder.BrepInitTPGen b shape side mark triBF lawEtaLF triFF lawBetaLF as TG

------------------------------------------------------------------------
-- The terms.

module Names (Δ : Ctx) (k : Nat) where
  L : Tm
  L = allXt Δ k
  πX : Tm
  πX = legXt Δ k (bvPre (len Δ))

  etaTelF : Tm → Ctx
  etaTelF f = Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ L ▸ tag (arr ⋆ L L) f

  fπ : Tm → Tm
  fπ f = comp f (arr ⋆ L L) (bvar 0 k) πX

  lamTelF : Tm → Ctx
  lamTelF f = Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ L ▸ tag (arr ⋆ L (bvar 0 k)) (fπ f)

  -- Λ(f ; π_X).
  lamF : Tm → Tm
  lamF f = lamOf (Δ ▸ tag ⋆ (bvar 0 k)) L (arr ⋆ L (bvar 0 k)) (fπ f)

  etaOn etaIOn : Ctx → Tm
  etaOn  Tel = bnd (old (brep kEta pt))  0 Tel ⟨⟩
  etaIOn Tel = bnd (old (brep kEtaI pt)) 0 Tel ⟨⟩

  πgen : Tm
  πgen = legXt Δ k (BI.genModel Δ)

open Names public

-- These are BrepInit's etaAt f, etaIAt f, lamMap (f ; π_X), and π_gen.
etaAt≡ : ∀ Δ k f → BI.etaAt Δ k f ≡ etaOn Δ k (etaTelF Δ k f)
etaAt≡ Δ k f = refl
etaIAt≡ : ∀ Δ k f → BI.etaIAt Δ k f ≡ etaIOn Δ k (etaTelF Δ k f)
etaIAt≡ Δ k f = refl
lamMap≡ : ∀ Δ k f → BI.lamMap Δ k (comp f (arr ⋆ (BI.allX Δ k) (BI.allX Δ k)) (bvar 0 k) (BI.πX Δ k)) ≡ lamF Δ k f
lamMap≡ Δ k f = refl
πg≡ : ∀ Δ k → BI.πg Δ k ≡ πgen Δ k
πg≡ Δ k = refl
gX≡ : ∀ Δ k → BI.gX Δ k ≡ fπ Δ k (πgen Δ k)
gX≡ Δ k = refl

------------------------------------------------------------------------
-- Side conditions, arguments and results (f locally closed).

module _ (Δ : Ctx) (k : Nat) (f : Tm) (lcf : T (lcTm? 0 f)) (e : (Δ ==Ctx Δ) ≡ true) (ef : (f ==Tm f) ≡ true) where

  etaF-side′ : T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
               bside (old (brep kEta pt)) 0 (etaTelF Δ k f) ≡ true
  etaF-side′ lc sh pos km ks
    rewrite e | ==ℕ-refl′ k | ef
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | lc-bbTm 0 (len Δ) f lcf | lc-mTm 0 f lcf
          | e | ==ℕ-refl′ k | ef = refl

  etaIF-side′ : T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
                bside (old (brep kEtaI pt)) 0 (etaTelF Δ k f) ≡ true
  etaIF-side′ lc sh pos km ks
    rewrite e | ==ℕ-refl′ k | ef
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | lc-bbTm 0 (len Δ) f lcf | lc-mTm 0 f lcf
          | e | ==ℕ-refl′ k | ef = refl

  etaF-args : bargs (old (brep kEta pt)) 0 (etaTelF Δ k f) ≡ ε
  etaF-args rewrite e | ==ℕ-refl′ k | ef = refl
  etaIF-args : bargs (old (brep kEtaI pt)) 0 (etaTelF Δ k f) ≡ ε
  etaIF-args rewrite e | ==ℕ-refl′ k | ef = refl

  etaF-res : bres (old (brep kEta pt)) 0 (etaTelF Δ k f) ≡ arr (arr ⋆ (L Δ k) (L Δ k)) (lamF Δ k f) f
  etaF-res rewrite e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ) | ef = refl
  etaIF-res : bres (old (brep kEtaI pt)) 0 (etaTelF Δ k f) ≡ arr (arr ⋆ (L Δ k) (L Δ k)) f (lamF Δ k f)
  etaIF-res rewrite e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ) | ef = refl

  lamF-side′ : ncells pt ≡ 1 → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) →
               T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
               bside (old (brep kLam pt)) 0 (lamTelF Δ k f) ≡ true
  lamF-side′ nc lc sh pos km ks
    rewrite nc | e | ==ℕ-refl′ k | ef | bvPre-≈ (len Δ)
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | lc-bbTm 0 (len Δ) f lcf
          | bbPre (len Δ) (len Δ) (<-self (len Δ)) | e | ==ℕ-refl′ k = refl

  lamF-args : ncells pt ≡ 1 → bargs (old (brep kLam pt)) 0 (lamTelF Δ k f) ≡ ε
  lamF-args nc rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) | ef = refl

  lamF-res : ncells pt ≡ 1 → bres (old (brep kLam pt)) 0 (lamTelF Δ k f) ≡ arr ⋆ (L Δ k) (L Δ k)
  lamF-res nc rewrite nc | e | ==ℕ-refl′ k | bvPre-≈ (len Δ) | ef = refl

------------------------------------------------------------------------
-- Well-typed terms are scoped (the term part of Scoping.tm-sc, which
-- needs no binder laws).

lookup-<″ : ∀ Γ i {A} → lookup Γ i ≡ just A → T (i <ℕ len Γ)
lookup-<″ (Γ ▸[ _ ] B) i eq with i ==ℕ len Γ in e
... | true  rewrite ==→≡ i (len Γ) e = <-self (len Γ)
... | false = <-suc i (len Γ) (lookup-<″ Γ i eq)

mutual
  tm-sc′ : ∀ {Γ t A} → Γ ⊢tm t ∶ A → T (scTm? (len Γ) t)
  tm-sc′ {Γ} (var-wf {i = i} w eq) = lookup-<″ Γ i eq
  tm-sc′ (coh-wf _ _ _ _ s)   = sub-sc′ s
  tm-sc′ (cst-wf _ _)         = tt
  tm-sc′ (bnd-wf sc _ _ _ as) = ∧T sc (args-sc′ as)

  sub-sc′ : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → T (scSub? (len Γ) σ)
  sub-sc′ (⟨⟩-wf _)    = tt
  sub-sc′ (,-wf s d _) = ∧T (sub-sc′ s) (tm-sc′ d)

  args-sc′ : ∀ {Γ ts Θ} → Γ ⊢args ts ∶ Θ → T (scSub? (len Γ) ts)
  args-sc′ (⟨⟩-a _)    = tt
  args-sc′ (,-a s d _) = ∧T (args-sc′ s) (tm-sc′ d)

------------------------------------------------------------------------
-- The binder rules, for a map f : L → L typed in every extension of
-- Γ ⧺ open Δ (L is re-opened inside the telescope by BrepInitTPRen).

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
    Γ₀ = Γ ⧺ openTel n Δ
    vk Lt h′ : Tm
    vk = var (n + k)
    Lt = allXt Δ k
    h′ = legXt Δ k (fresh n m)
    Γ₁ = Γ₀ ▸ arr ⋆ vk vk
    Γ₂ = Γ₁ ▸ arr ⋆ Lt Lt
    Ξ₂ : Ctx
    Ξ₂ = ε ▸ arr ⋆ vk vk ▸ arr ⋆ Lt Lt

    lcf : T (lcTm? 0 f)
    lcf = tm-lc (fat ε wf)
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

    wf₁ : Γ₁ ⊢ctx
    wf₁ = ▸-wf wf (arr-wf (vk-at ε wf) (vk-at ε wf))
    wf₂ : Γ₂ ⊢ctx
    wf₂ = ▸-wf wf₁ (arr-wf (L-at (ε ▸ arr ⋆ vk vk) wf₁) (L-at (ε ▸ arr ⋆ vk vk) wf₁))

    F0 F1 F2 : Sub
    F0 = fresh n m
    F1 = fresh n (suc m)
    F2 = fresh n (suc (suc m))
    m<2 : ∀ i → T (i <ℕ m) → T (i <ℕ suc (suc m))
    m<2 i p = <-trans i m (suc (suc m)) p (<-trans m (suc m) (suc (suc m)) (<-self m) (<-self (suc m)))

    lcTel-suc′ : T (lcTel? 2 Δ)
    lcTel-suc′ = lcTel-suc Δ lc

  ----------------------------------------------------------------------
  -- η and η⁻ at f.

  etaTelF-wf : T (scTel? n (etaTelF Δ k f)) × T (lcTel? 1 (etaTelF Δ k f)) × (Γ ⧺ openTel n (etaTelF Δ k f)) ⊢ctx
  etaTelF-wf = scL , lcL , wfL
    where
    E : (Γ₀ ▸ arr ⋆ (opTm 0 F0 (bvar 0 k)) (opTm 0 F0 (bvar 0 k))
            ▸ arr ⋆ (opTm 0 F1 Lt) (opTm 0 F1 Lt)
            ▸ arr (arr ⋆ (opTm 0 F2 Lt) (opTm 0 F2 Lt)) (opTm 0 F2 f) (opTm 0 F2 f))
        ≡ (Γ₂ ▸ arr (arr ⋆ Lt Lt) f f)
    E = cong₅ (λ a w₁ w₂ g (_ : Tm) → Γ₀ ▸ arr ⋆ a a ▸ arr ⋆ w₁ w₁ ▸ arr (arr ⋆ w₂ w₂) g g)
              (pickOr-fresh n m k (bvar 0 k) km) (opTm-lc 0 F1 Lt lcL′) (opTm-lc 0 F2 Lt lcL′)
              (opTm-lc 0 F2 f lcf) (refl {x = f})

    wfL : (Γ ⧺ openTel n (etaTelF Δ k f)) ⊢ctx
    wfL = subst _⊢ctx (sym E) (▸-wf wf₂ (arr-wf (fat Ξ₂ wf₂) (fat Ξ₂ wf₂)))

    scL : T (scTel? n (etaTelF Δ k f))
    scL = subst T (sym eq) tt
      where
      eq : scTel? n (etaTelF Δ k f) ≡ true
      eq rewrite T→≡ sc | T→≡ scf = refl
    lcL : T (lcTel? 1 (etaTelF Δ k f))
    lcL = subst T (sym eq) tt
      where
      eq : lcTel? 1 (etaTelF Δ k f) ≡ true
      eq rewrite T→≡ lc | T→≡ lcTel-suc′ | T→≡ (lcTm-suc f lcf) = refl

  private
    lcRes : T (lcTm? 0 (lamF Δ k f))
    lcRes = subst T (sym eq) tt
      where
      eq : lcTm? 0 (lamF Δ k f) ≡ true
      eq rewrite T→≡ lc | T→≡ lcTel-suc′ | T→≡ (lcTm-suc f lcf) | lc-bvPre 1 m tt = refl

    prefix₀ : Γ ⊢ctx
    prefix₀ = prefix-wf Γ (openTel n Δ) wf

  etaF-wf : Γ ⊢tm etaOn Δ k (etaTelF Δ k f) ∶ arr (arr ⋆ Lt Lt) (lamF Δ k f) f
  etaF-wf =
    let (scL , lcL , wfL) = etaTelF-wf in
    subst (Γ ⊢tm etaOn Δ k (etaTelF Δ k f) ∶_)
      (trans (cong (opTy 0 ⟨⟩) (etaF-res Δ k f lcf e ef)) (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt (∧T lcL′ lcL′)) (∧T lcRes lcf))))
      (bnd-wf scL lcL wfL
        (subst T (sym (etaF-side′ Δ k f lcf e ef lc sh pos km ks)) tt)
        (subst (Γ ⊢args ⟨⟩ ∶_) (sym (etaF-args Δ k f lcf e ef)) (⟨⟩-a prefix₀)))

  etaIF-wf : Γ ⊢tm etaIOn Δ k (etaTelF Δ k f) ∶ arr (arr ⋆ Lt Lt) f (lamF Δ k f)
  etaIF-wf =
    let (scL , lcL , wfL) = etaTelF-wf in
    subst (Γ ⊢tm etaIOn Δ k (etaTelF Δ k f) ∶_)
      (trans (cong (opTy 0 ⟨⟩) (etaIF-res Δ k f lcf e ef)) (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt (∧T lcL′ lcL′)) (∧T lcf lcRes))))
      (bnd-wf scL lcL wfL
        (subst T (sym (etaIF-side′ Δ k f lcf e ef lc sh pos km ks)) tt)
        (subst (Γ ⊢args ⟨⟩ ∶_) (sym (etaIF-args Δ k f lcf e ef)) (⟨⟩-a prefix₀)))

  ----------------------------------------------------------------------
  -- Λ(f ; π_X) : L → L.

  lamF-wf : Γ ⊢tm lamF Δ k f ∶ arr ⋆ Lt Lt
  lamF-wf =
    subst (Γ ⊢tm lamF Δ k f ∶_) (trans (cong (opTy 0 ⟨⟩) (lamF-res Δ k f lcf e ef nc)) (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt lcL′) lcL′)))
      (bnd-wf scL lcL wfL
        (subst T (sym (lamF-side′ Δ k f lcf e ef nc lc sh pos km ks)) tt)
        (subst (Γ ⊢args ⟨⟩ ∶_) (sym (lamF-args Δ k f lcf e ef nc)) (⟨⟩-a prefix₀)))
    where
    body′ : Tm
    body′ = comp f (arr ⋆ Lt Lt) vk h′

    h-wf : Γ₂ ⊢tm h′ ∶ arr ⋆ Lt vk
    h-wf = subst (Γ₂ ⊢tm h′ ∶_) eT (legX-wf {Γ₂} {Δ} {k} {fresh n m} (scΞ Ξ₂) lc (reo Ξ₂ wf₂)
      sh (subst (λ c → T (0 <ℕ c)) (sym nc) tt) pos km ks lk (R.open-args selfm Γ Δ Ξ₂ wf₂))
      where
      eT : opTy 0 (fresh n m) (cellTy pt 0 (bvar 0 k ∷ allXt Δ k ∷ [])) ≡ arr ⋆ Lt vk
      eT = trans (cong (opTy 0 (fresh n m)) (cell0 (bvar 0 k) (allXt Δ k)))
                 (cong₂ (arr ⋆) (opTm-lc 0 (fresh n m) Lt lcL′) (pickOr-fresh n m k (bvar 0 k) km))

    body-wf : Γ₂ ⊢tm body′ ∶ arr ⋆ Lt vk
    body-wf = TC.comp-wf sp (L-at Ξ₂ wf₂) (L-at Ξ₂ wf₂) (vk-at Ξ₂ wf₂) (fat Ξ₂ wf₂) h-wf

    eh : opTm 0 F2 (legXt Δ k (bvPre m)) ≡ h′
    eh = cong₂ (bnd (old (brep kLeg pt)) 0)
               (opTel-lc 1 (shSub 0 F2) (Δ ▸ tag ⋆ (bvar 0 k)) lcθ)
               (opSub-bvPre n (suc (suc m)) m (<-trans m (suc m) (suc (suc (suc m))) (<-self m)
                                                (<-trans (suc m) (suc (suc m)) (suc (suc (suc m))) (<-self (suc m)) (<-self (suc (suc m))))))

    E : (Γ₀ ▸ arr ⋆ (opTm 0 F0 (bvar 0 k)) (opTm 0 F0 (bvar 0 k))
            ▸ arr ⋆ (opTm 0 F1 Lt) (opTm 0 F1 Lt)
            ▸ arr (arr ⋆ (opTm 0 F2 Lt) (opTm 0 F2 (bvar 0 k)))
                  (comp (opTm 0 F2 f) (arr ⋆ (opTm 0 F2 Lt) (opTm 0 F2 Lt)) (opTm 0 F2 (bvar 0 k)) (opTm 0 F2 (legXt Δ k (bvPre m))))
                  (comp (opTm 0 F2 f) (arr ⋆ (opTm 0 F2 Lt) (opTm 0 F2 Lt)) (opTm 0 F2 (bvar 0 k)) (opTm 0 F2 (legXt Δ k (bvPre m)))))
        ≡ (Γ₂ ▸ arr (arr ⋆ Lt vk) body′ body′)
    E = cong₅ (λ a w₁ w₂ c bd → Γ₀ ▸ arr ⋆ a a ▸ arr ⋆ w₁ w₁ ▸ arr (arr ⋆ w₂ c) bd bd)
              (pickOr-fresh n m k (bvar 0 k) km)
              (opTm-lc 0 F1 Lt lcL′) (opTm-lc 0 F2 Lt lcL′)
              (pickOr-fresh n (suc (suc m)) k (bvar 0 k) (m<2 k km))
              (cong₅ (λ g l c h (_ : Tm) → comp g (arr ⋆ l l) c h)
                     (opTm-lc 0 F2 f lcf)
                     (opTm-lc 0 F2 Lt lcL′) (pickOr-fresh n (suc (suc m)) k (bvar 0 k) (m<2 k km)) eh
                     (refl {x = Lt}))

    wfL : (Γ ⧺ openTel n (lamTelF Δ k f)) ⊢ctx
    wfL = subst _⊢ctx (sym E) (▸-wf wf₂ (arr-wf body-wf body-wf))

    scL : T (scTel? n (lamTelF Δ k f))
    scL = subst T (sym eq) tt
      where
      eq : scTel? n (lamTelF Δ k f) ≡ true
      eq rewrite T→≡ sc | T→≡ scf | sc-bvPre n m = refl

    lcL : T (lcTel? 1 (lamTelF Δ k f))
    lcL = subst T (sym eq) tt
      where
      eq : lcTel? 1 (lamTelF Δ k f) ≡ true
      eq rewrite T→≡ lc | T→≡ lcTel-suc′ | T→≡ (lcTm-suc f lcf) | lc-bvPre 1 m tt = refl

------------------------------------------------------------------------
-- At f = π_gen (the leg at the generic model, BrepInitTPGen), for the
-- telescopes BrepInitTPGen covers.

module AtGen (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X)
         {Γ D : Ctx} (nΓ : T (R.nbCtx Γ)) (nD : T (R.nbCtx D)) (e : (D ==Ctx D) ≡ true)
         (sc : T (scTel? (len Γ) D)) (lc : T (lcTel? 1 D)) (wf : (Γ ⧺ openTel (len Γ) D) ⊢ctx)
         (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive D))
         (ents : ∀ i {A} → lookup D i ≡ just A → TG.Ent Γ D i) (nm : T (TG.noMarks D))
         {k : Nat} (km : T (k <ℕ len D)) (ks : T (k <ℕ sorts D)) (lk : lookup D k ≡ just ⋆)
         (eg : (πgen D k ==Tm πgen D k) ≡ true) where

  private
    n = len Γ
    module G Ξ₀ w = TG.At closed sp mren selfm cell0 {Γ} {D} nΓ nD e sc lc wf sh nc pos ents Ξ₀ w

    fat : ∀ Ξ → ((Γ ⧺ openTel n D) ⧺ Ξ) ⊢ctx → ((Γ ⧺ openTel n D) ⧺ Ξ) ⊢tm πgen D k ∶ arr ⋆ (allXt D k) (allXt D k)
    fat Ξ w = subst (λ C → C ⊢tm πgen D k ∶ arr ⋆ (allXt D k) (allXt D k)) (sym (R.⧺-assoc Γ (openTel n D) Ξ))
      (G.πgen-wf (openTel n D ⧺ Ξ) (subst _⊢ctx (R.⧺-assoc Γ (openTel n D) Ξ) w) nm km ks lk)

    scf : T (scTm? n (πgen D k))
    scf = tm-sc′ (G.πgen-wf ε (prefix-wf Γ (openTel n D) wf) nm km ks lk)

  -- e⁻'s first step  π_gen ⇒ Λ(π_gen ; π_X),  e's last  Λ(π_gen ; π_X) ⇒ π_gen,
  -- and the 1-cell Λ(π_gen ; π_X) : L → L between them (BrepInit's
  -- etaIAt πg, etaAt πg, lamMap gX).
  etaGen-wf : Γ ⊢tm BI.etaAt D k (BI.πg D k) ∶ arr (arr ⋆ (allXt D k) (allXt D k)) (BI.lamMap D k (BI.gX D k)) (BI.πg D k)
  etaGen-wf = etaF-wf closed sp mren selfm cell0 nΓ nD e eg sc lc wf sh nc pos km ks lk scf fat

  etaIGen-wf : Γ ⊢tm BI.etaIAt D k (BI.πg D k) ∶ arr (arr ⋆ (allXt D k) (allXt D k)) (BI.πg D k) (BI.lamMap D k (BI.gX D k))
  etaIGen-wf = etaIF-wf closed sp mren selfm cell0 nΓ nD e eg sc lc wf sh nc pos km ks lk scf fat

  lamGen-wf : Γ ⊢tm BI.lamMap D k (BI.gX D k) ∶ arr ⋆ (allXt D k) (allXt D k)
  lamGen-wf = lamF-wf closed sp mren selfm cell0 nΓ nD e eg sc lc wf sh nc pos km ks lk scf fat
