------------------------------------------------------------------------
-- S52(b4) step 2: η at an operation from a sort, y : X_j → X_k, in
-- BREP + BrepCoh (any base, cone shape, side condition and mark
-- judgment, under the hypotheses of `lamOpS-wf`). BrepInit translates
-- INIT's η_y to Λ(π_j ; y) : ∀Δ.X_j → ∀Δ.X_k, whose telescope is
--
--   θtel k ▸ tag ⋆ W ▸ tag (W → X_k) (π_j ; y),   W = ∀Δ.X_j,
--
-- so W and the leg π_j = legX j (bvPre m) are binder terms typed inside
-- Λ's own opened telescope. Their opened-telescope premises re-open Δ
-- after that extension; this uses the binder-free renaming of
-- CaTTExp.Binder.BrepInitTPRen (Γ and Δ binder-free) instead of
-- BinderLaws for BrepCoh (S52(b1′)). The body π_j ; y is the whisker
-- coherence typed in CaTTExp.Binder.BrepInitTPLw.
--
--   lamS-side, lamS-args, lamS-res: Λ's side condition, no arguments,
--     result W → ∀Δ.X_k;
--   lamOpS-wf: the typing derivation;
--   AtBrepInitLamS.lamOpS≡: lamOpS is BrepInit's lamOp at such y.
--
-- Checked at ℕ's s : X → X in CaTTExp.Binder.BrepInitTPExamples (ηs,
-- lamOp-s), with every hypothesis discharged for that base.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.BrepInitTPLam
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
open CohConstruction K _==K_ ==K-sound top? shape
  using (parts; Parts; boundOK; shapeOK; tag; ncells; cellTy; bbTy; bbTm; bbTel; bbSub)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; srt; entryTy; bvPre; mTy; mTm; mTel; mSub)
import CaTTExp.Binder.Cyl (cohSig b shape) K₁ as Cy

-- η at an operation y : X_j → X_k (a sort source): the telescope of
-- BrepInit's lamOp, θtel k ▸ W ▸ (body : W → X_k) with W = ∀Δ.X_j and
-- body = π_j ; y.
lamBodyS : Ctx → Nat → Nat → Nat → Tm
lamBodyS Δ y k j = Cy.lwT 0 0 (legXt Δ j (bvPre (len Δ))) (allXt Δ j) (bvar 0 y) (arr ⋆ (bvar 0 j) (bvar 0 k))

lamTelS : Ctx → Nat → Nat → Nat → Ctx
lamTelS Δ y k j =
  Δ ▸ tag ⋆ (bvar 0 k) ▸ tag ⋆ (allXt Δ j) ▸ tag (arr ⋆ (allXt Δ j) (bvar 0 k)) (lamBodyS Δ y k j)

lamOpS : Ctx → Nat → Nat → Nat → Tm
lamOpS Δ y k j = bnd (old (brep kLam pt)) 0 (lamTelS Δ y k j) ⟨⟩

bvPre-≈ : ∀ m → (bvPre m ==Sub bvPre m) ≡ true
bvPre-≈ zero    = refl
bvPre-≈ (suc m) rewrite bvPre-≈ m | ==ℕ-refl′ m = refl

allX-≈ : ∀ Δ j → (Δ ==Ctx Δ) ≡ true → (allXt Δ j ==Tm allXt Δ j) ≡ true
allX-≈ Δ j e rewrite e | ==ℕ-refl′ j = refl

body-≈ : ∀ Δ y k j → (Δ ==Ctx Δ) ≡ true → (lamBodyS Δ y k j ==Tm lamBodyS Δ y k j) ≡ true
body-≈ Δ y k j e rewrite e | ==ℕ-refl′ j | ==ℕ-refl′ k | ==ℕ-refl′ y | bvPre-≈ (len Δ) = refl

-- Locally closed syntax at depth d has no bound variable of depth d.
private
  <-≢ : ∀ e d → T (e <ℕ d) → (e ==ℕ d) ≡ false
  <-≢ zero    (suc d) _ = refl
  <-≢ (suc e) (suc d) p = <-≢ e d p

mutual
  lc-bbTy : ∀ d m A → T (lcTy? d A) → bbTy d m A ≡ true
  lc-bbTy d m ⋆ _ = refl
  lc-bbTy d m (arr A t u) p =
    let (a , q) = T∧ {lcTy? d A} p ; (c , e) = T∧ {lcTm? d t} q in
    trans (cong₂ _∧_ (lc-bbTy d m A a) (cong₂ _∧_ (lc-bbTm d m t c) (lc-bbTm d m u e))) refl

  lc-bbTm : ∀ d m t → T (lcTm? d t) → bbTm d m t ≡ true
  lc-bbTm d m (var _) _ = refl
  lc-bbTm d m (bvar e j) p rewrite <-≢ e d p = refl
  lc-bbTm d m (coh _ _ σ) p = lc-bbSub d m σ p
  lc-bbTm d m (cst _) _ = refl
  lc-bbTm d m (bnd _ _ Δ σ) p =
    let (a , c) = T∧ {lcTel? (suc d) Δ} p in cong₂ _∧_ (lc-bbTel (suc d) m Δ a) (lc-bbSub d m σ c)

  lc-bbTel : ∀ d m Δ → T (lcTel? d Δ) → bbTel d m Δ ≡ true
  lc-bbTel d m ε _ = refl
  lc-bbTel d m (Δ ▸[ _ ] A) p =
    let (a , c) = T∧ {lcTel? d Δ} p in cong₂ _∧_ (lc-bbTel d m Δ a) (lc-bbTy d m A c)

  lc-bbSub : ∀ d m σ → T (lcSub? d σ) → bbSub d m σ ≡ true
  lc-bbSub d m ⟨⟩ _ = refl
  lc-bbSub d m (σ ,ₛ t) p =
    let (a , c) = T∧ {lcSub? d σ} p in cong₂ _∧_ (lc-bbSub d m σ a) (lc-bbTm d m t c)

mutual
  lc-mTy : ∀ d A → T (lcTy? d A) → mTy d A ≡ false
  lc-mTy d ⋆ _ = refl
  lc-mTy d (arr A t u) p =
    let (a , q) = T∧ {lcTy? d A} p ; (c , e) = T∧ {lcTm? d t} q in
    cong₂ _∨_ (lc-mTy d A a) (cong₂ _∨_ (lc-mTm d t c) (lc-mTm d u e))

  lc-mTm : ∀ d t → T (lcTm? d t) → mTm d t ≡ false
  lc-mTm d (var _) _ = refl
  lc-mTm d (bvar e j) p = <-≢ e d p
  lc-mTm d (coh _ _ σ) p = lc-mSub d σ p
  lc-mTm d (cst _) _ = refl
  lc-mTm d (bnd _ _ Δ σ) p =
    let (a , c) = T∧ {lcTel? (suc d) Δ} p in cong₂ _∨_ (lc-mTel (suc d) Δ a) (lc-mSub d σ c)

  lc-mTel : ∀ d Δ → T (lcTel? d Δ) → mTel d Δ ≡ false
  lc-mTel d ε _ = refl
  lc-mTel d (Δ ▸[ _ ] A) p =
    let (a , c) = T∧ {lcTel? d Δ} p in cong₂ _∨_ (lc-mTel d Δ a) (lc-mTy d A c)

  lc-mSub : ∀ d σ → T (lcSub? d σ) → mSub d σ ≡ false
  lc-mSub d ⟨⟩ _ = refl
  lc-mSub d (σ ,ₛ t) p =
    let (a , c) = T∧ {lcSub? d σ} p in cong₂ _∨_ (lc-mSub d σ a) (lc-mTm d t c)

-- The arguments bvar 0 0, …, bvar 0 (l-1) are entries below m.
bbPre : ∀ m l → T (l <ℕ suc m) → bbSub 0 m (bvPre l) ≡ true
bbPre m zero    _ = refl
bbPre m (suc l) p rewrite bbPre m l (<-trans l (suc l) (suc m) (<-self l) p) | T→≡ {l <ℕ m} p = refl

lamS-side′ : ∀ Δ y k j → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) →
       T (k <ℕ len Δ) → T (j <ℕ len Δ) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
       bside (old (brep kLam pt)) 0 (lamTelS Δ y k j) ≡ true
lamS-side′ Δ y k j nc e lc sh pos km jm ym ks
  rewrite nc | e | ==ℕ-refl′ k | ==ℕ-refl′ j | ==ℕ-refl′ y | bvPre-≈ (len Δ)
        | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ jm | T→≡ ym | T→≡ ks
        | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | bbPre (len Δ) (len Δ) (<-self (len Δ)) | e | ==ℕ-refl′ j | ==ℕ-refl′ k = refl

lamS-side : ∀ Δ y k j → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true → T (lcTel? 1 Δ) → T (shapeOK pt) → T (positive Δ) →
            T (k <ℕ len Δ) → T (j <ℕ len Δ) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) →
            T (bside (old (brep kLam pt)) 0 (lamTelS Δ y k j))
lamS-side Δ y k j nc e lc sh pos km jm ym ks =
  subst T (sym (lamS-side′ Δ y k j nc e lc sh pos km jm ym ks)) tt

lamS-args : ∀ Δ y k j → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true →
            bargs (old (brep kLam pt)) 0 (lamTelS Δ y k j) ≡ ε
lamS-args Δ y k j nc e
  rewrite nc | e | ==ℕ-refl′ k | ==ℕ-refl′ j | ==ℕ-refl′ y | bvPre-≈ (len Δ) = refl

lamS-res : ∀ Δ y k j → ncells pt ≡ 1 → (Δ ==Ctx Δ) ≡ true →
           bres (old (brep kLam pt)) 0 (lamTelS Δ y k j) ≡ arr ⋆ (allXt Δ j) (allXt Δ k)
lamS-res Δ y k j nc e
  rewrite nc | e | ==ℕ-refl′ k | ==ℕ-refl′ j | ==ℕ-refl′ y | bvPre-≈ (len Δ) = refl

------------------------------------------------------------------------
-- Opening the telescope.

open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
import CaTTExp.Binder.BrepInitTPLw (cohSig b shape) side mark K₁ as Lw
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)

cong₅ : ∀ {A B C D E F : Set} (f : A → B → C → D → E → F) {a a′ b′ b″ c c′ d d′ e e′} →
        a ≡ a′ → b′ ≡ b″ → c ≡ c′ → d ≡ d′ → e ≡ e′ → f a b′ c d e ≡ f a′ b″ c′ d′ e′
cong₅ f refl refl refl refl refl = refl

opSub-bvPre : ∀ n M l → T (l <ℕ suc M) → opSub 0 (fresh n M) (bvPre l) ≡ fresh n l
opSub-bvPre n M zero    _ = refl
opSub-bvPre n M (suc l) p =
  cong₂ _,ₛ_ (opSub-bvPre n M l (<-trans l (suc l) (suc M) (<-self l) p))
             (pickOr-fresh n M l (bvar 0 l) p)

sct-up : ∀ Γ Ξ Δ → T (scTel? (len Γ) Δ) → T (scTel? (len (Γ ⧺ Ξ)) Δ)
sct-up Γ ε             Δ p = p
sct-up Γ (Ξ ▸[ _ ] _) Δ p = scTel-suc Δ (sct-up Γ Ξ Δ p)

mutual
  sc-bvPre : ∀ n l → scSub? n (bvPre l) ≡ true
  sc-bvPre n zero    = refl
  sc-bvPre n (suc l) rewrite sc-bvPre n l = refl

lc-bvPre : ∀ d l → T (0 <ℕ d) → lcSub? d (bvPre l) ≡ true
lc-bvPre d zero    _ = refl
lc-bvPre (suc d) (suc l) p rewrite lc-bvPre (suc d) l p = refl

------------------------------------------------------------------------
-- The binder rule at η, sort source: Λ(π_j ; y) : ∀Δ.X_j → ∀Δ.X_k.
-- Hypotheses beyond lamOpC-wf's: Γ and Δ binder-free (for the
-- re-opening of Δ inside Λ's own telescope, CaTTExp.Binder.
-- BrepInitTPRen), Δ ==Ctx Δ (reflexivity of the syntactic equality at
-- Δ, which the side condition runs on the tags; it holds whenever the
-- constants' equality is reflexive), the cone shape's cell 0 is
-- L → X (as at coneShape, BrepInitTPCone.cell0), the side condition
-- accepts pure CaTT's (for the whisker coherence), and the two mark
-- hypotheses (both hold for varMark: BrepInitTPRen.varMark-ren,
-- varMark-self).

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X) where

  -- Δ re-opened after any extension of Γ ⧺ open Δ is well formed (for
  -- binder-free Γ, Δ this is BrepInitTPRen.reopen; `reo-nb`).
  Reo : Ctx → Ctx → Set
  Reo Γ Δ = ∀ Ξ → ((Γ ⧺ openTel (len Γ) Δ) ⧺ Ξ) ⊢ctx →
            (((Γ ⧺ openTel (len Γ) Δ) ⧺ Ξ) ⧺ openTel (len ((Γ ⧺ openTel (len Γ) Δ) ⧺ Ξ)) Δ) ⊢ctx

  reo-nb : ∀ {Γ Δ} → T (R.nbCtx Γ) → T (R.nbCtx Δ) → T (scTel? (len Γ) Δ) → (Γ ⧺ openTel (len Γ) Δ) ⊢ctx → Reo Γ Δ
  reo-nb {Γ} {Δ} nΓ nΔ sc wf Ξ w =
    subst (λ G → (G ⧺ openTel (len G) Δ) ⊢ctx) (sym (R.⧺-assoc Γ (openTel (len Γ) Δ) Ξ))
      (R.reopen closed mren Γ (openTel (len Γ) Δ ⧺ Ξ) Δ nΓ nΔ sc wf (subst _⊢ctx (R.⧺-assoc Γ (openTel (len Γ) Δ) Ξ) w))

  -- The opened telescope of Λ (and of β) at a sort source is well
  -- formed; with its scoping and local closure, the first three
  -- premises of the binder rule.
  lamTelS-wf : ∀ {Γ Δ y k j} →
              T (R.nbCtx Γ) → T (R.nbCtx Δ) → (Δ ==Ctx Δ) ≡ true →
              T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
              (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
              T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
              T (k <ℕ y) → T (j <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) → T (j <ℕ sorts Δ) →
              lookup Δ k ≡ just ⋆ → lookup Δ j ≡ just ⋆ →
              lookup Δ y ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
              T (scTel? (len Γ) (lamTelS Δ y k j)) × T (lcTel? 1 (lamTelS Δ y k j)) ×
              (Γ ⧺ openTel (len Γ) (lamTelS Δ y k j)) ⊢ctx

  -- The same for any Γ, given the re-opening (as inside a telescope).
  lamTelS-wfO : ∀ {Γ Δ y k j} →
              Reo Γ Δ → (Δ ==Ctx Δ) ≡ true →
              T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
              (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
              T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
              T (k <ℕ y) → T (j <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) → T (j <ℕ sorts Δ) →
              lookup Δ k ≡ just ⋆ → lookup Δ j ≡ just ⋆ →
              lookup Δ y ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
              T (scTel? (len Γ) (lamTelS Δ y k j)) × T (lcTel? 1 (lamTelS Δ y k j)) ×
              (Γ ⧺ openTel (len Γ) (lamTelS Δ y k j)) ⊢ctx
  lamTelS-wfO {Γ} {Δ} {y} {k} {j} ro e sc lc wf sh nc pos ky jy ym ks js lk lj ly = scL , lcL , wfL
    where
    n = len Γ
    m = len Δ
    km : T (k <ℕ m)
    km = <-trans k y m ky ym
    jm : T (j <ℕ m)
    jm = <-trans j y m jy ym
    Γ₀ = Γ ⧺ openTel n Δ
    vk vj vy W h′ body′ : Tm
    vk = var (n + k)
    vj = var (n + j)
    vy = var (n + y)
    W  = allXt Δ j
    h′ = legXt Δ j (fresh n m)
    body′ = Cy.lwT 0 0 h′ W vy (arr ⋆ vj vk)
    Γ₁ = Γ₀ ▸ arr ⋆ vk vk
    Γ₂ = Γ₁ ▸ arr ⋆ W W

    lcθ : T (lcTel? 1 (Δ ▸ tag ⋆ (bvar 0 j)))
    lcθ = ∧T lc tt
    lcW : T (lcTm? 0 W)
    lcW = ∧T lcθ tt

    -- Variables of Γ₀ keep their types in any extension.
    lookup-ext : ∀ Ξ i → T (i <ℕ m) → lookup (Γ₀ ⧺ Ξ) (n + i) ≡ lookup Γ₀ (n + i)
    lookup-ext Ξ i p = R.lookup-preB closed mren Γ₀ Ξ (n + i)
      (subst (λ z → T ((n + i) <ℕ z)) (sym (trans (len-⧺ Γ (openTel n Δ)) (cong (n +_) (len-openTel n Δ))))
             (<-plus n i m p))
      where
      <-plus : ∀ a i m → T (i <ℕ m) → T ((a + i) <ℕ (a + m))
      <-plus zero    i m p = p
      <-plus (suc a) i m p = <-plus a i m p

    sortv : ∀ Ξ i → T (i <ℕ m) → lookup Δ i ≡ just ⋆ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ₀ ⧺ Ξ) ⊢tm var (n + i) ∶ ⋆
    sortv Ξ i p l w = var-wf w (trans (lookup-ext Ξ i p) (lookup-open Γ Δ i p l))

    W-at : ∀ Ξ → (Γ₀ ⧺ Ξ) ⊢ctx → (Γ₀ ⧺ Ξ) ⊢tm W ∶ ⋆
    W-at Ξ w = allX-wf {Γ₀ ⧺ Ξ} {Δ} {j}
      (subst (λ G → T (scTel? (len G) Δ)) (sym (R.⧺-assoc Γ (openTel n Δ) Ξ)) (sct-up Γ (openTel n Δ ⧺ Ξ) Δ sc))
      lc
      (ro Ξ w)
      sh pos jm js lj

    wf₁ : Γ₁ ⊢ctx
    wf₁ = ▸-wf wf (arr-wf (sortv ε k km lk wf) (sortv ε k km lk wf))
    wf₂ : Γ₂ ⊢ctx
    wf₂ = ▸-wf wf₁ (arr-wf (W-at (ε ▸ arr ⋆ vk vk) wf₁) (W-at (ε ▸ arr ⋆ vk vk) wf₁))

    Ξ₂ : Ctx
    Ξ₂ = ε ▸ arr ⋆ vk vk ▸ arr ⋆ W W

    h-wf : Γ₂ ⊢tm h′ ∶ arr ⋆ W vj
    h-wf = subst (Γ₂ ⊢tm h′ ∶_) eT (legX-wf {Γ₂} {Δ} {j} {fresh n m}
      (subst (λ G → T (scTel? (len G) Δ)) (sym (R.⧺-assoc Γ (openTel n Δ) Ξ₂)) (sct-up Γ (openTel n Δ ⧺ Ξ₂) Δ sc))
      lc
      (ro Ξ₂ wf₂)
      sh (subst (λ c → T (0 <ℕ c)) (sym nc) tt) pos jm js lj
      (R.open-args selfm Γ Δ Ξ₂ wf₂))
      where
      eT : opTy 0 (fresh n m) (cellTy pt 0 (bvar 0 j ∷ allXt Δ j ∷ [])) ≡ arr ⋆ W vj
      eT = trans (cong (opTy 0 (fresh n m)) (cell0 (bvar 0 j) (allXt Δ j)))
                 (cong₂ (arr ⋆) (opTm-lc 0 (fresh n m) W lcW) (pickOr-fresh n m j (bvar 0 j) jm))

    lookup₂ : ∀ i A → T (i <ℕ m) → lookup Δ i ≡ just A → lookup Γ₂ (n + i) ≡ just (opTy 0 (fresh n i) A)
    lookup₂ i A p l = trans (lookup-ext Ξ₂ i p) (lookup-open′ Γ Δ i A p l)

    vy-wf : Γ₂ ⊢tm vy ∶ arr ⋆ vj vk
    vy-wf = var-wf wf₂ (trans (lookup₂ y _ ym ly)
              (cong just (cong₂ (arr ⋆) (pickOr-fresh n y j (bvar 0 j) jy) (pickOr-fresh n y k (bvar 0 k) ky))))

    body-wf : Γ₂ ⊢tm body′ ∶ arr ⋆ W vk
    body-wf = Lw.lw0-wf sp (W-at Ξ₂ wf₂) (sortv Ξ₂ j jm lj wf₂) (sortv Ξ₂ k km lk wf₂) h-wf vy-wf

    -- Λ's telescope opened after Γ is Γ₂ ▸ tag (W → X_k) body′.
    F0 F1 F2 : Sub
    F0 = fresh n m
    F1 = fresh n (suc m)
    F2 = fresh n (suc (suc m))
    m<1 : T (m <ℕ suc m)
    m<1 = <-self m
    m<2 : ∀ i → T (i <ℕ m) → T (i <ℕ suc (suc m))
    m<2 i p = <-trans i m (suc (suc m)) p (<-trans m (suc m) (suc (suc m)) (<-self m) (<-self (suc m)))
    m<1′ : ∀ i → T (i <ℕ m) → T (i <ℕ suc m)
    m<1′ i p = <-trans i m (suc m) p (<-self m)

    eh : opTm 0 F2 (legXt Δ j (bvPre m)) ≡ h′
    eh = cong₂ (bnd (old (brep kLeg pt)) 0)
               (opTel-lc 1 (shSub 0 F2) (Δ ▸ tag ⋆ (bvar 0 j)) lcθ)
               (opSub-bvPre n (suc (suc m)) m (<-trans m (suc m) (suc (suc (suc m))) (<-self m)
                                                (<-trans (suc m) (suc (suc m)) (suc (suc (suc m))) (<-self (suc m)) (<-self (suc (suc m))))))

    eB : Cy.lwT 0 0 (opTm 0 F2 (legXt Δ j (bvPre m))) (opTm 0 F2 W) (opTm 0 F2 (bvar 0 y))
                     (arr ⋆ (opTm 0 F2 (bvar 0 j)) (opTm 0 F2 (bvar 0 k)))
         ≡ body′
    eB = cong₅ (λ h w c a b′ → Cy.lwT 0 0 h w c (arr ⋆ a b′))
               eh (opTm-lc 0 F2 W lcW)
               (pickOr-fresh n (suc (suc m)) y (bvar 0 y) (m<2 y ym))
               (pickOr-fresh n (suc (suc m)) j (bvar 0 j) (m<2 j jm))
               (pickOr-fresh n (suc (suc m)) k (bvar 0 k) (m<2 k km))

    E : (Γ₀ ▸ arr ⋆ (opTm 0 F0 (bvar 0 k)) (opTm 0 F0 (bvar 0 k))
            ▸ arr ⋆ (opTm 0 F1 W) (opTm 0 F1 W)
            ▸ arr (arr ⋆ (opTm 0 F2 W) (opTm 0 F2 (bvar 0 k)))
                  (Cy.lwT 0 0 (opTm 0 F2 (legXt Δ j (bvPre m))) (opTm 0 F2 W) (opTm 0 F2 (bvar 0 y))
                     (arr ⋆ (opTm 0 F2 (bvar 0 j)) (opTm 0 F2 (bvar 0 k))))
                  (Cy.lwT 0 0 (opTm 0 F2 (legXt Δ j (bvPre m))) (opTm 0 F2 W) (opTm 0 F2 (bvar 0 y))
                     (arr ⋆ (opTm 0 F2 (bvar 0 j)) (opTm 0 F2 (bvar 0 k)))))
        ≡ (Γ₂ ▸ arr (arr ⋆ W vk) body′ body′)
    E = cong₅ (λ a w₁ w₂ c bd → Γ₀ ▸ arr ⋆ a a ▸ arr ⋆ w₁ w₁ ▸ arr (arr ⋆ w₂ c) bd bd)
              (pickOr-fresh n m k (bvar 0 k) km)
              (opTm-lc 0 F1 W lcW) (opTm-lc 0 F2 W lcW)
              (pickOr-fresh n (suc (suc m)) k (bvar 0 k) (m<2 k km))
              eB

    wfL : (Γ ⧺ openTel n (lamTelS Δ y k j)) ⊢ctx
    wfL = subst _⊢ctx (sym E) (▸-wf wf₂ (arr-wf body-wf body-wf))

    scL : T (scTel? n (lamTelS Δ y k j))
    scL = subst T (sym eq) tt
      where
      eq : scTel? n (lamTelS Δ y k j) ≡ true
      eq rewrite T→≡ sc | sc-bvPre n m = refl

    lcL : T (lcTel? 1 (lamTelS Δ y k j))
    lcL = subst T (sym eq) tt
      where
      eq : lcTel? 1 (lamTelS Δ y k j) ≡ true
      eq rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl

  lamTelS-wf {Γ} {Δ} nΓ nΔ e sc lc wf = lamTelS-wfO (reo-nb {Γ} {Δ} nΓ nΔ sc wf) e sc lc wf

  lamOpS-wf : ∀ {Γ Δ y k j} →
              T (R.nbCtx Γ) → T (R.nbCtx Δ) → (Δ ==Ctx Δ) ≡ true →
              T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
              (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
              T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
              T (k <ℕ y) → T (j <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) → T (j <ℕ sorts Δ) →
              lookup Δ k ≡ just ⋆ → lookup Δ j ≡ just ⋆ →
              lookup Δ y ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
              Γ ⊢tm lamOpS Δ y k j ∶ opTy 0 ⟨⟩ (arr ⋆ (allXt Δ j) (allXt Δ k))

  lamOpS-wfO : ∀ {Γ Δ y k j} →
              Reo Γ Δ → (Δ ==Ctx Δ) ≡ true →
              T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
              (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
              T (shapeOK pt) → ncells pt ≡ 1 → T (positive Δ) →
              T (k <ℕ y) → T (j <ℕ y) → T (y <ℕ len Δ) → T (k <ℕ sorts Δ) → T (j <ℕ sorts Δ) →
              lookup Δ k ≡ just ⋆ → lookup Δ j ≡ just ⋆ →
              lookup Δ y ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
              Γ ⊢tm lamOpS Δ y k j ∶ opTy 0 ⟨⟩ (arr ⋆ (allXt Δ j) (allXt Δ k))
  lamOpS-wfO {Γ} {Δ} {y} {k} {j} ro e sc lc wf sh nc pos ky jy ym ks js lk lj ly =
    let (scL , lcL , wfL) = lamTelS-wfO ro e sc lc wf sh nc pos ky jy ym ks js lk lj ly in
    subst (Γ ⊢tm lamOpS Δ y k j ∶_) (cong (opTy 0 ⟨⟩) (lamS-res Δ y k j nc e))
      (bnd-wf scL lcL wfL
        (lamS-side Δ y k j nc e lc sh pos (<-trans k y (len Δ) ky ym) (<-trans j y (len Δ) jy ym) ym ks)
        (subst (Γ ⊢args ⟨⟩ ∶_) (sym (lamS-args Δ y k j nc e)) (⟨⟩-a (prefix-wf Γ (openTel (len Γ) Δ) wf))))

  lamOpS-wf {Γ} {Δ} nΓ nΔ e sc lc wf = lamOpS-wfO (reo-nb {Γ} {Δ} nΓ nΔ sc wf) e sc lc wf

------------------------------------------------------------------------
-- lamOpS is BrepInit's lamOp at an operation from a sort.

module AtBrepInitLamS
  (triBF : Ctx → Sub → Tm) (lawEtaLF : Ctx → Tm)
  (triFF : Ctx → Sub → Tm) (lawBetaLF : Ctx → Sub → Tm) where
  import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
    triBF lawEtaLF triFF lawBetaLF as BI

  lamOpS≡ : ∀ Δ y k j → BI.opShape Δ y ≡ just (k , bvar 0 j) → srt (sorts Δ) (bvar 0 j) ≡ just j →
            entryTy Δ y ≡ arr ⋆ (bvar 0 j) (bvar 0 k) →
            BI.lamOp Δ y ≡ lamOpS Δ y k j
  lamOpS≡ Δ y k j e₁ e₂ e₃ rewrite e₁ | e₂ | e₃ = refl

