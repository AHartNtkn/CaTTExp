------------------------------------------------------------------------
-- S52(b4) step 2 (notes/brep-type-preservation.md): the binder rule of
-- type preservation, one lemma per INIT former, as typing derivations
-- of CaTTExp.Binder.TypingWith over BREP with BrepCoh (`cohSig`), for
-- any base, cone shape, coh side condition and mark judgment.
--
-- This file: μ ↦ ∀Δ.X_k (`allX`). The lemma is stated at the BREP
-- level: its hypotheses are facts about the translated telescope
-- (positivity, k a sort, the opened telescope well-formed). Deriving
-- them from INIT's premises (tr preserves positivity and context
-- formation) is the structural part of TP, not done here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTP
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.SyntaxLemmas K CF
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open CohConstruction K _==K_ ==K-sound top? shape
  using (parts; Parts; boundOK; shapeOK; tag)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts)

------------------------------------------------------------------------
-- Opening and lookup.

==ℕ-refl′ : ∀ n → (n ==ℕ n) ≡ true
==ℕ-refl′ zero    = refl
==ℕ-refl′ (suc n) = ==ℕ-refl′ n

==-+ : ∀ a k j → (a + k ==ℕ a + j) ≡ (k ==ℕ j)
==-+ zero    k j = refl
==-+ (suc a) k j = ==-+ a k j

pickOr-fresh : ∀ n m k t → T (k <ℕ m) → pickOr (fresh n m) k t ≡ var (n + k)
pickOr-fresh n zero    k t ()
pickOr-fresh n (suc m) k t p rewrite lenₛ-fresh n m with k ==ℕ m in e
... | true  rewrite ==ℕ-sound k m (subst T (sym e) tt) = refl
... | false = pickOr-fresh n m k t (<suc-≢ k m p e)

-- A sort entry of Δ (type ⋆) is a variable of type ⋆ once Δ is opened
-- after Γ.
lookup-open : ∀ Γ Δ k → T (k <ℕ len Δ) → lookup Δ k ≡ just ⋆ →
              lookup (Γ ⧺ openTel (len Γ) Δ) (len Γ + k) ≡ just ⋆
lookup-open Γ ε             k () _
lookup-open Γ (Δ ▸[ ms ] A) k p q
  rewrite len-⧺ Γ (openTel (len Γ) Δ) | len-openTel (len Γ) Δ | ==-+ (len Γ) k (len Δ)
  with k ==ℕ len Δ in e
... | true  with q
...   | refl = refl
lookup-open Γ (Δ ▸[ ms ] A) k p q | false = lookup-open Γ Δ k (<suc-≢ k (len Δ) p e) q

-- A prefix of a well-formed context is well-formed.
prefix-wf : ∀ Γ Ξ → (Γ ⧺ Ξ) ⊢ctx → Γ ⊢ctx
prefix-wf Γ ε             w            = w
prefix-wf Γ (Ξ ▸[ ms ] A) (▸-wf w _)   = prefix-wf Γ Ξ w

------------------------------------------------------------------------
-- μ ↦ ∀Δ.X_k: the term allX Δ k of CaTTExp.Binder.BrepInit (by
-- definition allTm pt (θtel Δ k), with BrepCoh's injection `old`).

allXt : Ctx → Nat → Tm
allXt Δ k = bnd (old (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) ⟨⟩

boundOK-pos : ∀ Δ → T (positive Δ) → T (boundOK Δ)
boundOK-pos ε             _ = tt
boundOK-pos (Δ ▸[ ms ] A) p = p

-- The side condition of ∀ at θtel Δ k.
allX-side : ∀ Δ k → T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
            T (bside (old (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)))
allX-side Δ k sh pos km ks
  rewrite ==ℕ-refl′ k = ∧T sh (∧T (boundOK-pos Δ pos) (∧T (∧T km tt) (∧T (∧T tt (∧T (∨-l (isSort-k ks)) tt)) tt)))
  where
  ∨-r : ∀ {a c} → T c → T (a ∨ c)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p
  ∨-l : ∀ {a c} → T a → T (a ∨ c)
  ∨-l {true} _ = tt
  isSort-k : T (k <ℕ sorts Δ) → T (is-just (if k <ℕ sorts Δ then just k else nothing))
  isSort-k p with k <ℕ sorts Δ
  ... | true = tt

-- ∀'s result type is ⋆.
allX-res : ∀ Δ k → opTy 0 ⟨⟩ (bres (old (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k))) ≡ ⋆
allX-res Δ k rewrite ==ℕ-refl′ k = refl

-- ∀ takes no arguments.
allX-args : ∀ Δ k → bargs (old (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) ≡ ε
allX-args Δ k rewrite ==ℕ-refl′ k = refl

-- The binder rule at μ: ∀Δ.X_k is an object.
allX-wf : ∀ {Γ Δ k} →
          T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
          (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
          T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
          lookup Δ k ≡ just ⋆ →
          Γ ⊢tm allXt Δ k ∶ ⋆
allX-wf {Γ} {Δ} {k} sc lc wf sh pos km ks lk =
  subst (Γ ⊢tm allXt Δ k ∶_) (allX-res Δ k) (bnd-wf {b = old (brep kAll pt)} {y = 0} {ts = ⟨⟩}
    (∧T sc tt) (∧T lc tt) wfθ (allX-side Δ k sh pos km ks) (subst (Γ ⊢args ⟨⟩ ∶_) (sym (allX-args Δ k)) (⟨⟩-a (prefix-wf Γ (openTel (len Γ) Δ) wf))))
  where
  v : Tm
  v = var (len Γ + k)
  open-v : opTm 0 (fresh (len Γ) (len Δ)) (bvar 0 k) ≡ v
  open-v = pickOr-fresh (len Γ) (len Δ) k (bvar 0 k) km
  v-wf : (Γ ⧺ openTel (len Γ) Δ) ⊢tm v ∶ ⋆
  v-wf = var-wf wf (lookup-open Γ Δ k km lk)
  wfθ : (Γ ⧺ openTel (len Γ) (Δ ▸ arr ⋆ (bvar 0 k) (bvar 0 k))) ⊢ctx
  wfθ rewrite open-v = ▸-wf wf (arr-wf v-wf v-wf)

------------------------------------------------------------------------
-- rec ↦ π_σ: the leg legX Δ k σ of CaTTExp.Binder.BrepInit (by
-- definition legTm pt (θtel Δ k) 0 σ). Its type is the cone shape's
-- cell 0 at (X_k, ∀Δ.X_k), instantiated at σ; for coneShape that is
-- ∀Δ.X_k → σ_k.

legXt : Ctx → Nat → Sub → Tm
legXt Δ k σ = bnd (old (brep kLeg pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) σ

open CohConstruction K _==K_ ==K-sound top? shape using (ncells; cellTy)

legX-side : ∀ Δ k → T (shapeOK pt) → T (0 <ℕ ncells pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
            T (bside (old (brep kLeg pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)))
legX-side Δ k sh nc pos km ks
  rewrite ==ℕ-refl′ k = ∧T sh (∧T (boundOK-pos Δ pos) (∧T (∧T km tt) (∧T (∧T tt (∧T (∨-l (isSort-k ks)) tt)) nc)))
  where
  ∨-l : ∀ {a c} → T a → T (a ∨ c)
  ∨-l {true} _ = tt
  isSort-k : T (k <ℕ sorts Δ) → T (is-just (if k <ℕ sorts Δ then just k else nothing))
  isSort-k p with k <ℕ sorts Δ
  ... | true = tt

legX-args : ∀ Δ k → bargs (old (brep kLeg pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) ≡ Δ
legX-args Δ k rewrite ==ℕ-refl′ k = refl

legX-res : ∀ Δ k → bres (old (brep kLeg pt)) 0 (Δ ▸ tag ⋆ (bvar 0 k)) ≡ cellTy pt 0 (bvar 0 k ∷ allXt Δ k ∷ [])
legX-res Δ k rewrite ==ℕ-refl′ k = refl

-- The binder rule at rec: the leg at a model σ of Δ.
legX-wf : ∀ {Γ Δ k σ} →
          T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
          (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
          T (shapeOK pt) → T (0 <ℕ ncells pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
          lookup Δ k ≡ just ⋆ →
          Γ ⊢args σ ∶ Δ →
          Γ ⊢tm legXt Δ k σ ∶ opTy 0 σ (cellTy pt 0 (bvar 0 k ∷ allXt Δ k ∷ []))
legX-wf {Γ} {Δ} {k} {σ} sc lc wf sh nc pos km ks lk as =
  subst (Γ ⊢tm legXt Δ k σ ∶_) (cong (opTy 0 σ) (legX-res Δ k)) (bnd-wf
    (∧T sc tt) (∧T lc tt) wfθ (legX-side Δ k sh nc pos km ks)
    (subst (Γ ⊢args σ ∶_) (sym (legX-args Δ k)) as))
  where
  v : Tm
  v = var (len Γ + k)
  open-v : opTm 0 (fresh (len Γ) (len Δ)) (bvar 0 k) ≡ v
  open-v = pickOr-fresh (len Γ) (len Δ) k (bvar 0 k) km
  v-wf : (Γ ⧺ openTel (len Γ) Δ) ⊢tm v ∶ ⋆
  v-wf = var-wf wf (lookup-open Γ Δ k km lk)
  wfθ : (Γ ⧺ openTel (len Γ) (Δ ▸ arr ⋆ (bvar 0 k) (bvar 0 k))) ⊢ctx
  wfθ rewrite open-v = ▸-wf wf (arr-wf v-wf v-wf)

------------------------------------------------------------------------
-- allXt and legXt are BrepInit's allX and legX (BrepInit at BrepCoh's
-- syntax, injection `old`; its remaining parameters do not matter).

module AtBrepInit
  (triBF : Ctx → Sub → Tm) (lawEtaLF : Ctx → Tm)
  (triFF : Ctx → Sub → Tm) (lawBetaLF : Ctx → Sub → Tm) where
  import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
    triBF lawEtaLF triFF lawBetaLF as BI

  allX≡ : ∀ Δ k → BI.allX Δ k ≡ allXt Δ k
  allX≡ Δ k = refl

  legX≡ : ∀ Δ k σ → BI.legX Δ k σ ≡ legXt Δ k σ
  legX≡ Δ k σ = refl
