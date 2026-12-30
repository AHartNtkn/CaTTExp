------------------------------------------------------------------------
-- S52(b4): type preservation on the binder-free fragment
-- (notes/archive/brep-type-preservation.md, proof plan step 1). For INIT over
-- a base β (`initSig β`, plain CaTT side condition, marks by rule MARK)
-- and BREP with BrepCoh over the base with the translated constant
-- types (`cohSig (cbase) shape`): a derivation of a context, type, term
-- or substitution with no binder occurrence anywhere (the term, its
-- ambient context, and a substitution's target context) translates to a
-- derivation of its translation. In particular tr preserves context
-- formation for binder-free contexts, which BrepInitTP's lemmas assume
-- of the opened telescope.
--
-- Hypothesis on β: every constant's type is binder-free.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; initSig)
open import CaTTExp.Binder.Brep using (BF; brep; kAll; pt)
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPBF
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
open import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF using (module Translation)
open Translation uY using (trTy; trTm; trCtx; trSub)
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY
  using (bfTy; bfTm; bfCtx; bfSub; len-tr; lookup-tr; marksAt-tr; dim-tr; mapM)

-- The BREP base: β's constants with their translated types.
cbase : CBase
cbase = record
  { K = K ; _==K_ = _==K_ ; ==K-sound = ==K-sound
  ; ty = λ k → trTy (ty k) ; Valid = Valid ; valid? = valid? ; top? = top? }

𝕊I 𝕊B : Signature
𝕊I = initSig β
𝕊B = cohSig cbase shape

import CaTTExp.Binder.Typing 𝕊I as TI
import CaTTExp.Binder.Typing 𝕊B as TB
import CaTTExp.Binder.Pasting 𝕊I as PI
import CaTTExp.Binder.Pasting 𝕊B as PB

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p

------------------------------------------------------------------------
-- tr commutes with substitution on binder-free syntax.

lenₛ-trS : ∀ σ → lenₛ (trSub σ) ≡ I.lenₛ σ
lenₛ-trS I.⟨⟩       = refl
lenₛ-trS (σ I.,ₛ _) = cong suc (lenₛ-trS σ)

lookupₛ-tr : ∀ σ i → trTm (I.lookupₛ σ i) ≡ lookupₛ (trSub σ) i
lookupₛ-tr I.⟨⟩       i = refl
lookupₛ-tr (σ I.,ₛ t) i rewrite lenₛ-trS σ with i ==ℕ I.lenₛ σ
... | true  = refl
... | false = lookupₛ-tr σ i

mutual
  tr-[]ty : ∀ A σ → T (bfTy A) → trTy (A I.[ σ ]ty) ≡ trTy A [ trSub σ ]ty
  tr-[]ty I.⋆           σ _ = refl
  tr-[]ty (I.arr A t u) σ p =
    cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y)) (tr-[]ty A σ (∧-l p))
      (cong₂ _,_ (tr-[]tm t σ (∧-l (∧-r {bfTy A} p))) (tr-[]tm u σ (∧-r {bfTm t} (∧-r {bfTy A} p))))

  tr-[]tm : ∀ t σ → T (bfTm t) → trTm (t I.[ σ ]tm) ≡ trTm t [ trSub σ ]tm
  tr-[]tm (I.var i)       σ _ = lookupₛ-tr σ i
  tr-[]tm (I.bvar d j)    σ _ = refl
  tr-[]tm (I.coh Γ A τ)   σ p = cong (coh (trCtx Γ) (trTy A)) (tr-∘ τ σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p)))
  tr-[]tm (I.cst k)       σ _ = refl
  tr-[]tm (I.bnd _ _ _ _) σ ()

  tr-∘ : ∀ τ σ → T (bfSub τ) → trSub (τ I.∘ σ) ≡ trSub τ ∘ trSub σ
  tr-∘ I.⟨⟩       σ _ = refl
  tr-∘ (τ I.,ₛ t) σ p = cong₂ _,ₛ_ (tr-∘ τ σ (∧-l p)) (tr-[]tm t σ (∧-r {bfSub τ} p))

------------------------------------------------------------------------
-- Scoping commutes with tr on binder-free syntax.

mutual
  sc-ty : ∀ n A → T (bfTy A) → scTy? n (trTy A) ≡ I.scTy? n A
  sc-ty n I.⋆           _ = refl
  sc-ty n (I.arr A t u) p rewrite sc-ty n A (∧-l p) | sc-tm n t (∧-l (∧-r {bfTy A} p))
                                | sc-tm n u (∧-r {bfTm t} (∧-r {bfTy A} p)) = refl

  sc-tm : ∀ n t → T (bfTm t) → scTm? n (trTm t) ≡ I.scTm? n t
  sc-tm n (I.var _)       _ = refl
  sc-tm n (I.bvar _ _)    _ = refl
  sc-tm n (I.coh Γ A σ)   p = sc-sub n σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p))
  sc-tm n (I.cst _)       _ = refl
  sc-tm n (I.bnd _ _ _ _) ()

  sc-sub : ∀ n σ → T (bfSub σ) → scSub? n (trSub σ) ≡ I.scSub? n σ
  sc-sub n I.⟨⟩       _ = refl
  sc-sub n (σ I.,ₛ t) p rewrite sc-sub n σ (∧-l p) | sc-tm n t (∧-r {bfSub σ} p) = refl

------------------------------------------------------------------------
-- The coh side condition and the pasting judgment commute with tr.
-- Hypothesis on β: every constant's type is binder-free.

module HF (tyBf : ∀ k → T (bfTy (ty k))) where
 mutual
   hf-ty : ∀ A → T (bfTy A) → TB.bfTy (trTy A) ≡ TI.bfTy A
   hf-ty I.⋆           _ = refl
   hf-ty (I.arr A t u) p rewrite hf-ty A (∧-l p) | hf-tm t (∧-l (∧-r {bfTy A} p))
                               | hf-tm u (∧-r {bfTm t} (∧-r {bfTy A} p)) = refl

   hf-tm : ∀ t → T (bfTm t) → TB.bfTm (trTm t) ≡ TI.bfTm t
   hf-tm (I.var _)       _ = refl
   hf-tm (I.bvar _ _)    _ = refl
   hf-tm (I.coh Γ A σ)   p rewrite hf-ctx Γ (∧-l p) | hf-ty A (∧-l (∧-r {bfCtx Γ} p))
                               | hf-sub σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p)) = refl
   hf-tm (I.cst k)       _ = sc-ty 0 (ty k) (tyBf k)
   hf-tm (I.bnd _ _ _ _) ()

   hf-ctx : ∀ Γ → T (bfCtx Γ) → TB.bfCtx (trCtx Γ) ≡ TI.bfCtx Γ
   hf-ctx I.ε            _ = refl
   hf-ctx (Γ I.▸[ _ ] A) p rewrite hf-ctx Γ (∧-l p) | hf-ty A (∧-r {bfCtx Γ} p) = refl

   hf-sub : ∀ σ → T (bfSub σ) → TB.bfSub (trSub σ) ≡ TI.bfSub σ
   hf-sub I.⟨⟩       _ = refl
   hf-sub (σ I.,ₛ t) p rewrite hf-sub σ (∧-l p) | hf-tm t (∧-r {bfSub σ} p) = refl

------------------------------------------------------------------------
-- Free variables, boundaries, pasting.

mutual
  fv-ty : ∀ A → T (bfTy A) → fvTy (trTy A) ≡ I.fvTy A
  fv-ty I.⋆           _ = refl
  fv-ty (I.arr A t u) p rewrite fv-ty A (∧-l p) | fv-tm t (∧-l (∧-r {bfTy A} p))
                              | fv-tm u (∧-r {bfTm t} (∧-r {bfTy A} p)) = refl

  fv-tm : ∀ t → T (bfTm t) → fvTm (trTm t) ≡ I.fvTm t
  fv-tm (I.var _)       _ = refl
  fv-tm (I.bvar _ _)    _ = refl
  fv-tm (I.coh Γ A σ)   p = fv-sub σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p))
  fv-tm (I.cst _)       _ = refl
  fv-tm (I.bnd _ _ _ _) ()

  fv-sub : ∀ σ → T (bfSub σ) → fvSub (trSub σ) ≡ I.fvSub σ
  fv-sub I.⟨⟩       _ = refl
  fv-sub (σ I.,ₛ t) p rewrite fv-sub σ (∧-l p) | fv-tm t (∧-r {bfSub σ} p) = refl

dimCtx-tr : ∀ Γ → dimCtx (trCtx Γ) ≡ I.dimCtx Γ
dimCtx-tr I.ε            = refl
dimCtx-tr (Γ I.▸[ _ ] A) rewrite dim-tr A | dimCtx-tr Γ = refl

srcVars-tr : ∀ i Γ → srcVars i (trCtx Γ) ≡ I.srcVars i Γ
srcVars-tr i I.ε                          = refl
srcVars-tr i (I.ε I.▸[ _ ] _)              = refl
srcVars-tr i (Γ I.▸[ _ ] A I.▸[ _ ] B) rewrite dim-tr A | srcVars-tr i Γ | len-tr Γ = refl

tgtVars-tr : ∀ i Γ → tgtVars i (trCtx Γ) ≡ I.tgtVars i Γ
tgtVars-tr i I.ε                          = refl
tgtVars-tr i (I.ε I.▸[ _ ] _)              = refl
tgtVars-tr i (Γ I.▸[ _ ] A I.▸[ _ ] B) rewrite dim-tr A | tgtVars-tr i Γ | len-tr Γ = refl

toPureTm-tr : ∀ t → T (bfTm t) → PB.toPureTm (trTm t) ≡ PI.toPureTm t
toPureTm-tr (I.var _)       _ = refl
toPureTm-tr (I.bvar _ _)    _ = refl
toPureTm-tr (I.coh _ _ _)   _ = refl
toPureTm-tr (I.cst _)       _ = refl
toPureTm-tr (I.bnd _ _ _ _) ()

toPureTy-tr : ∀ A → T (bfTy A) → PB.toPureTy (trTy A) ≡ PI.toPureTy A
toPureTy-tr I.⋆           _ = refl
toPureTy-tr (I.arr A t u) p rewrite toPureTy-tr A (∧-l p) | toPureTm-tr t (∧-l (∧-r {bfTy A} p))
                                  | toPureTm-tr u (∧-r {bfTm t} (∧-r {bfTy A} p)) = refl

toPure-tr : ∀ Γ → T (bfCtx Γ) → PB.toPure (trCtx Γ) ≡ PI.toPure Γ
toPure-tr I.ε                 _ = refl
toPure-tr (Γ I.▸[ [] ] A)     p rewrite toPure-tr Γ (∧-l p) | toPureTy-tr A (∧-r {bfCtx Γ} p) = refl
toPure-tr (Γ I.▸[ _ ∷ _ ] A)  p = refl

ps-tr : ∀ Γ → T (bfCtx Γ) → Γ PI.⊢ps → trCtx Γ PB.⊢ps
ps-tr Γ p (Δ₀ , e , q) = Δ₀ , trans (toPure-tr Γ p) e , q

module Side (tyBf : ∀ k → T (bfTy (ty k))) where
  open HF tyBf

  side-tr : ∀ Δ A t u → T (bfCtx Δ) → T (bfTy A) → T (bfTm t) → T (bfTm u) →
            TB.cattSide (trCtx Δ) (trTy A) (trTm t) (trTm u) ≡ TI.cattSide Δ A t u
  side-tr Δ A t u pΔ pA pt pu
    rewrite hf-ctx Δ pΔ | hf-ty A pA | hf-tm t pt | hf-tm u pu
          | fv-tm t pt | fv-tm u pu | fv-ty A pA | len-tr Δ
          | dimCtx-tr Δ | srcVars-tr (I.dimCtx Δ ∸ 1) Δ | tgtVars-tr (I.dimCtx Δ ∸ 1) Δ = refl

varMark-tr : ∀ Γ m t → T (bfTm t) → varMark (trCtx Γ) m (trTm t) ≡ I.varMark Γ m t
varMark-tr Γ m (I.var i)       _ rewrite marksAt-tr Γ i = refl
varMark-tr Γ m (I.bvar _ _)    _ = refl
varMark-tr Γ m (I.coh _ _ _)   _ = refl
varMark-tr Γ m (I.cst _)       _ = refl
varMark-tr Γ m (I.bnd _ _ _ _) ()

marksOK-tr : ∀ Γ ms t → T (bfTm t) → TB.marksOK (trCtx Γ) ms (trTm t) ≡ TI.marksOK Γ ms t
marksOK-tr Γ []       t p = refl
marksOK-tr Γ (m ∷ ms) t p rewrite varMark-tr Γ m t p | marksOK-tr Γ ms t p = refl

----------------------------------------------------------------------
-- Type preservation on the binder-free fragment.

module TP (tyBf : ∀ k → T (bfTy (ty k))) where
  open Side tyBf

  lookup-tr′ : ∀ Γ i A → I.lookup Γ i ≡ just A → lookup (trCtx Γ) i ≡ just (trTy A)
  lookup-tr′ Γ i A e rewrite lookup-tr Γ i | e = refl

  bf-lookup : ∀ Γ i A → T (bfCtx Γ) → I.lookup Γ i ≡ just A → T (bfTy A)
  bf-lookup I.ε i A _ ()
  bf-lookup (Γ I.▸[ _ ] B) i A p e with i ==ℕ I.len Γ
  bf-lookup (Γ I.▸[ _ ] B) i .B p refl | true = ∧-r {bfCtx Γ} p
  ... | false = bf-lookup Γ i A (∧-l p) e

  mutual
    tr-ctx : ∀ {Γ} → Γ TI.⊢ctx → T (bfCtx Γ) → trCtx Γ TB.⊢ctx
    tr-ctx TI.ε-wf               _ = TB.ε-wf
    tr-ctx (TI.▸-wf {Γ} {ms} {A} w a) p = TB.▸-wf (tr-ctx w (∧-l p)) (tr-ty a (∧-l p) (∧-r {bfCtx Γ} p))

    tr-ty : ∀ {Γ A} → Γ TI.⊢ty A → T (bfCtx Γ) → T (bfTy A) → trCtx Γ TB.⊢ty trTy A
    tr-ty (TI.⋆-wf w)   pΓ _ = TB.⋆-wf (tr-ctx w pΓ)
    tr-ty {A = I.arr A t u} (TI.arr-wf d e) pΓ p =
      TB.arr-wf (tr-tm d pΓ (∧-l (∧-r {bfTy A} p))) (tr-tm e pΓ (∧-r {bfTm t} (∧-r {bfTy A} p)))

    tr-tm : ∀ {Γ t A} → Γ TI.⊢tm t ∶ A → T (bfCtx Γ) → T (bfTm t) → trCtx Γ TB.⊢tm trTm t ∶ trTy A
    tr-tm {Γ} (TI.var-wf {i} {A} w e) pΓ _ = TB.var-wf (tr-ctx w pΓ) (lookup-tr′ Γ i A e)
    tr-tm {Γ} (TI.coh-wf {Δ} {A} {t} {u} {σ} ps w a ok s) pΓ p =
      subst (trCtx Γ TB.⊢tm coh (trCtx Δ) (trTy (I.arr A t u)) (trSub σ) ∶_)
        (sym (tr-[]ty (I.arr A t u) σ pA))
        (TB.coh-wf (ps-tr Δ pΔ ps) (tr-ctx w pΔ) (tr-ty a pΔ pA)
          (subst T (sym (side-tr Δ A t u pΔ (∧-l pA) (∧-l (∧-r {bfTy A} pA)) (∧-r {bfTm t} (∧-r {bfTy A} pA)))) ok)
          (tr-sub s pΓ pσ pΔ))
      where
      pΔ = ∧-l p
      pA = ∧-l (∧-r {bfCtx Δ} p)
      pσ = ∧-r {bfTy (I.arr A t u)} (∧-r {bfCtx Δ} p)
    tr-tm (TI.cst-wf w v) pΓ _ = TB.cst-wf (tr-ctx w pΓ) v
    tr-tm (TI.bnd-wf _ _ _ _ _) pΓ ()

    tr-sub : ∀ {Γ σ Δ} → Γ TI.⊢sub σ ∶ Δ → T (bfCtx Γ) → T (bfSub σ) → T (bfCtx Δ) →
             trCtx Γ TB.⊢sub trSub σ ∶ trCtx Δ
    tr-sub (TI.⟨⟩-wf w) pΓ _ _ = TB.⟨⟩-wf (tr-ctx w pΓ)
    tr-sub {Γ} (TI.,-wf {σ} {Δ} {t} {ms} {A} s d o) pΓ p pΔ =
      TB.,-wf (tr-sub s pΓ (∧-l p) (∧-l pΔ))
        (subst (trCtx Γ TB.⊢tm trTm t ∶_) (tr-[]ty A σ (∧-r {bfCtx Δ} pΔ)) (tr-tm d pΓ (∧-r {bfSub σ} p)))
        (subst T (sym (marksOK-tr Γ ms t (∧-r {bfSub σ} p))) o)

------------------------------------------------------------------------
-- tr commutes with opening a binder-free telescope after a context, so
-- the opened-telescope premise transfers.

pickOr-tr : ∀ ts j d → trTm (I.pickOr ts j d) ≡ pickOr (trSub ts) j (trTm d)
pickOr-tr I.⟨⟩        j d = refl
pickOr-tr (ts I.,ₛ t) j d rewrite lenₛ-trS ts with j ==ℕ I.lenₛ ts
... | true  = refl
... | false = pickOr-tr ts j d

mutual
  op-ty : ∀ d ts A → T (bfTy A) → trTy (I.opTy d ts A) ≡ opTy d (trSub ts) (trTy A)
  op-ty d ts I.⋆           _ = refl
  op-ty d ts (I.arr A t u) p =
    cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y)) (op-ty d ts A (∧-l p))
      (cong₂ _,_ (op-tm d ts t (∧-l (∧-r {bfTy A} p))) (op-tm d ts u (∧-r {bfTm t} (∧-r {bfTy A} p))))

  op-tm : ∀ d ts t → T (bfTm t) → trTm (I.opTm d ts t) ≡ opTm d (trSub ts) (trTm t)
  op-tm d ts (I.var _)       _ = refl
  op-tm d ts (I.bvar e j)    _ with e ==ℕ d
  ... | true  = pickOr-tr ts j (I.bvar e j)
  ... | false = refl
  op-tm d ts (I.coh Γ A σ)   p = cong (coh (trCtx Γ) (trTy A)) (op-sub d ts σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p)))
  op-tm d ts (I.cst _)       _ = refl
  op-tm d ts (I.bnd _ _ _ _) ()

  op-sub : ∀ d ts σ → T (bfSub σ) → trSub (I.opSub d ts σ) ≡ opSub d (trSub ts) (trSub σ)
  op-sub d ts I.⟨⟩       _ = refl
  op-sub d ts (σ I.,ₛ t) p = cong₂ _,ₛ_ (op-sub d ts σ (∧-l p)) (op-tm d ts t (∧-r {bfSub σ} p))

fresh-tr : ∀ n k → trSub (I.fresh n k) ≡ fresh n k
fresh-tr n zero    = refl
fresh-tr n (suc k) = cong (_,ₛ var (n + k)) (fresh-tr n k)

openTel-tr : ∀ n Δ → T (bfCtx Δ) → trCtx (I.openTel n Δ) ≡ openTel n (trCtx Δ)
openTel-tr n I.ε             _ = refl
openTel-tr n (Δ I.▸[ ms ] A) p
  rewrite openTel-tr n Δ (∧-l p) | op-ty 0 (I.fresh n (I.len Δ)) A (∧-r {bfCtx Δ} p)
        | fresh-tr n (I.len Δ) | len-tr Δ = refl

⧺-tr : ∀ Γ Ξ → trCtx (Γ I.⧺ Ξ) ≡ trCtx Γ ⧺ trCtx Ξ
⧺-tr Γ I.ε             = refl
⧺-tr Γ (Ξ I.▸[ ms ] A) = cong (_▸[ ms ] trTy A) (⧺-tr Γ Ξ)

-- The opened-telescope premise of a binder (and of BrepInitTP's
-- lemmas) transfers, for binder-free Γ and Δ.
module Open (tyBf : ∀ k → T (bfTy (ty k))) where
  open TP tyBf

  ∧T″ : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧T″ {true} _ q = q

  bf-⧺ : ∀ Γ Ξ → T (bfCtx Γ) → T (bfCtx Ξ) → T (bfCtx (Γ I.⧺ Ξ))
  bf-⧺ Γ I.ε             p _ = p
  bf-⧺ Γ (Ξ I.▸[ ms ] A) p q = ∧T″ {bfCtx (Γ I.⧺ Ξ)} (bf-⧺ Γ Ξ p (∧-l q)) (∧-r {bfCtx Ξ} q)

  ∧T′ : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧T′ {true} _ q = q

  bf-pick : ∀ ts j d → T (bfSub ts) → T (bfTm d) → T (bfTm (I.pickOr ts j d))
  bf-pick I.⟨⟩        j d _ q = q
  bf-pick (ts I.,ₛ t) j d p q with j ==ℕ I.lenₛ ts
  ... | true  = ∧-r {bfSub ts} p
  ... | false = bf-pick ts j d (∧-l p) q

  mutual
    bf-opTy : ∀ d ts A → T (bfSub ts) → T (bfTy A) → T (bfTy (I.opTy d ts A))
    bf-opTy d ts I.⋆           _ _ = tt
    bf-opTy d ts (I.arr A t u) s p =
      ∧T′ {bfTy (I.opTy d ts A)} (bf-opTy d ts A s (∧-l p)) (∧T′ {bfTm (I.opTm d ts t)} (bf-opTm d ts t s (∧-l (∧-r {bfTy A} p))) (bf-opTm d ts u s (∧-r {bfTm t} (∧-r {bfTy A} p))))

    bf-opTm : ∀ d ts t → T (bfSub ts) → T (bfTm t) → T (bfTm (I.opTm d ts t))
    bf-opTm d ts (I.var _)       _ _ = tt
    bf-opTm d ts (I.bvar e j)    s _ with e ==ℕ d
    ... | true  = bf-pick ts j (I.bvar e j) s tt
    ... | false = tt
    bf-opTm d ts (I.coh Γ A σ)   s p = ∧T′ {bfCtx Γ} (∧-l p) (∧T′ {bfTy A} (∧-l (∧-r {bfCtx Γ} p)) (bf-opSub d ts σ s (∧-r {bfTy A} (∧-r {bfCtx Γ} p))))
    bf-opTm d ts (I.cst _)       _ _ = tt
    bf-opTm d ts (I.bnd _ _ _ _) _ ()

    bf-opSub : ∀ d ts σ → T (bfSub ts) → T (bfSub σ) → T (bfSub (I.opSub d ts σ))
    bf-opSub d ts I.⟨⟩       _ _ = tt
    bf-opSub d ts (σ I.,ₛ t) s p = ∧T′ {bfSub (I.opSub d ts σ)} (bf-opSub d ts σ s (∧-l p)) (bf-opTm d ts t s (∧-r {bfSub σ} p))

  bf-fresh : ∀ n k → T (bfSub (I.fresh n k))
  bf-fresh n zero    = tt
  bf-fresh n (suc k) = ∧T′ {bfSub (I.fresh n k)} (bf-fresh n k) tt

  bf-open : ∀ n Δ → T (bfCtx Δ) → T (bfCtx (I.openTel n Δ))
  bf-open n I.ε             _ = tt
  bf-open n (Δ I.▸[ ms ] A) p = ∧T′ {bfCtx (I.openTel n Δ)} (bf-open n Δ (∧-l p)) (bf-opTy 0 (I.fresh n (I.len Δ)) A (bf-fresh n (I.len Δ)) (∧-r {bfCtx Δ} p))

  open-wf : ∀ Γ Δ → T (bfCtx Γ) → T (bfCtx Δ) →
            (Γ I.⧺ I.openTel (I.len Γ) Δ) TI.⊢ctx → (trCtx Γ ⧺ openTel (len (trCtx Γ)) (trCtx Δ)) TB.⊢ctx
  open-wf Γ Δ pΓ pΔ w =
    subst TB._⊢ctx (trans (⧺-tr Γ (I.openTel (I.len Γ) Δ))
                          (cong (trCtx Γ ⧺_) (trans (openTel-tr (I.len Γ) Δ pΔ) (cong (λ n → openTel n (trCtx Δ)) (sym (len-tr Γ))))))
      (tr-ctx w (bf-⧺ Γ (I.openTel (I.len Γ) Δ) pΓ (bf-open (I.len Γ) Δ pΔ)))
