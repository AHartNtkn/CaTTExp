------------------------------------------------------------------------
-- S52(b4), uni_y item (ii): the result-type match.
--
-- At a binder-free, locally closed telescope Δ whose entries are of
-- the four kinds (`IShape`), uni_y's result type uniYTy Δ y is good
-- syntax for `atomU` (BrepInitTPAtomsU): the inner cylinder morEntry
-- (datum morD: the η-prefix, closed atoms by BrepInitTPAtomsME) and
-- the outer one (datum modD: bvPre/bvFrom substitutions, components
-- uni/uni_y occurrences at bvPre arguments) both keep the predicate by
-- BrepInitTPGdCyl.gd-cylTy. Hence translation commutes with opening
-- uni_y's result type by any arguments ts:
--
--   trTy (opTy 0 ts (uniYTy Δ y)) ≡ opTy 0 (trSub ts) (trTy (uniYTy Δ y)).
--
-- Hypotheses beyond the telescope's shape: the chains e, e⁻ of J2 at
-- each sort are locally closed (at a typed telescope this is
-- Scoping.tm-lc of their typings, BrepInitTPUniChain), and uY commutes
-- with opening at each index not below sorts Δ, including indices
-- ≥ |Δ| since modD's component function is total (the `uYok` of AtomsU).
------------------------------------------------------------------------

open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; μ; η; uni; uniY)
open import CaTTExp.Binder.BrepCoh

module CaTTExp.Binder.BrepInitTPUniYRes
  (β : Base) (shape : P.Ctx → Maybe P.Ctx)
  (triBF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawEtaLF : Syntax.Ctx (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (triFF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawBetaLF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (uY : Nat → Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (uYok : Nat → Syntax.Ctx (Base.K β) CF → Bool)
  (uY-op : ∀ y D → T (uYok y D) → ∀ d τ σ →
           Syntax.opTm (Base.K β) CF d τ (uY y D σ) ≡ uY y D (Syntax.opSub (Base.K β) CF d τ σ))
  where

open Base β
module I = Syntax K Former
open Syntax K CF
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI
open BI.Translation uY using (trTy; trTm; trCtx; trSub)
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY
  using (bfTy; bfTm; bfCtx; bfSub; len-tr)
open import CaTTExp.Binder.BrepInitTPRecY β shape triBF lawEtaLF triFF lawBetaLF uY using (lc-trTel)
open import CaTTExp.Binder.BrepInitTPUniArgs β shape triBF lawEtaLF triFF lawBetaLF uY using (IShape)
open import CaTTExp.Binder.BrepInitTPTrCyl β shape triBF lawEtaLF triFF lawBetaLF uY using (module IC)
open import CaTTExp.Binder.BrepInitTPUniYTel β shape triBF lawEtaLF triFF lawBetaLF uY using (bf-entryTy; tr-ηPre)
open import CaTTExp.Binder.BrepInitTPAtomsC β shape triBF lawEtaLF triFF lawBetaLF uY using (closedAtom)
open import CaTTExp.Binder.BrepInitTPAtomsME β shape triBF lawEtaLF triFF lawBetaLF uY using (gd-ηAt; gd-ηPre)
open import CaTTExp.Binder.BrepInitTPAtomsU β shape triBF lawEtaLF triFF lawBetaLF uY uYok uY-op hiding (module I)
open import CaTTExp.Binder.BrepInitTPGdCyl β shape triBF lawEtaLF triFF lawBetaLF uY using (gd-cylTy)


private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p
  ∧I : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧I {true} _ q = q
  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} q = q

  toU-ty : ∀ A → T (goodTy A) → T (GU.gdTy A)
  toU-ty A = subst T (sym (gd≡-ty A))
  toU-tm : ∀ t → T (goodTm t) → T (GU.gdTm t)
  toU-tm t = subst T (sym (gd≡-tm t))
  toU-sub : ∀ σ → T (goodSub σ) → T (GU.gdSub σ)
  toU-sub σ = subst T (sym (gd≡-sub σ))

------------------------------------------------------------------------
-- Binder-free syntax is good; so are the argument lists used.

mutual
  bf-good-ty : ∀ A → T (bfTy A) → T (goodTy A)
  bf-good-ty I.⋆           _ = tt
  bf-good-ty (I.arr A t u) p =
    ∧I (bf-good-ty A (∧-l p)) (∧I (bf-good-tm t (∧-l (∧-r {bfTy A} p))) (bf-good-tm u (∧-r {bfTm t} (∧-r {bfTy A} p))))

  bf-good-tm : ∀ t → T (bfTm t) → T (goodTm t)
  bf-good-tm (I.var _)       _ = tt
  bf-good-tm (I.bvar _ _)    _ = tt
  bf-good-tm (I.coh Γ A σ)   p = ∧I {bfCtx Γ} (∧-l {bfCtx Γ} p) (∧I {bfTy A} (∧-l {bfTy A} (∧-r {bfCtx Γ} p)) (bf-good-sub σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p))))
  bf-good-tm (I.cst _)       _ = tt
  bf-good-tm (I.bnd _ _ _ _) ()

  bf-good-sub : ∀ σ → T (bfSub σ) → T (goodSub σ)
  bf-good-sub I.⟨⟩       _ = tt
  bf-good-sub (σ I.,ₛ t) p = ∧I (bf-good-sub σ (∧-l p)) (bf-good-tm t (∧-r {bfSub σ} p))

good-bvPre : ∀ M → T (goodSub (IC.bvPre M))
good-bvPre zero    = tt
good-bvPre (suc M) = ∧I (good-bvPre M) tt

good-bvFrom : ∀ o M → T (goodSub (IC.bvFrom o M))
good-bvFrom o zero    = tt
good-bvFrom o (suc M) = ∧I (good-bvFrom o M) tt

good-++ : ∀ σ τ → T (goodSub σ) → T (goodSub τ) → T (goodSub (σ I.++ₛ τ))
good-++ σ I.⟨⟩       p _ = p
good-++ σ (τ I.,ₛ t) p q = ∧I (good-++ σ τ p (∧-l q)) (∧-r {goodSub τ} q)

------------------------------------------------------------------------

module _ (Δ : I.Ctx) (bf : T (bfCtx Δ)) (lcI : T (I.lcTel? 1 Δ))
         (sh : ∀ k → T (k <ℕ I.len Δ) → IShape Δ k)
         (le : ∀ i → T (i <ℕ IC.sorts Δ) →
               T (lcTm? 0 (BI.e (trCtx Δ) i) ∧ lcTm? 0 (BI.e⁻ (trCtx Δ) i)))
         (yok : ∀ i → (i <ℕ IC.sorts Δ) ≡ false → T (uYok i (trCtx Δ)))
  where
  private
    D = trCtx Δ
    m = I.len Δ

  lcD : T (lcTel? 1 D)
  lcD = subst T (sym (lc-trTel 1 Δ bf)) lcI

  -- The generic model's image is locally closed: its components are
  -- closed atoms.
  private
    ηAt-lc : ∀ k → T (GC.gdTm (IC.ηAt Δ k)) → T (lcTm? 0 (trTm (IC.ηAt Δ k)))
    ηAt-lc k p with k <ℕ IC.sorts Δ
    ... | true  = ∧-l {lcTm? 0 (trTm (I.bnd μ k Δ I.⟨⟩))} (∧-r {I.lcTm? 0 (I.bnd μ k Δ I.⟨⟩)} p)
    ... | false = ∧-l {lcTm? 0 (trTm (I.bnd η k Δ I.⟨⟩))} (∧-r {I.lcTm? 0 (I.bnd η k Δ I.⟨⟩)} p)

    lt : ∀ k M → T (k <ℕ M) → T (k <ℕ suc M)
    lt zero    M       _ = tt
    lt (suc k) (suc M) p = lt k M p

    self : ∀ M → T (M <ℕ suc M)
    self zero    = tt
    self (suc M) = self M

    ηPre-lc : ∀ M → T (M <ℕ suc m) → T (lcSub? 0 (trSub (IC.ηPre Δ M)))
    ηPre-lc zero    _ = tt
    ηPre-lc (suc M) p =
      ∧I (ηPre-lc M (lt M m p)) (ηAt-lc M (gd-ηAt Δ bf lcI M (sh M p)))

  lgm : T (lcSub? 0 (BI.genModel D))
  lgm = subst (λ s → T (lcSub? 0 s))
              (trans (tr-ηPre Δ m) (cong (BI.genPre D) (sym (len-tr Δ))))
              (ηPre-lc m (self m))

  -- modD's components.
  good-uniTh : ∀ j → T (goodTm (IC.uniTh Δ j))
  good-uniTh j with j <ℕ IC.sorts Δ in eq
  ... | true  = ∨-r {closedAtom uni j Δ (IC.bvPre (m + m + m))}
                    (∧I {uniOk j Δ} (∧I lcI (∧I lcD (∧I lgm (le j (subst T (sym eq) tt))))) (good-bvPre (m + m + m)))
  ... | false = ∨-r {closedAtom uniY j Δ (IC.bvPre (m + m + m))}
                    (∧I {uniYOk j Δ} (∧I lcI (yok j eq)) (good-bvPre (m + m + m)))

  -- The inner cylinder.
  good-morEntry : ∀ o y → T (goodTy (IC.morEntry Δ o y))
  good-morEntry o y =
    subst T (gd≡-ty (IC.morEntry Δ o y))
      (gd-cylTy atomU a-gd-opU (IC.morD Δ (λ i → I.bvar 0 (o + i)))
         (toU-sub (IC.ηPre Δ m) (mono-sub (IC.ηPre Δ m) (gd-ηPre Δ bf lcI m sh)))
         (toU-sub (IC.bvPre m) (good-bvPre m))
         (λ _ → tt)
         (I.bvar 0 y) (IC.entryTy Δ y) tt
         (toU-ty (IC.entryTy Δ y) (bf-good-ty (IC.entryTy Δ y) (bf-entryTy Δ y bf))))

  -- uni_y's result type.
  good-uniYTy : ∀ y → T (goodTy (IC.uniYTy Δ y))
  good-uniYTy y =
    subst T (gd≡-ty (IC.uniYTy Δ y))
      (gd-cylTy atomU a-gd-opU (IC.modD Δ)
         (toU-sub (IC.bvPre (m + m)) (good-bvPre (m + m)))
         (toU-sub (IC.bvPre m I.++ₛ IC.bvFrom (m + m) m) (good-++ (IC.bvPre m) (IC.bvFrom (m + m) m) (good-bvPre m) (good-bvFrom (m + m) m)))
         (λ j → toU-tm (IC.uniTh Δ (j ∸ m)) (good-uniTh (j ∸ m)))
         (I.bvar 0 (m + y)) (IC.morEntry Δ m y) tt
         (toU-ty (IC.morEntry Δ m y) (good-morEntry m y)))

  -- The result-type match.
  res-op : ∀ y ts → trTy (I.opTy 0 ts (IC.uniYTy Δ y)) ≡ opTy 0 (trSub ts) (trTy (IC.uniYTy Δ y))
  res-op y ts = opU-ty 0 ts (IC.uniYTy Δ y) (good-uniYTy y)
