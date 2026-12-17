------------------------------------------------------------------------
-- Substitution stability (CaTTExp.Binder.Laws.BinderLaws) for BrepCoh's
-- signature, staged by sets of formers (ledger S52 (b1′)).
--
-- `cohSigOn b shape S` is BrepCoh's signature (CaTTExp.Binder.BrepCoh.
-- cohSig) with the side condition restricted to the formers in S
-- (bside f := S f ∧ bside f). Every derivation over cohSigOn S is a
-- derivation over cohSig, at any coherence side condition and marks
-- (`Transport` below: the side conditions are stronger). The laws
-- for cohSigOn S follow from per-former laws for the formers in S
-- (`lawsOn`); res-sc is derived from res-stable for every former
-- (CaTTExp.Binder.ScFromStable).
--
-- Stage 1 (`stage1`): Brep's own formers (`old`, CaTTExp.Binder.
-- BrepLawsGen) and (DES)'s destructors (`dz`, CaTTExp.Binder.
-- DesLawsGen). `stage1L` adds the laws (`law`) of Brep's own pairs β,
-- η and the cone: a law's type commutes with σ whenever its pair's
-- forward type and arguments do (`lawTy-[]`). The `cell` formers and
-- the laws of the other pairs are later stages.
--
-- BrepLawsGen needs reflexive equality tests on constants and formers;
-- the constants' test is a parameter here (CBase does not carry it), the
-- formers' is ==CF-refl below.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Des as Des
import CaTTExp.Binder.Laws as Laws
import CaTTExp.Binder.BrepLawsGen as BLG
import CaTTExp.Binder.DesLawsGen as DLG
import CaTTExp.Binder.ScFromStable as SFS
import CaTTExp.Completeness
open import CaTTExp.Binder.Init using (module ConstructionT)
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.CylLaws as CLM
import CaTTExp.Binder.TypingWith as TW
import CaTTExp.Binder.Pasting as Pa
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepCohLaws where

private
  module PC = CaTTExp.Completeness P.∅ (λ _ _ _ _ → true) (λ ()) (λ ())

  l∧ : ∀ a {b} → T (a ∧ b) → T a
  l∧ true _ = tt
  r∧ : ∀ a {b} → T (a ∧ b) → T b
  r∧ true p = p

------------------------------------------------------------------------
-- The formers' equality test is reflexive.

==CF-refl : ∀ f → T (f ==CF f)
==CF-refl (old (brep k Θ)) with kcode k ==ℕ kcode k | ==ℕ-refl (kcode k)
... | true | _ = PC.==Ctx-refl Θ
==CF-refl (cell pBeta fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pBeta bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pEta fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pEta bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pCone fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pCone bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pBetaG fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pBetaG bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pConeG fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pConeG bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pUni fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pUni bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatW fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatW bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pTri fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pTri bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pConeY fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pConeY bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pConeC fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pConeC bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pConeI fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pConeI bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWC fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWC bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWE fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWE bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWB fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWB bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pBeta Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pBeta Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pEta Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pEta Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pCone Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pCone Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pBetaG Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pBetaG Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pConeG Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pConeG Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pUni Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pUni Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pNatW Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pNatW Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pTri Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pTri Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pConeY Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pConeY Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pConeC Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pConeC Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pConeI Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pConeI Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pNatWC Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pNatWC Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pNatWE Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pNatWE Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pNatWB Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pNatWB Θ) = PC.==Ctx-refl Θ
==CF-refl (dz b) = Des.==D-refl b

------------------------------------------------------------------------
-- The restricted signature.

cohSigOn : CBase → (P.Ctx → Maybe P.Ctx) → (CF → Bool) → Signature
cohSigOn b shape S = record (cohSig b shape)
  { bside = λ f y Δ → S f ∧ Signature.bside (cohSig b shape) f y Δ }

stage1 : CF → Bool
stage1 (old _) = true
stage1 (dz _)  = true
stage1 _       = false

module _ (base : CBase) (==K-refl : ∀ k → T (CBase._==K_ base k k)) (shape : P.Ctx → Maybe P.Ctx) where
  open CBase base
  open Syntax K CF
  open import CaTTExp.Binder.SyntaxLemmas K CF using (LC; len-tel[])
  open CohConstruction K _==K_ ==K-sound top? shape using (fullSide; fullArgs; fullRes)

  -- The laws of one former.
  record FormerLaws (f : CF) : Set where
    field
      side-st : ∀ y Δ σ → LC σ → T (fullSide f y Δ) → T (fullSide f y (Δ [ σ ]tel))
      args-st : ∀ y Δ σ → LC σ → T (fullSide f y Δ) → fullArgs f y (Δ [ σ ]tel) ≡ fullArgs f y Δ [ σ ]tel
      res-st  : ∀ y Δ σ → LC σ → T (fullSide f y Δ) → fullRes f y (Δ [ σ ]tel) ≡ fullRes f y Δ [ σ ]ty

  lawsOn : (S : CF → Bool) → (∀ f → T (S f) → FormerLaws f) → Laws.BinderLaws (cohSigOn base shape S)
  lawsOn S fl = record
    { side-stable = λ f y Δ σ l q →
        ∧I (S f) (l∧ (S f) q) (FormerLaws.side-st (fl f (l∧ (S f) q)) y Δ σ l (r∧ (S f) q))
    ; args-stable = λ f y Δ σ l q → FormerLaws.args-st (fl f (l∧ (S f) q)) y Δ σ l (r∧ (S f) q)
    ; res-stable  = λ f y Δ σ l q → FormerLaws.res-st (fl f (l∧ (S f) q)) y Δ σ l (r∧ (S f) q)
    ; res-sc      = λ f y Δ n q p →
        SFS.sc-from-stable K CF (fullSide f y) (fullRes f y)
          (λ Δ′ σ l q′ → FormerLaws.res-st (fl f (l∧ (S f) q)) y Δ′ σ l q′) Δ n (r∧ (S f) q) p
    }
    where
    ∧I : ∀ a {b} → T a → T b → T (a ∧ b)
    ∧I true _ q = q

  ----------------------------------------------------------------------
  -- Stage 1: Brep's formers and (DES)'s destructors.

  private
    module BL = BLG K CF _==K_ ==K-sound ==K-refl _==CF_ ==CF-sound ==CF-refl old top? shape (λ _ → nothing)
    module DL = DLG K CF dz

  stage1-former : ∀ f → T (stage1 f) → FormerLaws f
  stage1-former (old b) _ = record
    { side-st = λ y Δ σ l q → BL.Stab.side-stable σ l b y Δ q
    ; args-st = λ y Δ σ l q → BL.Stab.args-stable σ l (λ _ → refl) b y Δ q
    ; res-st  = λ y Δ σ l q → BL.Stab.res-stable σ l b y Δ q }
  stage1-former (dz b) _ = record
    { side-st = λ y Δ σ l q → DL.side-stableD b y Δ σ l q
    ; args-st = λ y Δ σ l q → DL.args-stableD b y Δ σ l q
    ; res-st  = λ y Δ σ l q → DL.res-stableD b y Δ σ l q }

  stage1-laws : Laws.BinderLaws (cohSigOn base shape stage1)
  stage1-laws = lawsOn stage1 stage1-former

  ----------------------------------------------------------------------
  -- The laws of a pair commute with σ when the pair's forward type and
  -- arguments do; so the laws of Brep's own pairs (β, η, the cone) are
  -- covered by stage 1's results.

  private
    open CohConstruction K _==K_ ==K-sound top? shape using (lawTy; pairRes; pairArgs; pairSide)
    module CLc = CLM (ConstructionT.𝕊c K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)) K₁

  lawTy-[] : ∀ σ → LC σ → ∀ s pr Θ y Tel →
             pairRes pr fwd Θ y (Tel [ σ ]tel) ≡ pairRes pr fwd Θ y Tel [ σ ]ty →
             pairArgs pr Θ y (Tel [ σ ]tel) ≡ pairArgs pr Θ y Tel [ σ ]tel →
             lawTy s pr Θ y (Tel [ σ ]tel) ≡ lawTy s pr Θ y Tel [ σ ]ty
  lawTy-[] σ l lawL pr Θ y Tel eR eA rewrite eR with pairRes pr fwd Θ y Tel
  ... | ⋆ = refl
  ... | arr A u v
    rewrite eA | len-tel[] (pairArgs pr Θ y Tel) σ | BL.IL.bvPre-∘ σ l (len (pairArgs pr Θ y Tel))
          | CLc.dim-[]′ A σ | CLc.Whisk.sph-∘ σ A = refl
  lawTy-[] σ l lawR pr Θ y Tel eR eA rewrite eR with pairRes pr fwd Θ y Tel
  ... | ⋆ = refl
  ... | arr A u v
    rewrite eA | len-tel[] (pairArgs pr Θ y Tel) σ | BL.IL.bvPre-∘ σ l (len (pairArgs pr Θ y Tel))
          | CLc.dim-[]′ A σ | CLc.Whisk.sph-∘ σ A = refl

  -- Stage 1 with the laws of Brep's pairs.
  stage1L : CF → Bool
  stage1L (law _ pBeta _) = true
  stage1L (law _ pEta _)  = true
  stage1L (law _ pCone _) = true
  stage1L f               = stage1 f

  stage1L-former : ∀ f → T (stage1L f) → FormerLaws f
  stage1L-former (old b) p = stage1-former (old b) p
  stage1L-former (dz b)  p = stage1-former (dz b) p
  stage1L-former (law s pBeta Θ) _ = record
    { side-st = λ y Δ σ l q → BL.Stab.side-stable σ l (brep kBeta Θ) y Δ q
    ; args-st = λ y Δ σ l q → BL.Stab.args-stable σ l (λ _ → refl) (brep kBeta Θ) y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pBeta Θ y Δ (BL.Stab.res-stable σ l (brep kBeta Θ) y Δ q)
                                        (BL.Stab.args-stable σ l (λ _ → refl) (brep kBeta Θ) y Δ q) }
  stage1L-former (law s pEta Θ) _ = record
    { side-st = λ y Δ σ l q → BL.Stab.side-stable σ l (brep kEta Θ) y Δ q
    ; args-st = λ y Δ σ l q → BL.Stab.args-stable σ l (λ _ → refl) (brep kEta Θ) y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pEta Θ y Δ (BL.Stab.res-stable σ l (brep kEta Θ) y Δ q)
                                        (BL.Stab.args-stable σ l (λ _ → refl) (brep kEta Θ) y Δ q) }
  stage1L-former (law s pCone Θ) _ = record
    { side-st = λ y Δ σ l q → BL.Stab.side-stable σ l (brep kCone Θ) y Δ q
    ; args-st = λ y Δ σ l q → BL.Stab.args-stable σ l (λ _ → refl) (brep kCone Θ) y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pCone Θ y Δ (BL.Stab.res-stable σ l (brep kCone Θ) y Δ q)
                                        (BL.Stab.args-stable σ l (λ _ → refl) (brep kCone Θ) y Δ q) }
  stage1L-former (cell _ _ _) ()
  stage1L-former (law _ pBetaG _) ()
  stage1L-former (law _ pConeG _) ()
  stage1L-former (law _ pUni _) ()
  stage1L-former (law _ pNatW _) ()
  stage1L-former (law _ pTri _) ()
  stage1L-former (law _ pConeY _) ()
  stage1L-former (law _ pConeC _) ()
  stage1L-former (law _ pConeI _) ()
  stage1L-former (law _ pNatWC _) ()
  stage1L-former (law _ pNatWE _) ()
  stage1L-former (law _ pNatWB _) ()

  stage1L-laws : Laws.BinderLaws (cohSigOn base shape stage1L)
  stage1L-laws = lawsOn stage1L stage1L-former


------------------------------------------------------------------------
-- Derivations over the restricted signature are derivations over cohSig.

module Transport (base : CBase) (shape : P.Ctx → Maybe P.Ctx) (S : CF → Bool)
  (side : Syntax.Ctx (CBase.K base) CF → Syntax.Ty (CBase.K base) CF →
          Syntax.Tm (CBase.K base) CF → Syntax.Tm (CBase.K base) CF → Bool)
  (mark : Syntax.Ctx (CBase.K base) CF → BM.Mark → Syntax.Tm (CBase.K base) CF → Bool) where

  open CBase base using (K)
  open Syntax K CF
  private
    module PR = Pa (cohSigOn base shape S)
    module PF = Pa (cohSig base shape)
    module R = TW (cohSigOn base shape S) side mark
    module F = TW (cohSig base shape) side mark

  toPureTm-eq : ∀ t → PR.toPureTm t ≡ PF.toPureTm t
  toPureTm-eq (var _)       = refl
  toPureTm-eq (bvar _ _)    = refl
  toPureTm-eq (coh _ _ _)   = refl
  toPureTm-eq (cst _)       = refl
  toPureTm-eq (bnd _ _ _ _) = refl

  toPureTy-eq : ∀ A → PR.toPureTy A ≡ PF.toPureTy A
  toPureTy-eq ⋆           = refl
  toPureTy-eq (arr A t u) rewrite toPureTy-eq A | toPureTm-eq t | toPureTm-eq u = refl

  toPure-eq : ∀ Γ → PR.toPure Γ ≡ PF.toPure Γ
  toPure-eq ε                 = refl
  toPure-eq (Γ ▸[ [] ] A)    rewrite toPure-eq Γ | toPureTy-eq A = refl
  toPure-eq (Γ ▸[ _ ∷ _ ] A) = refl

  ps : ∀ {Δ} → Δ PR.⊢ps → Δ PF.⊢ps
  ps {Δ} (Δ₀ , e , p) = Δ₀ , trans (sym (toPure-eq Δ)) e , p

  mutual
    ctx : ∀ {Γ} → Γ R.⊢ctx → Γ F.⊢ctx
    ctx R.ε-wf       = F.ε-wf
    ctx (R.▸-wf d a) = F.▸-wf (ctx d) (ty a)

    ty : ∀ {Γ A} → Γ R.⊢ty A → Γ F.⊢ty A
    ty (R.⋆-wf d)     = F.⋆-wf (ctx d)
    ty (R.arr-wf t u) = F.arr-wf (tm t) (tm u)

    tm : ∀ {Γ t A} → Γ R.⊢tm t ∶ A → Γ F.⊢tm t ∶ A
    tm (R.var-wf d e)            = F.var-wf (ctx d) e
    tm (R.coh-wf {Δ} p d a s σ)      = F.coh-wf (ps {Δ} p) (ctx d) (ty a) s (sub σ)
    tm (R.cst-wf d v)            = F.cst-wf (ctx d) v
    tm (R.bnd-wf {b} sc lc d q a) = F.bnd-wf sc lc (ctx d) (r∧ (S b) q) (args a)

    sub : ∀ {Γ σ Δ} → Γ R.⊢sub σ ∶ Δ → Γ F.⊢sub σ ∶ Δ
    sub (R.⟨⟩-wf d)   = F.⟨⟩-wf (ctx d)
    sub (R.,-wf σ t m) = F.,-wf (sub σ) (tm t) m

    args : ∀ {Γ ts Δ} → Γ R.⊢args ts ∶ Δ → Γ F.⊢args ts ∶ Δ
    args (R.⟨⟩-a d)    = F.⟨⟩-a (ctx d)
    args (R.,-a a t m) = F.,-a (args a) (tm t) m
