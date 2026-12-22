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
-- forward type and arguments do (`lawTy-[]`). `stage2` adds the β–η
-- triangle (`cell pTri`, both directions) and its laws; `stage3` adds
-- coneY (`cell pConeY`, (C2) at pt) and its laws; `stage4` adds coneC
-- and coneId (`cell pConeC`, `cell pConeI`, (C3) at pt); `stage5` adds
-- natW and its compatibilities (`cell pNatW`, `pNatWB`, `pNatWC`,
-- `pNatWE`, (C1) at pt), each with its laws; `stage6`, `stage7` and
-- `stage8` add βG, coneG and uni at general Θ. Every former is then
-- covered (`cell pBeta/pEta/pCone` exist but their side condition is
-- false, `newPair`), so `cohSig-laws`
-- gives BinderLaws for BrepCoh's signature `cohSig` itself.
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
import CaTTExp.Binder.ComprehensionLaws as CLs
import CaTTExp.Binder.Cyl as CyM
import CaTTExp.Binder.CylOne as CyOne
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
  T-≡ : ∀ {a b} → a ≡ b → T a → T b
  T-≡ refl p = p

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
==CF-refl (cell pNatWG fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWI fwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWB bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWG bwd Θ) = PC.==Ctx-refl Θ
==CF-refl (cell pNatWI bwd Θ) = PC.==Ctx-refl Θ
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
==CF-refl (law lawL pNatWG Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawL pNatWI Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pNatWB Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pNatWG Θ) = PC.==Ctx-refl Θ
==CF-refl (law lawR pNatWI Θ) = PC.==Ctx-refl Θ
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
  open import CaTTExp.Binder.SyntaxLemmas K CF using (LC; len-tel[]; assoc-ty)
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
    module BL = BLG K CF _==K_ ==K-sound ==K-refl _==CF_ ==CF-sound ==CF-refl old top? shape (noSrcO old)
    module BLN (σ : Sub) (l : LC σ) = BL.Stab.NoSrc σ l (λ _ → refl) (λ _ → refl) (λ _ → refl)
    module DL = DLG K CF dz

  stage1-former : ∀ f → T (stage1 f) → FormerLaws f
  stage1-former (old b) _ = record
    { side-st = λ y Δ σ l q → BL.Stab.side-stable σ l b y Δ q
    ; args-st = λ y Δ σ l q → BLN.args-stable σ l b y Δ q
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
    ; args-st = λ y Δ σ l q → BLN.args-stable σ l (brep kBeta Θ) y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pBeta Θ y Δ (BL.Stab.res-stable σ l (brep kBeta Θ) y Δ q)
                                        (BLN.args-stable σ l (brep kBeta Θ) y Δ q) }
  stage1L-former (law s pEta Θ) _ = record
    { side-st = λ y Δ σ l q → BL.Stab.side-stable σ l (brep kEta Θ) y Δ q
    ; args-st = λ y Δ σ l q → BLN.args-stable σ l (brep kEta Θ) y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pEta Θ y Δ (BL.Stab.res-stable σ l (brep kEta Θ) y Δ q)
                                        (BLN.args-stable σ l (brep kEta Θ) y Δ q) }
  stage1L-former (law s pCone Θ) _ = record
    { side-st = λ y Δ σ l q → BL.Stab.side-stable σ l (brep kCone Θ) y Δ q
    ; args-st = λ y Δ σ l q → BLN.args-stable σ l (brep kCone Θ) y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pCone Θ y Δ (BL.Stab.res-stable σ l (brep kCone Θ) y Δ q)
                                        (BLN.args-stable σ l (brep kCone Θ) y Δ q) }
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
  stage1L-former (law _ pNatWG _) ()
  stage1L-former (law _ pNatWI _) ()

  stage1L-laws : Laws.BinderLaws (cohSigOn base shape stage1L)
  stage1L-laws = lawsOn stage1L stage1L-former

  ----------------------------------------------------------------------
  -- The β–η triangle (cell pTri, both directions).

  private
    module CC = CohConstruction K _==K_ ==K-sound top? shape

  module Tri (σ : Sub) (l : LC σ) where
    private
      module S = BL.Stab σ l
    open CC using (Parts; partsN; common; cellSide; cellArgs; cellRes; untagAll; lastN; dropR;
                   shapeOK; boundOK; bbTag; θOK; side; lengthL; allL; take; mapL; allTm; revTy)
    open BL using (lengthL-map)
    open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false) using (sorts)

    partsN-[] : ∀ nθ n Tel {p} → partsN nθ n Tel ≡ just p → partsN nθ n (Tel [ σ ]tel) ≡ just (S.mapParts p)
    partsN-[] nθ n Tel e rewrite len-tel[] Tel σ with n <ℕ suc (len Tel)
    ... | true with untagAll (lastN n Tel) in q
    partsN-[] nθ n Tel refl | true | just ts
      rewrite S.lastN-[] n Tel | S.untagAll-[] (lastN n Tel) q | S.dropR-[] n Tel | S.dropR-[] (n ∸ nθ) Tel
      = cong just (S.mkParts-[] (dropR n Tel) (dropR (n ∸ nθ) Tel) (len Tel ∸ n) nθ ts)

    partsN-θlen : ∀ nθ n Tel {p} → T (nθ <ℕ suc n) → partsN nθ n Tel ≡ just p → lengthL (Parts.θs p) ≡ nθ
    partsN-θlen nθ n Tel le e with n <ℕ suc (len Tel) in q
    ... | true with untagAll (lastN n Tel) in r
    partsN-θlen nθ n Tel le refl | true | just ts =
      trans (lengthL-map snd (take nθ ts))
            (S.take-len≤ nθ ts
              (subst (λ k → T (nθ <ℕ suc k))
                     (sym (trans (S.untagAll-len (lastN n Tel) r) (S.lengthL-lastN n Tel (subst T (sym q) tt))))
                     le))

    common-st : ∀ Θ p → T (common Θ p) → T (common Θ (S.mapParts p))
    common-st Θ p q =
      S.∧-map (shapeOK Θ) _ (λ x → x)
        (S.∧-map (boundOK (Parts.Δ p)) _ (S.boundOK-stable (Parts.Δ p))
          (S.∧-map (allL (bbTag (Parts.m p)) (Parts.tags p)) _
            (λ r → T-≡ (sym (S.bbTags-[] (Parts.m p) (Parts.tags p))) r)
            (λ r → subst (λ ns → T (θOK Θ ns (S.mapT (Parts.θs p)) (mapL (_[ σ ]ty) (Parts.θA p))))
                         (sym (BL.IL.sorts-[] σ l (Parts.Δ p)))
                         (S.θOKgo-stable Θ (S.shapeOK-Θ Θ (l∧ (shapeOK Θ) q)) (sorts (Parts.Δ p))
                            (Parts.θs p) 0 (Parts.θA p) r)))) q


    nthTm-[] : ∀ ts → T (0 <ℕ lengthL ts) → CC.nthTm 0 (S.mapT ts) ≡ CC.nthTm 0 ts [ σ ]tm
    nthTm-[] (t ∷ ts) _ = refl

    triSide-st : ∀ Θ y Tel → T (cellSide pTri Θ y Tel) → T (cellSide pTri Θ y (Tel [ σ ]tel))
    triSide-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 2) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite partsN-[] (P.len Θ) (P.len Θ + 2) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (Af , f) ∷ [] =
      S.∧-map (common Θ p) _ (common-st Θ p)
       (S.∧-map (isPt Θ) _ (λ x → x)
        (S.∧-map (y ==ℕ 0) _ (λ x → x)
          (S.∧-map (side (brep kEta Θ) 0 Tel) _ (S.side-stable (brep kEta Θ) 0 Tel)
            (S.≈-[] {Af} {arr ⋆ W (allTm Θ (Parts.Tθ p))})))) q
    ...   | [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    triArgs-st : ∀ Θ y Tel → T (cellSide pTri Θ y Tel) → cellArgs pTri Θ y (Tel [ σ ]tel) ≡ cellArgs pTri Θ y Tel [ σ ]tel
    triArgs-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 2) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite partsN-[] (P.len Θ) (P.len Θ + 2) Tel e = refl

    triRes-st : ∀ d Θ y Tel → T (cellSide pTri Θ y Tel) → cellRes pTri d Θ y (Tel [ σ ]tel) ≡ cellRes pTri d Θ y Tel [ σ ]ty
    triRes-st fwd Θ y Tel q with partsN (P.len Θ) (P.len Θ + 2) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite partsN-[] (P.len Θ) (P.len Θ + 2) Tel e
      with partsN-θlen (P.len Θ) (P.len Θ + 2) Tel (S.le-+ (P.len Θ) 2) e
    ...   | eθ with Parts.rest p
    ...     | (A₀ , W) ∷ (Af , f) ∷ []
      rewrite nthTm-[] (Parts.θs p)
                (subst (λ k → T (0 <ℕ k))
                  (sym (trans eθ (S.isPt-len Θ (l∧ (isPt Θ) (r∧ (common Θ p) q))))) tt)
            | BL.IL.bvPre-∘ σ l (Parts.m p) = refl
    ...     | [] = ⊥-elim (r∧ (common Θ p) q)
    ...     | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...     | _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)
    triRes-st bwd Θ y Tel q with partsN (P.len Θ) (P.len Θ + 2) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite partsN-[] (P.len Θ) (P.len Θ + 2) Tel e
      with partsN-θlen (P.len Θ) (P.len Θ + 2) Tel (S.le-+ (P.len Θ) 2) e
    ...   | eθ with Parts.rest p
    ...     | (A₀ , W) ∷ (Af , f) ∷ []
      rewrite nthTm-[] (Parts.θs p)
                (subst (λ k → T (0 <ℕ k))
                  (sym (trans eθ (S.isPt-len Θ (l∧ (isPt Θ) (r∧ (common Θ p) q))))) tt)
            | BL.IL.bvPre-∘ σ l (Parts.m p) = refl
    ...     | [] = ⊥-elim (r∧ (common Θ p) q)
    ...     | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...     | _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)



  ----------------------------------------------------------------------
  -- coneY (cell pConeY, both directions): (C2) at pt.

  module ConeY (σ : Sub) (l : LC σ) where
    private
      module S = BL.Stab σ l
      module TR = Tri σ l
    open CC using (Parts; partsN; common; cellSide; cellArgs; cellRes;
                   OpSrc; fromSort; fromFree; opShapeY; coneYTy; argsGo; revTy; take; drop)
    open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false) using (sorts; okBelow; srt; mTm)

    mapOp : Maybe (OpSrc × Nat) → Maybe (OpSrc × Nat)
    mapOp (just (fromFree S₀ , k)) = just (fromFree (S₀ [ σ ]tm) , k)
    mapOp x                        = x

    opShapeY-[] : ∀ Δ y → opShapeY (Δ [ σ ]tel) y ≡ mapOp (opShapeY Δ y)
    opShapeY-[] Δ y rewrite BL.IL.lookup-[] σ l Δ y | BL.IL.sorts-[] σ l Δ with lookup Δ y
    ... | nothing = refl
    ... | just ⋆ = refl
    ... | just (arr (arr _ _ _) _ _) = refl
    ... | just (arr ⋆ S₀ T₀) rewrite BL.IL.sorts-[] σ l Δ | BL.IL.srt-[] σ l (sorts Δ) T₀ | BL.IL.srt-[] σ l (sorts Δ) S₀
      with srt (sorts Δ) T₀ | srt (sorts Δ) S₀
    ...   | nothing | _      = refl
    ...   | just k  | just i = refl
    ...   | just k  | nothing rewrite BL.IL.mTm-[] σ l 0 S₀ with mTm 0 S₀
    ...     | true  = refl
    ...     | false = refl

    coneYTy-[] : ∀ Δ y → coneYTy (Δ [ σ ]tel) y ≡ BL.IL.mapT σ l (coneYTy Δ y)
    coneYTy-[] Δ y rewrite opShapeY-[] Δ y with opShapeY Δ y
    ... | nothing = refl
    ... | just (fromSort i , k)
      rewrite len-tel[] Δ σ | BL.IL.bvPre-∘ σ l (len Δ) | BL.IL.bvFrom-∘ σ l (len Δ) (len Δ)
            | BL.IL.bvPre-∘ σ l (len Δ + len Δ + len Δ) = refl
    ... | just (fromFree S₀ , k)
      rewrite len-tel[] Δ σ | BL.IL.bvPre-∘ σ l (len Δ) | BL.IL.bvFrom-∘ σ l (len Δ) (len Δ)
            | BL.IL.bvPre-∘ σ l (len Δ + len Δ + len Δ) = refl

    ij-mapT : ∀ x → is-just (BL.IL.mapT σ l x) ≡ is-just x
    ij-mapT nothing  = refl
    ij-mapT (just _) = refl

    revTy-[] : ∀ A → revTy (A [ σ ]ty) ≡ revTy A [ σ ]ty
    revTy-[] ⋆           = refl
    revTy-[] (arr A s t) = refl

    take-nil : ∀ {A : Set} n → take {A = A} n [] ≡ []
    take-nil zero    = refl
    take-nil (suc n) = refl

    drop-nil : ∀ {A : Set} n → drop {A = A} n [] ≡ []
    drop-nil zero    = refl
    drop-nil (suc n) = refl

    -- coneY's telescope has no tags: its parts are the telescope itself.
    p₀ : Ctx → Parts
    p₀ Tel = record { Δ = Tel ; Tθ = Tel ; m = len Tel ; θs = [] ; θA = [] ; rest = [] ; tags = [] }

    coneYSide-st : ∀ Θ y Tel → T (cellSide pConeY Θ y Tel) → T (cellSide pConeY Θ y (Tel [ σ ]tel))
    coneYSide-st Θ y Tel q
      rewrite take-nil {A = Ty × Tm} (P.len Θ) | drop-nil {A = Ty × Tm} (P.len Θ) | len-tel[] Tel σ
            | BL.IL.okBelow-[] σ l (len Tel) Tel | coneYTy-[] Tel y | ij-mapT (coneYTy Tel y) =
      S.∧-map (common Θ (p₀ Tel)) _ (TR.common-st Θ (p₀ Tel)) (λ x → x) q

    coneYArgs-st : ∀ Θ y Tel → T (cellSide pConeY Θ y Tel) → cellArgs pConeY Θ y (Tel [ σ ]tel) ≡ cellArgs pConeY Θ y Tel [ σ ]tel
    coneYArgs-st Θ y Tel q rewrite len-tel[] Tel σ = S.argsGo-[] (p₀ Tel) kCone (BLN.allComm-no σ l (Parts.Δ (p₀ Tel)) (Parts.m (p₀ Tel)))

    coneYRes-st : ∀ d Θ y Tel → T (cellSide pConeY Θ y Tel) → cellRes pConeY d Θ y (Tel [ σ ]tel) ≡ cellRes pConeY d Θ y Tel [ σ ]ty
    coneYRes-st d Θ y Tel q
      rewrite take-nil {A = Ty × Tm} (P.len Θ) | drop-nil {A = Ty × Tm} (P.len Θ) | coneYTy-[] Tel y
      with coneYTy Tel y | d
    ... | nothing | _   = refl
    ... | just t  | fwd = refl
    ... | just t  | bwd = revTy-[] t

  -- Stage 2: stage 1, the triangle and its laws.
  stage2 : CF → Bool
  stage2 (cell pTri _ _) = true
  stage2 (law _ pTri _)  = true
  stage2 f               = stage1L f

  stage2-former : ∀ f → T (stage2 f) → FormerLaws f
  stage2-former (cell pTri d Θ) _ = record
    { side-st = λ y Δ σ l q → Tri.triSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → Tri.triArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → Tri.triRes-st σ l d Θ y Δ q }
  stage2-former (law s pTri Θ) _ = record
    { side-st = λ y Δ σ l q → Tri.triSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → Tri.triArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pTri Θ y Δ (Tri.triRes-st σ l fwd Θ y Δ q) (Tri.triArgs-st σ l Θ y Δ q) }
  stage2-former (old b) p = stage1L-former (old b) p
  stage2-former (dz b)  p = stage1L-former (dz b) p
  stage2-former (law s pBeta Θ) p = stage1L-former (law s pBeta Θ) p
  stage2-former (law s pEta Θ) p = stage1L-former (law s pEta Θ) p
  stage2-former (law s pCone Θ) p = stage1L-former (law s pCone Θ) p
  stage2-former (cell pBeta _ _) ()
  stage2-former (cell pEta _ _) ()
  stage2-former (cell pCone _ _) ()
  stage2-former (cell pBetaG _ _) ()
  stage2-former (cell pConeG _ _) ()
  stage2-former (cell pUni _ _) ()
  stage2-former (cell pNatW _ _) ()
  stage2-former (cell pConeY _ _) ()
  stage2-former (cell pConeC _ _) ()
  stage2-former (cell pConeI _ _) ()
  stage2-former (cell pNatWC _ _) ()
  stage2-former (cell pNatWE _ _) ()
  stage2-former (cell pNatWB _ _) ()
  stage2-former (cell pNatWG _ _) ()
  stage2-former (cell pNatWI _ _) ()
  stage2-former (law _ pBetaG _) ()
  stage2-former (law _ pConeG _) ()
  stage2-former (law _ pUni _) ()
  stage2-former (law _ pNatW _) ()
  stage2-former (law _ pConeY _) ()
  stage2-former (law _ pConeC _) ()
  stage2-former (law _ pConeI _) ()
  stage2-former (law _ pNatWC _) ()
  stage2-former (law _ pNatWE _) ()
  stage2-former (law _ pNatWB _) ()
  stage2-former (law _ pNatWG _) ()
  stage2-former (law _ pNatWI _) ()

  stage2-laws : Laws.BinderLaws (cohSigOn base shape stage2)
  stage2-laws = lawsOn stage2 stage2-former


  -- Stage 3: stage 2, coneY and its laws.
  stage3 : CF → Bool
  stage3 (cell pConeY _ _) = true
  stage3 (law _ pConeY _)  = true
  stage3 f                 = stage2 f

  stage3-former : ∀ f → T (stage3 f) → FormerLaws f
  stage3-former (cell pConeY d Θ) _ = record
    { side-st = λ y Δ σ l q → ConeY.coneYSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → ConeY.coneYArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → ConeY.coneYRes-st σ l d Θ y Δ q }
  stage3-former (law s pConeY Θ) _ = record
    { side-st = λ y Δ σ l q → ConeY.coneYSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → ConeY.coneYArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pConeY Θ y Δ (ConeY.coneYRes-st σ l fwd Θ y Δ q) (ConeY.coneYArgs-st σ l Θ y Δ q) }
  stage3-former (old b) p = stage2-former (old b) p
  stage3-former (dz b)  p = stage2-former (dz b) p
  stage3-former (law s pBeta Θ) p = stage2-former (law s pBeta Θ) p
  stage3-former (law s pEta Θ) p = stage2-former (law s pEta Θ) p
  stage3-former (law s pCone Θ) p = stage2-former (law s pCone Θ) p
  stage3-former (law s pTri Θ) p = stage2-former (law s pTri Θ) p
  stage3-former (cell pTri d Θ) p = stage2-former (cell pTri d Θ) p
  stage3-former (cell pBeta _ _) ()
  stage3-former (cell pEta _ _) ()
  stage3-former (cell pCone _ _) ()
  stage3-former (cell pBetaG _ _) ()
  stage3-former (cell pConeG _ _) ()
  stage3-former (cell pUni _ _) ()
  stage3-former (cell pNatW _ _) ()
  stage3-former (cell pConeC _ _) ()
  stage3-former (cell pConeI _ _) ()
  stage3-former (cell pNatWC _ _) ()
  stage3-former (cell pNatWE _ _) ()
  stage3-former (cell pNatWB _ _) ()
  stage3-former (cell pNatWG _ _) ()
  stage3-former (cell pNatWI _ _) ()
  stage3-former (law _ pBetaG _) ()
  stage3-former (law _ pConeG _) ()
  stage3-former (law _ pUni _) ()
  stage3-former (law _ pNatW _) ()
  stage3-former (law _ pConeC _) ()
  stage3-former (law _ pConeI _) ()
  stage3-former (law _ pNatWC _) ()
  stage3-former (law _ pNatWE _) ()
  stage3-former (law _ pNatWB _) ()
  stage3-former (law _ pNatWG _) ()
  stage3-former (law _ pNatWI _) ()

  stage3-laws : Laws.BinderLaws (cohSigOn base shape stage3)
  stage3-laws = lawsOn stage3 stage3-former

  ----------------------------------------------------------------------
  -- coneC and coneId (cell pConeC, cell pConeI, both directions): (C3)
  -- at pt, map-only Δ.

  module ConeCI (σ : Sub) (l : LC σ) where
    private
      module S = BL.Stab σ l
      module TR = Tri σ l
      module CY = ConeY σ l
      𝕊c′ = ConstructionT.𝕊c K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
      module CL = CLM 𝕊c′ K₁
      module Cy = CyM 𝕊c′ K₁
      open CyOne 𝕊c′ using (K₁-scB)
    open CC using (Parts; partsN; common; cellSide; cellArgs; cellRes; OpSrc; fromSort; fromFree; opShapeY;
                   mapOnly; mapOnlyGo; idComp; compComp; listSub; coneCTy; coneITy; morPreG; shiftTel; revTy; take; drop; is-fwd)
    open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false) using (sorts; okBelow; allSel; bvPre; bvFrom)

    listSub-[] : ∀ n f g → (∀ j → g j ≡ f j [ σ ]tm) → listSub n g ≡ listSub n f ∘ σ
    listSub-[] zero    f g e = refl
    listSub-[] (suc n) f g e = cong₂ _,ₛ_ (listSub-[] n f g e) (e n)

    idComp-[] : ∀ Δ a j → idComp (Δ [ σ ]tel) a j ≡ idComp Δ a j [ σ ]tm
    idComp-[] Δ a j rewrite CY.opShapeY-[] Δ j with opShapeY Δ j
    ... | nothing = refl
    ... | just (fromSort i , k) = refl
    ... | just (fromFree S₀ , k) = refl

    compComp-[] : ∀ Δ a₁ a₂ a₃ ch cg j → compComp (Δ [ σ ]tel) a₁ a₂ a₃ ch cg j ≡ compComp Δ a₁ a₂ a₃ ch cg j [ σ ]tm
    compComp-[] Δ a₁ a₂ a₃ ch cg j rewrite CY.opShapeY-[] Δ j with opShapeY Δ j
    ... | nothing = refl
    ... | just (fromSort i , k) = refl
    ... | just (fromFree S₀ , k) = refl

    ij-mapOp : ∀ x → is-just (CY.mapOp x) ≡ is-just x
    ij-mapOp nothing                  = refl
    ij-mapOp (just (fromSort _ , _)) = refl
    ij-mapOp (just (fromFree _ , _)) = refl

    mapOnlyGo-[] : ∀ Δ n → mapOnlyGo (Δ [ σ ]tel) n ≡ mapOnlyGo Δ n
    mapOnlyGo-[] Δ zero    = refl
    mapOnlyGo-[] Δ (suc n)
      rewrite mapOnlyGo-[] Δ n | BL.IL.sorts-[] σ l Δ | CY.opShapeY-[] Δ n | ij-mapOp (opShapeY Δ n) = refl

    mapOnly-[] : ∀ Δ → mapOnly (Δ [ σ ]tel) ≡ mapOnly Δ
    mapOnly-[] Δ rewrite len-tel[] Δ σ = mapOnlyGo-[] Δ (len Δ)

    coneITy-[] : ∀ Δ k → coneITy (Δ [ σ ]tel) k ≡ coneITy Δ k [ σ ]ty
    coneITy-[] Δ k
      rewrite len-tel[] Δ σ
            | listSub-[] (len Δ) (idComp Δ 0) (idComp (Δ [ σ ]tel) 0) (idComp-[] Δ 0)
            | BL.IL.++-∘ σ l (bvPre (len Δ) ++ₛ bvPre (len Δ)) (listSub (len Δ) (idComp Δ 0))
            | BL.IL.++-∘ σ l (bvPre (len Δ)) (bvPre (len Δ))
            | BL.IL.bvPre-∘ σ l (len Δ) = refl

    coneCTy-[] : ∀ Δ k → coneCTy (Δ [ σ ]tel) k ≡ coneCTy Δ k [ σ ]ty
    coneCTy-[] Δ k
      rewrite len-tel[] Δ σ
            | listSub-[] (len Δ) (compComp Δ 0 (len Δ) (len Δ + len Δ) (len Δ + len Δ + len Δ) (len Δ + len Δ + len Δ + len Δ))
                         (compComp (Δ [ σ ]tel) 0 (len Δ) (len Δ + len Δ) (len Δ + len Δ + len Δ) (len Δ + len Δ + len Δ + len Δ))
                         (compComp-[] Δ 0 (len Δ) (len Δ + len Δ) (len Δ + len Δ + len Δ) (len Δ + len Δ + len Δ + len Δ))
            | BL.IL.++-∘ σ l (bvFrom 0 (len Δ) ++ₛ bvFrom (len Δ) (len Δ)) (bvFrom (len Δ + len Δ + len Δ) (len Δ))
            | BL.IL.++-∘ σ l (bvFrom (len Δ) (len Δ) ++ₛ bvFrom (len Δ + len Δ) (len Δ)) (bvFrom (len Δ + len Δ + len Δ + len Δ) (len Δ))
            | BL.IL.++-∘ σ l (bvFrom 0 (len Δ) ++ₛ bvFrom (len Δ + len Δ) (len Δ))
                             (listSub (len Δ) (compComp Δ 0 (len Δ) (len Δ + len Δ) (len Δ + len Δ + len Δ) (len Δ + len Δ + len Δ + len Δ)))
            | BL.IL.++-∘ σ l (bvFrom 0 (len Δ)) (bvFrom (len Δ) (len Δ))
            | BL.IL.++-∘ σ l (bvFrom (len Δ) (len Δ)) (bvFrom (len Δ + len Δ) (len Δ))
            | BL.IL.++-∘ σ l (bvFrom 0 (len Δ)) (bvFrom (len Δ + len Δ) (len Δ))
            | BL.IL.bvFrom-∘ σ l 0 (len Δ) | BL.IL.bvFrom-∘ σ l (len Δ) (len Δ)
            | BL.IL.bvFrom-∘ σ l (len Δ + len Δ) (len Δ) | BL.IL.bvFrom-∘ σ l (len Δ + len Δ + len Δ) (len Δ)
            | BL.IL.bvFrom-∘ σ l (len Δ + len Δ + len Δ + len Δ) (len Δ) = refl

    -- A model morphism's cylinders commute with σ.
    morDG-R : ∀ a b c n → CL.Subst.Rel σ l (Cy.datum (bvFrom a n) (bvFrom b n) allSel (λ i → bvar 0 (c + i)))
                                            (Cy.datum (bvFrom a n) (bvFrom b n) allSel (λ i → bvar 0 (c + i)))
    morDG-R a b c n = record { mmR = BL.IL.bvFrom-∘ σ l a n ; mpR = BL.IL.bvFrom-∘ σ l b n
                             ; selR = λ _ → refl ; thR = λ _ → refl }

    morPreG-[] : ∀ Δ a b c j → morPreG (Δ [ σ ]tel) a b c j ≡ morPreG Δ a b c j [ σ ]tel
    morPreG-[] Δ a b c zero = refl
    morPreG-[] Δ a b c (suc j) rewrite len-tel[] Δ σ | BL.IL.lookup-[] σ l Δ j with lookup Δ j
    ... | just A  = cong₂ _▸_ (morPreG-[] Δ a b c j)
                      (sym (CL.Subst.cylTy-[] σ l K₁-scB (morDG-R a b c (len Δ)) (bvar 0 j) A))
    ... | nothing = cong₂ _▸_ (morPreG-[] Δ a b c j)
                      (sym (CL.Subst.cylTy-[] σ l K₁-scB (morDG-R a b c (len Δ)) (bvar 0 j) ⋆))

    -- Both have no tags: their parts are the telescope itself.
    coneCSide-st : ∀ Θ y Tel → T (cellSide pConeC Θ y Tel) → T (cellSide pConeC Θ y (Tel [ σ ]tel))
    coneCSide-st Θ y Tel q
      rewrite CY.take-nil {A = Ty × Tm} (P.len Θ) | CY.drop-nil {A = Ty × Tm} (P.len Θ) | len-tel[] Tel σ
            | BL.IL.okBelow-[] σ l (len Tel) Tel | BL.IL.sorts-[] σ l Tel | mapOnlyGo-[] Tel (len Tel) =
      S.∧-map (common Θ (CY.p₀ Tel)) _ (TR.common-st Θ (CY.p₀ Tel)) (λ x → x) q
    coneISide-st : ∀ Θ y Tel → T (cellSide pConeI Θ y Tel) → T (cellSide pConeI Θ y (Tel [ σ ]tel))
    coneISide-st Θ y Tel q
      rewrite CY.take-nil {A = Ty × Tm} (P.len Θ) | CY.drop-nil {A = Ty × Tm} (P.len Θ) | len-tel[] Tel σ
            | BL.IL.okBelow-[] σ l (len Tel) Tel | BL.IL.sorts-[] σ l Tel | mapOnlyGo-[] Tel (len Tel) =
      S.∧-map (common Θ (CY.p₀ Tel)) _ (TR.common-st Θ (CY.p₀ Tel)) (λ x → x) q

    coneCArgs-st : ∀ Θ y Tel → cellArgs pConeC Θ y (Tel [ σ ]tel) ≡ cellArgs pConeC Θ y Tel [ σ ]tel
    coneCArgs-st Θ y Tel
      rewrite len-tel[] Tel σ
            | BL.IL.⧺-[] (Tel ⧺ shiftTel (len Tel) Tel ⧺ shiftTel (len Tel + len Tel) Tel
                            ⧺ morPreG Tel 0 (len Tel) (len Tel + len Tel + len Tel) (len Tel))
                         (morPreG Tel (len Tel) (len Tel + len Tel) (len Tel + len Tel + len Tel + len Tel) (len Tel)) σ
            | BL.IL.⧺-[] (Tel ⧺ shiftTel (len Tel) Tel ⧺ shiftTel (len Tel + len Tel) Tel)
                         (morPreG Tel 0 (len Tel) (len Tel + len Tel + len Tel) (len Tel)) σ
            | BL.IL.⧺-[] (Tel ⧺ shiftTel (len Tel) Tel) (shiftTel (len Tel + len Tel) Tel) σ
            | BL.IL.⧺-[] Tel (shiftTel (len Tel) Tel) σ
            | S.shiftTel-[] (len Tel) Tel | S.shiftTel-[] (len Tel + len Tel) Tel
            | morPreG-[] Tel 0 (len Tel) (len Tel + len Tel + len Tel) (len Tel)
            | morPreG-[] Tel (len Tel) (len Tel + len Tel) (len Tel + len Tel + len Tel + len Tel) (len Tel) = refl

    coneIArgs-st : ∀ Θ y Tel → cellArgs pConeI Θ y (Tel [ σ ]tel) ≡ cellArgs pConeI Θ y Tel [ σ ]tel
    coneIArgs-st Θ y Tel rewrite len-tel[] Tel σ = refl

    if-rev : ∀ d A B → A ≡ B [ σ ]ty →
             (if is-fwd d then A else revTy A) ≡ (if is-fwd d then B else revTy B) [ σ ]ty
    if-rev fwd A B e = e
    if-rev bwd A B e = trans (cong revTy e) (CY.revTy-[] B)

    coneCRes-st : ∀ d Θ y Tel → cellRes pConeC d Θ y (Tel [ σ ]tel) ≡ cellRes pConeC d Θ y Tel [ σ ]ty
    coneCRes-st d Θ y Tel rewrite CY.take-nil {A = Ty × Tm} (P.len Θ) | CY.drop-nil {A = Ty × Tm} (P.len Θ) =
      if-rev d (coneCTy (Tel [ σ ]tel) y) (coneCTy Tel y) (coneCTy-[] Tel y)

    coneIRes-st : ∀ d Θ y Tel → cellRes pConeI d Θ y (Tel [ σ ]tel) ≡ cellRes pConeI d Θ y Tel [ σ ]ty
    coneIRes-st d Θ y Tel rewrite CY.take-nil {A = Ty × Tm} (P.len Θ) | CY.drop-nil {A = Ty × Tm} (P.len Θ) =
      if-rev d (coneITy (Tel [ σ ]tel) y) (coneITy Tel y) (coneITy-[] Tel y)

  -- Stage 4: stage 3, coneC, coneId and their laws.
  stage4 : CF → Bool
  stage4 (cell pConeC _ _) = true
  stage4 (law _ pConeC _)  = true
  stage4 (cell pConeI _ _) = true
  stage4 (law _ pConeI _)  = true
  stage4 f                 = stage3 f

  stage4-former : ∀ f → T (stage4 f) → FormerLaws f
  stage4-former (cell pConeC d Θ) _ = record
    { side-st = λ y Δ σ l q → ConeCI.coneCSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → ConeCI.coneCArgs-st σ l Θ y Δ
    ; res-st  = λ y Δ σ l q → ConeCI.coneCRes-st σ l d Θ y Δ }
  stage4-former (law s pConeC Θ) _ = record
    { side-st = λ y Δ σ l q → ConeCI.coneCSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → ConeCI.coneCArgs-st σ l Θ y Δ
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pConeC Θ y Δ (ConeCI.coneCRes-st σ l fwd Θ y Δ) (ConeCI.coneCArgs-st σ l Θ y Δ) }
  stage4-former (cell pConeI d Θ) _ = record
    { side-st = λ y Δ σ l q → ConeCI.coneISide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → ConeCI.coneIArgs-st σ l Θ y Δ
    ; res-st  = λ y Δ σ l q → ConeCI.coneIRes-st σ l d Θ y Δ }
  stage4-former (law s pConeI Θ) _ = record
    { side-st = λ y Δ σ l q → ConeCI.coneISide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → ConeCI.coneIArgs-st σ l Θ y Δ
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pConeI Θ y Δ (ConeCI.coneIRes-st σ l fwd Θ y Δ) (ConeCI.coneIArgs-st σ l Θ y Δ) }
  stage4-former (old b) p = stage3-former (old b) p
  stage4-former (dz b)  p = stage3-former (dz b) p
  stage4-former (law s pBeta Θ) p = stage3-former (law s pBeta Θ) p
  stage4-former (law s pEta Θ) p = stage3-former (law s pEta Θ) p
  stage4-former (law s pCone Θ) p = stage3-former (law s pCone Θ) p
  stage4-former (law s pTri Θ) p = stage3-former (law s pTri Θ) p
  stage4-former (law s pConeY Θ) p = stage3-former (law s pConeY Θ) p
  stage4-former (cell pTri d Θ) p = stage3-former (cell pTri d Θ) p
  stage4-former (cell pConeY d Θ) p = stage3-former (cell pConeY d Θ) p
  stage4-former (cell pBeta _ _) ()
  stage4-former (cell pEta _ _) ()
  stage4-former (cell pCone _ _) ()
  stage4-former (cell pBetaG _ _) ()
  stage4-former (cell pConeG _ _) ()
  stage4-former (cell pUni _ _) ()
  stage4-former (cell pNatW _ _) ()
  stage4-former (cell pNatWC _ _) ()
  stage4-former (cell pNatWE _ _) ()
  stage4-former (cell pNatWB _ _) ()
  stage4-former (cell pNatWG _ _) ()
  stage4-former (cell pNatWI _ _) ()
  stage4-former (law _ pBetaG _) ()
  stage4-former (law _ pConeG _) ()
  stage4-former (law _ pUni _) ()
  stage4-former (law _ pNatW _) ()
  stage4-former (law _ pNatWC _) ()
  stage4-former (law _ pNatWE _) ()
  stage4-former (law _ pNatWB _) ()
  stage4-former (law _ pNatWG _) ()
  stage4-former (law _ pNatWI _) ()

  stage4-laws : Laws.BinderLaws (cohSigOn base shape stage4)
  stage4-laws = lawsOn stage4 stage4-former

  ----------------------------------------------------------------------
  -- natW and its compatibilities (cell pNatW, pNatWB, pNatWC, pNatWE,
  -- both directions): (C1) at pt.

  module NatW (σ : Sub) (l : LC σ) where
    private
      module S = BL.Stab σ l
      module TR = Tri σ l
      module CY = ConeY σ l
    open CC using (Parts; partsN; common; cellSide; cellArgs; cellRes; side; dropR; headOrT; wOK; allTm; lengthL)
    open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false) using (mTm)
    open CLs.ComprehensionLawsGen K CF _==K_ ==K-sound ==K-refl _==CF_ ==CF-sound ==CF-refl (old (brep kAll badΘ))
      using (==Tm-[])
    open Equality _==K_ ==K-sound _==CF_ ==CF-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_)

    nf5 : ∀ a b c d e → T (a ∧ b ∧ c ∧ d ∧ false ∧ e) → ⊥
    nf5 true true true true e ()
    nf5 true true true false e ()
    nf5 true true false d e ()
    nf5 true false c d e ()
    nf5 false b c d e ()

    headOrT-[] : ∀ ts → T (0 <ℕ lengthL ts) → headOrT (S.mapT ts) ≡ headOrT ts [ σ ]tm
    headOrT-[] (t ∷ ts) _ = refl

    -- At pt, θ has one entry.
    θ-ne : ∀ Θ Tel {p} → T (isPt Θ) → partsN (P.len Θ) (P.len Θ + 4) Tel ≡ just p → T (0 <ℕ lengthL (Parts.θs p))
    θ-ne Θ Tel pt e =
      subst (λ k → T (0 <ℕ k)) (sym (trans (TR.partsN-θlen (P.len Θ) (P.len Θ + 4) Tel (S.le-+ (P.len Θ) 4) e)
                                           (S.isPt-len Θ pt))) tt

    -- natW's side (natW and natWB).
    natSide : ∀ Θ y Tel p → partsN (P.len Θ) (P.len Θ + 4) Tel ≡ just p → ∀ W A AW′ W′ Ag g →
      T (isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kLam Θ) 0 (dropR 2 Tel) ∧
         (A ≈Ty arr ⋆ W (headOrT (Parts.θs p))) ∧
         wOK (Parts.m p) (AW′ , W′) ∧ (Ag ≈Ty arr ⋆ W′ W) ∧ not (mTm 0 g)) →
      T (isPt Θ ∧ (y ==ℕ 0) ∧ side (brep kLam Θ) 0 (dropR 2 (Tel [ σ ]tel)) ∧
         ((A [ σ ]ty) ≈Ty arr ⋆ (W [ σ ]tm) (headOrT (S.mapT (Parts.θs p)))) ∧
         wOK (Parts.m p) ((AW′ [ σ ]ty) , (W′ [ σ ]tm)) ∧ ((Ag [ σ ]ty) ≈Ty arr ⋆ (W′ [ σ ]tm) (W [ σ ]tm)) ∧
         not (mTm 0 (g [ σ ]tm)))
    natSide Θ y Tel p e W A AW′ W′ Ag g q
      rewrite S.dropR-[] 2 Tel | BL.IL.mTm-[] σ l 0 g
            | headOrT-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) q) e) =
      S.∧-map (isPt Θ) _ (λ x → x)
       (S.∧-map (y ==ℕ 0) _ (λ x → x)
        (S.∧-map (side (brep kLam Θ) 0 (dropR 2 Tel)) _ (S.side-stable (brep kLam Θ) 0 (dropR 2 Tel))
         (S.∧-map (A ≈Ty arr ⋆ W (headOrT (Parts.θs p))) _ (S.≈-[] {A} {arr ⋆ W (headOrT (Parts.θs p))})
          (S.∧-map (wOK (Parts.m p) (AW′ , W′)) _ (S.wOK-stable (Parts.m p) (AW′ , W′))
           (S.∧-map (Ag ≈Ty arr ⋆ W′ W) _ (S.≈-[] {Ag} {arr ⋆ W′ W}) (λ x → x)))))) q

    natWSide-st : ∀ Θ y Tel → T (cellSide pNatW Θ y Tel) → T (cellSide pNatW Θ y (Tel [ σ ]tel))
    natWSide-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] =
      S.∧-map (common Θ p) _ (TR.common-st Θ p) (natSide Θ y Tel p e W A AW′ W′ Ag g) q
    ...   | [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWBSide-st : ∀ Θ y Tel → T (cellSide pNatWB Θ y Tel) → T (cellSide pNatWB Θ y (Tel [ σ ]tel))
    natWBSide-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] =
      S.∧-map (common Θ p) _ (TR.common-st Θ p) (natSide Θ y Tel p e W A AW′ W′ Ag g) q
    ...   | [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWCSide-st : ∀ Θ y Tel → T (cellSide pNatWC Θ y Tel) → T (cellSide pNatWC Θ y (Tel [ σ ]tel))
    natWCSide-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (arr (arr ⋆ W₀ T₀) a b , α) ∷ (AW′ , W′) ∷ (Ag , g) ∷ []
      rewrite S.dropR-[] 2 Tel | BL.IL.mTm-[] σ l 0 g
            | headOrT-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) =
      S.∧-map (common Θ p) _ (TR.common-st Θ p)
       (S.∧-map (isPt Θ) _ (λ x → x)
        (S.∧-map (y ==ℕ 0) _ (λ x → x)
         (S.∧-map (side (brep kLam Θ) 0 (dropR 2 Tel)) _ (S.side-stable (brep kLam Θ) 0 (dropR 2 Tel))
          (S.∧-map ((W₀ ≈Tm W) ∧ (T₀ ≈Tm headOrT (Parts.θs p))) _
             (S.∧-map (W₀ ≈Tm W) _ (==Tm-[] W₀ W σ) (==Tm-[] T₀ (headOrT (Parts.θs p)) σ))
           (S.∧-map (wOK (Parts.m p) (AW′ , W′)) _ (S.wOK-stable (Parts.m p) (AW′ , W′))
            (S.∧-map (Ag ≈Ty arr ⋆ W′ W) _ (S.≈-[] {Ag} {arr ⋆ W′ W}) (λ x → x))))))) q
    ...   | (A₀ , W) ∷ (⋆ , α) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] =
      ⊥-elim (nf5 (common Θ p) (isPt Θ) (y ==ℕ 0) (side (brep kLam Θ) 0 (dropR 2 Tel)) true q)
    ...   | (A₀ , W) ∷ (arr ⋆ _ _ , α) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] =
      ⊥-elim (nf5 (common Θ p) (isPt Θ) (y ==ℕ 0) (side (brep kLam Θ) 0 (dropR 2 Tel)) true q)
    ...   | (A₀ , W) ∷ (arr (arr (arr _ _ _) _ _) _ _ , α) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] =
      ⊥-elim (nf5 (common Θ p) (isPt Θ) (y ==ℕ 0) (side (brep kLam Θ) 0 (dropR 2 Tel)) true q)
    ...   | [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)


    natWESide-st : ∀ Θ y Tel → T (cellSide pNatWE Θ y Tel) → T (cellSide pNatWE Θ y (Tel [ σ ]tel))
    natWESide-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (Af , f) ∷ (AW′ , W′) ∷ (Ag , g) ∷ []
      rewrite S.dropR-[] 2 Tel | BL.IL.mTm-[] σ l 0 g =
      S.∧-map (common Θ p) _ (TR.common-st Θ p)
       (S.∧-map (isPt Θ) _ (λ x → x)
        (S.∧-map (y ==ℕ 0) _ (λ x → x)
         (S.∧-map (side (brep kEta Θ) 0 (dropR 2 Tel)) _ (S.side-stable (brep kEta Θ) 0 (dropR 2 Tel))
          (S.∧-map (Af ≈Ty arr ⋆ W (allTm Θ (Parts.Tθ p))) _ (S.≈-[] {Af} {arr ⋆ W (allTm Θ (Parts.Tθ p))})
           (S.∧-map (wOK (Parts.m p) (AW′ , W′)) _ (S.wOK-stable (Parts.m p) (AW′ , W′))
            (S.∧-map (Ag ≈Ty arr ⋆ W′ W) _ (S.≈-[] {Ag} {arr ⋆ W′ W}) (λ x → x))))))) q
    ...   | [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWArgs-st : ∀ Θ y Tel → T (cellSide pNatW Θ y Tel) → cellArgs pNatW Θ y (Tel [ σ ]tel) ≡ cellArgs pNatW Θ y Tel [ σ ]tel
    natWArgs-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e = refl

    natWBArgs-st : ∀ Θ y Tel → T (cellSide pNatWB Θ y Tel) → cellArgs pNatWB Θ y (Tel [ σ ]tel) ≡ cellArgs pNatWB Θ y Tel [ σ ]tel
    natWBArgs-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e = refl

    natWCArgs-st : ∀ Θ y Tel → T (cellSide pNatWC Θ y Tel) → cellArgs pNatWC Θ y (Tel [ σ ]tel) ≡ cellArgs pNatWC Θ y Tel [ σ ]tel
    natWCArgs-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e = refl

    natWEArgs-st : ∀ Θ y Tel → T (cellSide pNatWE Θ y Tel) → cellArgs pNatWE Θ y (Tel [ σ ]tel) ≡ cellArgs pNatWE Θ y Tel [ σ ]tel
    natWEArgs-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e = refl

    natWRes-st : ∀ d Θ y Tel → T (cellSide pNatW Θ y Tel) → cellRes pNatW d Θ y (Tel [ σ ]tel) ≡ cellRes pNatW d Θ y Tel [ σ ]ty
    natWRes-st d Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] with d
    ...     | fwd rewrite TR.nthTm-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) = refl
    ...     | bwd rewrite TR.nthTm-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) = refl
    natWRes-st d Θ y Tel q | just p | [] = ⊥-elim (r∧ (common Θ p) q)
    natWRes-st d Θ y Tel q | just p | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWRes-st d Θ y Tel q | just p | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWBRes-st : ∀ d Θ y Tel → T (cellSide pNatWB Θ y Tel) → cellRes pNatWB d Θ y (Tel [ σ ]tel) ≡ cellRes pNatWB d Θ y Tel [ σ ]ty
    natWBRes-st d Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] with d
    ...     | fwd rewrite TR.nthTm-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) | BL.IL.bvPre-∘ σ l (Parts.m p) = refl
    ...     | bwd rewrite TR.nthTm-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) | BL.IL.bvPre-∘ σ l (Parts.m p) = refl
    natWBRes-st d Θ y Tel q | just p | [] = ⊥-elim (r∧ (common Θ p) q)
    natWBRes-st d Θ y Tel q | just p | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWBRes-st d Θ y Tel q | just p | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWBRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWBRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWERes-st : ∀ d Θ y Tel → T (cellSide pNatWE Θ y Tel) → cellRes pNatWE d Θ y (Tel [ σ ]tel) ≡ cellRes pNatWE d Θ y Tel [ σ ]ty
    natWERes-st d Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] with d
    ...     | fwd rewrite TR.nthTm-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) | BL.IL.bvPre-∘ σ l (Parts.m p) = refl
    ...     | bwd rewrite TR.nthTm-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) | BL.IL.bvPre-∘ σ l (Parts.m p) = refl
    natWERes-st d Θ y Tel q | just p | [] = ⊥-elim (r∧ (common Θ p) q)
    natWERes-st d Θ y Tel q | just p | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWERes-st d Θ y Tel q | just p | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWERes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWERes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWCRes-st : ∀ d Θ y Tel → T (cellSide pNatWC Θ y Tel) → cellRes pNatWC d Θ y (Tel [ σ ]tel) ≡ cellRes pNatWC d Θ y Tel [ σ ]ty
    natWCRes-st d Θ y Tel q with partsN (P.len Θ) (P.len Θ + 4) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 4) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (arr C₀ c c′ , α) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] with d
    ...     | fwd rewrite TR.nthTm-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) = refl
    ...     | bwd rewrite TR.nthTm-[] (Parts.θs p) (θ-ne Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) = refl
    natWCRes-st d Θ y Tel q | just p | (A₀ , W) ∷ (⋆ , α) ∷ (AW′ , W′) ∷ (Ag , g) ∷ [] = refl
    natWCRes-st d Θ y Tel q | just p | [] = ⊥-elim (r∧ (common Θ p) q)
    natWCRes-st d Θ y Tel q | just p | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWCRes-st d Θ y Tel q | just p | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWCRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWCRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    θ-neK : ∀ k Θ Tel {p} → T (isPt Θ) → partsN (P.len Θ) (P.len Θ + k) Tel ≡ just p → T (0 <ℕ lengthL (Parts.θs p))
    θ-neK k Θ Tel pt e =
      subst (λ j → T (0 <ℕ j)) (sym (trans (TR.partsN-θlen (P.len Θ) (P.len Θ + k) Tel (S.le-+ (P.len Θ) k) e)
                                           (S.isPt-len Θ pt))) tt

    -- natW coherent with composition (natWG) and identities (natWI) in g.
    natWGSide-st : ∀ Θ y Tel → T (cellSide pNatWG Θ y Tel) → T (cellSide pNatWG Θ y (Tel [ σ ]tel))
    natWGSide-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 6) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 6) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ (AW″ , W″) ∷ (Ah , h) ∷ []
      rewrite S.dropR-[] 4 Tel | BL.IL.mTm-[] σ l 0 g | BL.IL.mTm-[] σ l 0 h
            | headOrT-[] (Parts.θs p) (θ-neK 6 Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) =
      S.∧-map (common Θ p) _ (TR.common-st Θ p)
       (S.∧-map (isPt Θ) _ (λ x → x)
        (S.∧-map (y ==ℕ 0) _ (λ x → x)
         (S.∧-map (side (brep kLam Θ) 0 (dropR 4 Tel)) _ (S.side-stable (brep kLam Θ) 0 (dropR 4 Tel))
          (S.∧-map (A ≈Ty arr ⋆ W (headOrT (Parts.θs p))) _ (S.≈-[] {A} {arr ⋆ W (headOrT (Parts.θs p))})
           (S.∧-map (wOK (Parts.m p) (AW′ , W′)) _ (S.wOK-stable (Parts.m p) (AW′ , W′))
            (S.∧-map (Ag ≈Ty arr ⋆ W′ W) _ (S.≈-[] {Ag} {arr ⋆ W′ W})
             (S.∧-map (not (mTm 0 g)) _ (λ x → x)
              (S.∧-map (wOK (Parts.m p) (AW″ , W″)) _ (S.wOK-stable (Parts.m p) (AW″ , W″))
               (S.∧-map (Ah ≈Ty arr ⋆ W″ W′) _ (S.≈-[] {Ah} {arr ⋆ W″ W′}) (λ x → x)))))))))) q
    ...   | [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWISide-st : ∀ Θ y Tel → T (cellSide pNatWI Θ y Tel) → T (cellSide pNatWI Θ y (Tel [ σ ]tel))
    natWISide-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 2) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 2) Tel e with Parts.rest p
    ...   | (AW , W) ∷ (A , c) ∷ []
      rewrite headOrT-[] (Parts.θs p) (θ-neK 2 Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) =
      S.∧-map (common Θ p) _ (TR.common-st Θ p)
       (S.∧-map (isPt Θ) _ (λ x → x)
        (S.∧-map (y ==ℕ 0) _ (λ x → x)
         (S.∧-map (side (brep kLam Θ) 0 Tel) _ (S.side-stable (brep kLam Θ) 0 Tel)
          (S.∧-map (A ≈Ty arr ⋆ W (headOrT (Parts.θs p))) _ (S.≈-[] {A} {arr ⋆ W (headOrT (Parts.θs p))})
           (S.∧-map (wOK (Parts.m p) (AW , W)) _ (S.wOK-stable (Parts.m p) (AW , W))
             (subst (λ b → T (not b)) (sym (BL.IL.mTm-[] σ l 0 W)))))))) q
    ...   | [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    ...   | _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWGArgs-st : ∀ Θ y Tel → T (cellSide pNatWG Θ y Tel) → cellArgs pNatWG Θ y (Tel [ σ ]tel) ≡ cellArgs pNatWG Θ y Tel [ σ ]tel
    natWGArgs-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 6) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 6) Tel e = refl

    natWIArgs-st : ∀ Θ y Tel → T (cellSide pNatWI Θ y Tel) → cellArgs pNatWI Θ y (Tel [ σ ]tel) ≡ cellArgs pNatWI Θ y Tel [ σ ]tel
    natWIArgs-st Θ y Tel q with partsN (P.len Θ) (P.len Θ + 2) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 2) Tel e = refl

    natWGRes-st : ∀ d Θ y Tel → T (cellSide pNatWG Θ y Tel) → cellRes pNatWG d Θ y (Tel [ σ ]tel) ≡ cellRes pNatWG d Θ y Tel [ σ ]ty
    natWGRes-st d Θ y Tel q with partsN (P.len Θ) (P.len Θ + 6) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 6) Tel e with Parts.rest p
    ...   | (A₀ , W) ∷ (A , c) ∷ (AW′ , W′) ∷ (Ag , g) ∷ (AW″ , W″) ∷ (Ah , h) ∷ [] with d
    ...     | fwd rewrite TR.nthTm-[] (Parts.θs p) (θ-neK 6 Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) = refl
    ...     | bwd rewrite TR.nthTm-[] (Parts.θs p) (θ-neK 6 Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) = refl
    natWGRes-st d Θ y Tel q | just p | [] = ⊥-elim (r∧ (common Θ p) q)
    natWGRes-st d Θ y Tel q | just p | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWGRes-st d Θ y Tel q | just p | _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWGRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWGRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWGRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWGRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

    natWIRes-st : ∀ d Θ y Tel → T (cellSide pNatWI Θ y Tel) → cellRes pNatWI d Θ y (Tel [ σ ]tel) ≡ cellRes pNatWI d Θ y Tel [ σ ]ty
    natWIRes-st d Θ y Tel q with partsN (P.len Θ) (P.len Θ + 2) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ + 2) Tel e with Parts.rest p
    ...   | (AW , W) ∷ (A , c) ∷ [] with d
    ...     | fwd rewrite TR.nthTm-[] (Parts.θs p) (θ-neK 2 Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) = refl
    ...     | bwd rewrite TR.nthTm-[] (Parts.θs p) (θ-neK 2 Θ Tel (l∧ (isPt Θ) (r∧ (common Θ p) q)) e) = refl
    natWIRes-st d Θ y Tel q | just p | [] = ⊥-elim (r∧ (common Θ p) q)
    natWIRes-st d Θ y Tel q | just p | _ ∷ [] = ⊥-elim (r∧ (common Θ p) q)
    natWIRes-st d Θ y Tel q | just p | _ ∷ _ ∷ _ ∷ _ = ⊥-elim (r∧ (common Θ p) q)

  -- Stage 5: stage 4, natW, its compatibilities and their laws.
  stage5 : CF → Bool
  stage5 (cell pNatW _ _)  = true
  stage5 (law _ pNatW _)   = true
  stage5 (cell pNatWB _ _) = true
  stage5 (cell pNatWG _ _) = true
  stage5 (cell pNatWI _ _) = true
  stage5 (law _ pNatWB _)  = true
  stage5 (law _ pNatWG _)  = true
  stage5 (law _ pNatWI _)  = true
  stage5 (cell pNatWC _ _) = true
  stage5 (law _ pNatWC _)  = true
  stage5 (cell pNatWE _ _) = true
  stage5 (law _ pNatWE _)  = true
  stage5 f                 = stage4 f

  stage5-former : ∀ f → T (stage5 f) → FormerLaws f
  stage5-former (cell pNatW d Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → NatW.natWRes-st σ l d Θ y Δ q }
  stage5-former (law s pNatW Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pNatW Θ y Δ (NatW.natWRes-st σ l fwd Θ y Δ q) (NatW.natWArgs-st σ l Θ y Δ q) }
  stage5-former (cell pNatWB d Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWBSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWBArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → NatW.natWBRes-st σ l d Θ y Δ q }
  stage5-former (law s pNatWB Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWBSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWBArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pNatWB Θ y Δ (NatW.natWBRes-st σ l fwd Θ y Δ q) (NatW.natWBArgs-st σ l Θ y Δ q) }
  stage5-former (cell pNatWC d Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWCSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWCArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → NatW.natWCRes-st σ l d Θ y Δ q }
  stage5-former (law s pNatWC Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWCSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWCArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pNatWC Θ y Δ (NatW.natWCRes-st σ l fwd Θ y Δ q) (NatW.natWCArgs-st σ l Θ y Δ q) }
  stage5-former (cell pNatWE d Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWESide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWEArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → NatW.natWERes-st σ l d Θ y Δ q }
  stage5-former (law s pNatWE Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWESide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWEArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pNatWE Θ y Δ (NatW.natWERes-st σ l fwd Θ y Δ q) (NatW.natWEArgs-st σ l Θ y Δ q) }
  stage5-former (cell pNatWG d Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWGSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWGArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → NatW.natWGRes-st σ l d Θ y Δ q }
  stage5-former (law s pNatWG Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWGSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWGArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pNatWG Θ y Δ (NatW.natWGRes-st σ l fwd Θ y Δ q) (NatW.natWGArgs-st σ l Θ y Δ q) }
  stage5-former (cell pNatWI d Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWISide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWIArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → NatW.natWIRes-st σ l d Θ y Δ q }
  stage5-former (law s pNatWI Θ) _ = record
    { side-st = λ y Δ σ l q → NatW.natWISide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → NatW.natWIArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pNatWI Θ y Δ (NatW.natWIRes-st σ l fwd Θ y Δ q) (NatW.natWIArgs-st σ l Θ y Δ q) }
  stage5-former (old b) p = stage4-former (old b) p
  stage5-former (dz b)  p = stage4-former (dz b) p
  stage5-former (law s pBeta Θ) p = stage4-former (law s pBeta Θ) p
  stage5-former (law s pEta Θ) p = stage4-former (law s pEta Θ) p
  stage5-former (law s pCone Θ) p = stage4-former (law s pCone Θ) p
  stage5-former (law s pTri Θ) p = stage4-former (law s pTri Θ) p
  stage5-former (law s pConeY Θ) p = stage4-former (law s pConeY Θ) p
  stage5-former (law s pConeC Θ) p = stage4-former (law s pConeC Θ) p
  stage5-former (law s pConeI Θ) p = stage4-former (law s pConeI Θ) p
  stage5-former (cell pTri d Θ) p = stage4-former (cell pTri d Θ) p
  stage5-former (cell pConeY d Θ) p = stage4-former (cell pConeY d Θ) p
  stage5-former (cell pConeC d Θ) p = stage4-former (cell pConeC d Θ) p
  stage5-former (cell pConeI d Θ) p = stage4-former (cell pConeI d Θ) p
  stage5-former (cell pBeta _ _) ()
  stage5-former (cell pEta _ _) ()
  stage5-former (cell pCone _ _) ()
  stage5-former (cell pBetaG _ _) ()
  stage5-former (cell pConeG _ _) ()
  stage5-former (cell pUni _ _) ()
  stage5-former (law _ pBetaG _) ()
  stage5-former (law _ pConeG _) ()
  stage5-former (law _ pUni _) ()

  stage5-laws : Laws.BinderLaws (cohSigOn base shape stage5)
  stage5-laws = lawsOn stage5 stage5-former

  ----------------------------------------------------------------------
  -- βG (cell pBetaG, both directions): β at general Θ.

  module BetaG (σ : Sub) (l : LC σ) where
    private
      module S = BL.Stab σ l
      module TR = Tri σ l
      module CY = ConeY σ l
      𝕊c′ = ConstructionT.𝕊c K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
      module CL = CLM 𝕊c′ K₁
      module Cy = CyM 𝕊c′ K₁
      open CyOne 𝕊c′ using (K₁-scB)
    open CC using (Parts; partsN; common; cellSide; cellArgs; cellRes; side; untagAll; lastN; take; drop; mapL;
                   lengthL; allTm; revTy; coneEntry; compTy; legPos; legs; lamTags; lamTm; N; headW; βD; shapeOK)
    open import CaTTExp.Binder.LimHeads using (module PureEmb)
    open PureEmb K CF using (peTy)
    open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false) using (bvPre; ⟪_⟫)

    lenₛ-bvPre : ∀ m → lenₛ (bvPre m) ≡ m
    lenₛ-bvPre zero    = refl
    lenₛ-bvPre (suc m) = cong suc (lenₛ-bvPre m)

    -- Entries of the cone context mention no parameter.
    coneEntry-[] : ∀ Θ i → T (shapeOK Θ) → coneEntry Θ i [ σ ]ty ≡ coneEntry Θ i
    coneEntry-[] Θ i ok with shape Θ
    ... | nothing = refl
    ... | just Kc with P.lookup Kc i in el
    ...   | nothing = refl
    ...   | just A  =
      trans (assoc-ty (peTy A) (bvPre i) σ
               (subst (λ n → T (scTy? n (peTy A))) (sym (lenₛ-bvPre i))
                      (BL.sc-peTy i A (BL.lookup-sc (BL.checkCtx-ok Kc (l∧ (is-just (P.checkCtx Kc)) (r∧ (is-just (P.checkCtx Θ)) ok))) el))))
            (cong (peTy A [_]ty) (BL.IL.bvPre-∘ σ l i))

    length-drop : ∀ {A : Set} k (xs : List A) → lengthL (drop k xs) ≡ lengthL xs ∸ k
    length-drop zero    xs       = refl
    length-drop (suc k) []       = refl
    length-drop (suc k) (x ∷ xs) = length-drop k xs

    +∸ : ∀ n k → (n + k) ∸ n ≡ k
    +∸ zero    k = refl
    +∸ (suc n) k = +∸ n k

    partsN-restlen : ∀ nθ n Tel {p} → partsN nθ n Tel ≡ just p → lengthL (Parts.rest p) ≡ n ∸ nθ
    partsN-restlen nθ n Tel e with n <ℕ suc (len Tel) in q
    ... | true with untagAll (lastN n Tel) in r
    partsN-restlen nθ n Tel refl | true | just ts =
      trans (length-drop nθ ts)
            (cong (_∸ nθ) (trans (S.untagAll-len (lastN n Tel) r) (S.lengthL-lastN n Tel (subst T (sym q) tt))))

    rest-ne : ∀ Θ Tel {p} → partsN (P.len Θ) (lamTags Θ) Tel ≡ just p → T (0 <ℕ lengthL (Parts.rest p))
    rest-ne Θ Tel e =
      subst (λ k → T (0 <ℕ k)) (sym (trans (partsN-restlen (P.len Θ) (lamTags Θ) Tel e) (+∸ (P.len Θ) (suc (N Θ))))) tt

    headW-[] : ∀ rs → T (0 <ℕ lengthL rs) → headW (S.mapP rs) ≡ headW rs [ σ ]tm
    headW-[] ((_ , w) ∷ rs) _ = refl

    snds-[] : ∀ rs → mapL snd (S.mapP rs) ≡ S.mapT (mapL snd rs)
    snds-[] []             = refl
    snds-[] ((A , t) ∷ rs) = cong (t [ σ ]tm ∷_) (snds-[] rs)

    if-tm : ∀ (b : Bool) (x y : Tm) → (if b then x else y) [ σ ]tm ≡ (if b then (x [ σ ]tm) else (y [ σ ]tm))
    if-tm true  x y = refl
    if-tm false x y = refl

    βD-R : ∀ Θ Tel p → partsN (P.len Θ) (lamTags Θ) Tel ≡ just p →
           CL.Subst.Rel σ l (βD Θ Tel p) (βD Θ (Tel [ σ ]tel) (S.mapParts p))
    βD-R Θ Tel p e = record
      { mmR  = trans (S.⟪⟫-∘ (Parts.θs p ++ (headW (Parts.rest p) ∷ mapL snd (drop 1 (Parts.rest p)))))
                 (cong ⟪_⟫ (trans (BL.map-++ (_[ σ ]tm) (Parts.θs p) _)
                   (cong (S.mapT (Parts.θs p) ++_)
                     (cong₂ _∷_ (sym (headW-[] (Parts.rest p) (rest-ne Θ Tel e)))
                       (sym (trans (cong (mapL snd) (sym (BL.map-drop S.sP 1 (Parts.rest p))))
                                   (snds-[] (drop 1 (Parts.rest p)))))))))
      ; mpR  = trans (S.⟪⟫-∘ (Parts.θs p ++ (allTm Θ (Parts.Tθ p) ∷ legs Θ (Parts.Tθ p) (bvPre (Parts.m p)))))
                 (cong ⟪_⟫ (trans (BL.map-++ (_[ σ ]tm) (Parts.θs p) _)
                   (cong (λ ls → S.mapT (Parts.θs p) ++ (allTm Θ (Parts.Tθ p [ σ ]tel) ∷ ls))
                     (sym (S.legsBelow-[] Θ (Parts.Tθ p) (N Θ) (bvPre (Parts.m p)) (BL.IL.bvPre-∘ σ l (Parts.m p)))))))
      ; selR = λ _ → refl
      ; thR  = λ i → trans (if-tm (i ==ℕ P.len Θ) _ _) (th i) }
      where
      th : ∀ i → (if i ==ℕ P.len Θ then lamTm Θ Tel [ σ ]tm
                  else (bnd (cell pBetaG bwd Θ) (i ∸ suc (P.len Θ)) Tel (bvPre (Parts.m p)) [ σ ]tm))
                 ≡ (if i ==ℕ P.len Θ then lamTm Θ (Tel [ σ ]tel)
                    else bnd (cell pBetaG bwd Θ) (i ∸ suc (P.len Θ)) (Tel [ σ ]tel) (bvPre (Parts.m p)))
      th i with i ==ℕ P.len Θ
      ... | true  = refl
      ... | false = cong (bnd (cell pBetaG bwd Θ) (i ∸ suc (P.len Θ)) (Tel [ σ ]tel)) (BL.IL.bvPre-∘ σ l (Parts.m p))

    compTy-[] : ∀ D D′ Θ g → CL.Subst.Rel σ l D D′ → T (shapeOK Θ) → compTy D′ Θ g ≡ compTy D Θ g [ σ ]ty
    compTy-[] D D′ Θ g R ok =
      sym (trans (CL.Subst.cylTy-[] σ l K₁-scB R (bvar 0 (legPos Θ g)) (coneEntry Θ (legPos Θ g)))
                 (cong (Cy.cylTy D′ (bvar 0 (legPos Θ g))) (coneEntry-[] Θ (legPos Θ g) ok)))

    βGSide-st : ∀ Θ y Tel → T (cellSide pBetaG Θ y Tel) → T (cellSide pBetaG Θ y (Tel [ σ ]tel))
    βGSide-st Θ y Tel q with partsN (P.len Θ) (lamTags Θ) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (lamTags Θ) Tel e =
      S.∧-map (common Θ p) _ (TR.common-st Θ p)
        (S.∧-map (side (brep kLam Θ) 0 Tel) _ (S.side-stable (brep kLam Θ) 0 Tel) (λ x → x)) q

    βGArgs-st : ∀ Θ y Tel → T (cellSide pBetaG Θ y Tel) → cellArgs pBetaG Θ y (Tel [ σ ]tel) ≡ cellArgs pBetaG Θ y Tel [ σ ]tel
    βGArgs-st Θ y Tel q with partsN (P.len Θ) (lamTags Θ) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (lamTags Θ) Tel e = refl

    βGRes-st : ∀ d Θ y Tel → T (cellSide pBetaG Θ y Tel) → cellRes pBetaG d Θ y (Tel [ σ ]tel) ≡ cellRes pBetaG d Θ y Tel [ σ ]ty
    βGRes-st d Θ y Tel q with partsN (P.len Θ) (lamTags Θ) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (lamTags Θ) Tel e with d
    ...   | bwd = compTy-[] (βD Θ Tel p) (βD Θ (Tel [ σ ]tel) (S.mapParts p)) Θ y (βD-R Θ Tel p e)
                    (l∧ (shapeOK Θ) (l∧ (common Θ p) q))
    ...   | fwd = trans (cong revTy (compTy-[] (βD Θ Tel p) (βD Θ (Tel [ σ ]tel) (S.mapParts p)) Θ y (βD-R Θ Tel p e)
                                        (l∧ (shapeOK Θ) (l∧ (common Θ p) q))))
                        (CY.revTy-[] (compTy (βD Θ Tel p) Θ y))

  -- Stage 6: stage 5, βG and its laws.
  stage6 : CF → Bool
  stage6 (cell pBetaG _ _) = true
  stage6 (law _ pBetaG _)  = true
  stage6 f                 = stage5 f

  stage6-former : ∀ f → T (stage6 f) → FormerLaws f
  stage6-former (cell pBetaG d Θ) _ = record
    { side-st = λ y Δ σ l q → BetaG.βGSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → BetaG.βGArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → BetaG.βGRes-st σ l d Θ y Δ q }
  stage6-former (law s pBetaG Θ) _ = record
    { side-st = λ y Δ σ l q → BetaG.βGSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → BetaG.βGArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pBetaG Θ y Δ (BetaG.βGRes-st σ l fwd Θ y Δ q) (BetaG.βGArgs-st σ l Θ y Δ q) }
  stage6-former (old b) p = stage5-former (old b) p
  stage6-former (dz b)  p = stage5-former (dz b) p
  stage6-former (law s pBeta Θ) p = stage5-former (law s pBeta Θ) p
  stage6-former (law s pEta Θ) p = stage5-former (law s pEta Θ) p
  stage6-former (law s pCone Θ) p = stage5-former (law s pCone Θ) p
  stage6-former (law s pTri Θ) p = stage5-former (law s pTri Θ) p
  stage6-former (law s pConeY Θ) p = stage5-former (law s pConeY Θ) p
  stage6-former (law s pConeC Θ) p = stage5-former (law s pConeC Θ) p
  stage6-former (law s pConeI Θ) p = stage5-former (law s pConeI Θ) p
  stage6-former (law s pNatW Θ) p = stage5-former (law s pNatW Θ) p
  stage6-former (law s pNatWB Θ) p = stage5-former (law s pNatWB Θ) p
  stage6-former (law s pNatWG Θ) p = stage5-former (law s pNatWG Θ) p
  stage6-former (law s pNatWI Θ) p = stage5-former (law s pNatWI Θ) p
  stage6-former (law s pNatWC Θ) p = stage5-former (law s pNatWC Θ) p
  stage6-former (law s pNatWE Θ) p = stage5-former (law s pNatWE Θ) p
  stage6-former (cell pTri d Θ) p = stage5-former (cell pTri d Θ) p
  stage6-former (cell pConeY d Θ) p = stage5-former (cell pConeY d Θ) p
  stage6-former (cell pConeC d Θ) p = stage5-former (cell pConeC d Θ) p
  stage6-former (cell pConeI d Θ) p = stage5-former (cell pConeI d Θ) p
  stage6-former (cell pNatW d Θ) p = stage5-former (cell pNatW d Θ) p
  stage6-former (cell pNatWB d Θ) p = stage5-former (cell pNatWB d Θ) p
  stage6-former (cell pNatWG d Θ) p = stage5-former (cell pNatWG d Θ) p
  stage6-former (cell pNatWI d Θ) p = stage5-former (cell pNatWI d Θ) p
  stage6-former (cell pNatWC d Θ) p = stage5-former (cell pNatWC d Θ) p
  stage6-former (cell pNatWE d Θ) p = stage5-former (cell pNatWE d Θ) p
  stage6-former (cell pBeta _ _) ()
  stage6-former (cell pEta _ _) ()
  stage6-former (cell pCone _ _) ()
  stage6-former (cell pConeG _ _) ()
  stage6-former (cell pUni _ _) ()
  stage6-former (law _ pConeG _) ()
  stage6-former (law _ pUni _) ()

  stage6-laws : Laws.BinderLaws (cohSigOn base shape stage6)
  stage6-laws = lawsOn stage6 stage6-former

  ----------------------------------------------------------------------
  -- coneG (cell pConeG, both directions): the cone rule at general Θ.

  module ConeG (σ : Sub) (l : LC σ) where
    private
      module S = BL.Stab σ l
      module TR = Tri σ l
      module CY = ConeY σ l
      module BG = BetaG σ l
      𝕊c′ = ConstructionT.𝕊c K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
      module CL = CLM 𝕊c′ K₁
      module Cy = CyM 𝕊c′ K₁
      open CyOne 𝕊c′ using (K₁-scB)
    open CC using (Parts; partsN; common; cellSide; cellArgs; cellRes; side; mapL; allL;
                   lengthL; allTm; revTy; coneEntry; compTy; legPos; legs; N; coneD; coneSel; nthTm;
                   coveredGo; coveredUpTo; morD2′; shapeOK; argsGo; morPre2; shiftTel; nth)
    open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
      using (bvPre; bvFrom; ⟪_⟫; mTm; mTy; mSub; mTel; okBelow; goodTy; allSel)
    open import CaTTExp.Binder.CylOK 𝕊c′ using (goodTm; goodSub; goodTy-[])
    open import CaTTExp.Naturality.Raw using (anyL)
    open import CaTTExp.Binder.SyntaxLemmas K CF using (op-[]tm)

    -- Selections that agree pointwise give the same goodness.
    anyL-cong : ∀ {s s′ : Nat → Bool} → (∀ i → s i ≡ s′ i) → ∀ xs → anyL s xs ≡ anyL s′ xs
    anyL-cong e []       = refl
    anyL-cong e (x ∷ xs) rewrite e x | anyL-cong e xs = refl

    mutual
      goodTm-cong : ∀ {s s′} → (∀ i → s i ≡ s′ i) → ∀ t → goodTm s t ≡ goodTm s′ t
      goodTm-cong e (var _)       = refl
      goodTm-cong e (bvar _ _)    = refl
      goodTm-cong e (coh Q B γ)   rewrite anyL-cong e (Cy.occSub 0 γ) | goodSub-cong e γ = refl
      goodTm-cong e (cst _)       = refl
      goodTm-cong e (bnd b y Δ γ) rewrite anyL-cong e (Cy.occTm 0 (bnd b y Δ γ)) = refl

      goodSub-cong : ∀ {s s′} → (∀ i → s i ≡ s′ i) → ∀ γ → goodSub s γ ≡ goodSub s′ γ
      goodSub-cong e ⟨⟩       = refl
      goodSub-cong e (γ ,ₛ t) rewrite goodSub-cong e γ | goodTm-cong e t = refl

    goodTy-cong : ∀ {s s′} → (∀ i → s i ≡ s′ i) → ∀ A → goodTy s A ≡ goodTy s′ A
    goodTy-cong e ⋆           = refl
    goodTy-cong e (arr A t u) rewrite goodTy-cong e A | goodTm-cong e t | goodTm-cong e u = refl

    coveredGo-cong : ∀ {s s′} → (∀ i → s i ≡ s′ i) → ∀ Θ n → coveredGo s Θ n ≡ coveredGo s′ Θ n
    coveredGo-cong e Θ zero    = refl
    coveredGo-cong e Θ (suc n) rewrite coveredGo-cong e Θ n | goodTy-cong e (coneEntry Θ n) = refl

    nthTm-mTm : ∀ i ts → mTm 0 (nthTm i (S.mapT ts)) ≡ mTm 0 (nthTm i ts)
    nthTm-mTm i ts rewrite BL.nth-map (_[ σ ]tm) i ts with nth i ts
    ... | nothing = refl
    ... | just t  = BL.IL.mTm-[] σ l 0 t

    coneSel-eq : ∀ Θ p i → coneSel Θ (S.mapParts p) i ≡ coneSel Θ p i
    coneSel-eq Θ p i with i <ℕ P.len Θ
    ... | true  = nthTm-mTm i (Parts.θs p)
    ... | false = refl

    allGood-[] : ∀ ts → allL (λ t → goodTy allSel (arr ⋆ t t)) (S.mapT ts) ≡ allL (λ t → goodTy allSel (arr ⋆ t t)) ts
    allGood-[] []       = refl
    allGood-[] (t ∷ ts) rewrite goodTy-[] σ l allSel (arr ⋆ t t) | allGood-[] ts = refl

    coneGSide-st : ∀ Θ y Tel → T (cellSide pConeG Θ y Tel) → T (cellSide pConeG Θ y (Tel [ σ ]tel))
    coneGSide-st Θ y Tel q with partsN (P.len Θ) (P.len Θ) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ) Tel e
                       | BL.IL.okBelow-[] σ l (Parts.m p) (Parts.Δ p)
                       | coveredGo-cong (coneSel-eq Θ p) Θ (suc (legPos Θ y))
                       | allGood-[] (Parts.θs p) =
      S.∧-map (common Θ p) _ (TR.common-st Θ p) (λ x → x) q

    coneGArgs-st : ∀ Θ y Tel → T (cellSide pConeG Θ y Tel) → cellArgs pConeG Θ y (Tel [ σ ]tel) ≡ cellArgs pConeG Θ y Tel [ σ ]tel
    coneGArgs-st Θ y Tel q with partsN (P.len Θ) (P.len Θ) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ) Tel e = S.argsGo-[] p kCone (BLN.allComm-no σ l (Parts.Δ p) (Parts.m p))

    -- m-depth substitutions (mTm at depth 0 means the cylinder touches t).
    anyT : List Nat → Bool
    anyT = anyL (λ _ → true)

    mutual
      occ-mTy : ∀ d A → anyT (Cy.occTy d A) ≡ mTy d A
      occ-mTy d ⋆           = refl
      occ-mTy d (arr A t u)
        rewrite CL.anyL-++ (λ _ → true) (Cy.occTy d A) (Cy.occTm d t ++ Cy.occTm d u)
              | CL.anyL-++ (λ _ → true) (Cy.occTm d t) (Cy.occTm d u)
              | occ-mTy d A | occ-mTm d t | occ-mTm d u = refl

      occ-mTm : ∀ d t → anyT (Cy.occTm d t) ≡ mTm d t
      occ-mTm d (var _)       = refl
      occ-mTm d (bvar e j) with e ==ℕ d
      ... | true  = refl
      ... | false = refl
      occ-mTm d (coh _ _ γ)   = occ-mSub d γ
      occ-mTm d (cst _)       = refl
      occ-mTm d (bnd _ _ Δ γ)
        rewrite CL.anyL-++ (λ _ → true) (Cy.occTel (suc d) Δ) (Cy.occSub d γ)
              | occ-mTel (suc d) Δ | occ-mSub d γ = refl

      occ-mTel : ∀ d Δ → anyT (Cy.occTel d Δ) ≡ mTel d Δ
      occ-mTel d ε             = refl
      occ-mTel d (Δ ▸[ _ ] A) rewrite CL.anyL-++ (λ _ → true) (Cy.occTel d Δ) (Cy.occTy d A)
                                    | occ-mTel d Δ | occ-mTy d A = refl

      occ-mSub : ∀ d γ → anyT (Cy.occSub d γ) ≡ mSub d γ
      occ-mSub d ⟨⟩       = refl
      occ-mSub d (γ ,ₛ t) rewrite CL.anyL-++ (λ _ → true) (Cy.occSub d γ) (Cy.occTm d t)
                                | occ-mSub d γ | occ-mTm d t = refl

    T≡ : ∀ {b} → T b → b ≡ true
    T≡ {true} _ = refl

    morD2′-R : ∀ m → CL.Subst.Rel σ l (morD2′ m) (morD2′ m)
    morD2′-R m = record { mmR = BL.IL.bvPre-∘ σ l m ; mpR = BL.IL.bvFrom-∘ σ l m m
                        ; selR = λ _ → refl ; thR = λ _ → refl }

    cylθ-[] : ∀ m i ts → T (mTm 0 (nthTm i ts)) → Cy.cyl (morD2′ m) (nthTm i ts) [ σ ]tm ≡ Cy.cyl (morD2′ m) (nthTm i (S.mapT ts))
    cylθ-[] m i ts s rewrite BL.nth-map (_[ σ ]tm) i ts with nth i ts
    ... | just t  = CL.Subst.cyl-[] σ l K₁-scB (morD2′-R m) t (T≡ (subst T (sym (occ-mTm 0 t)) s))

    opmap-[] : ∀ m ts → S.mapT (mapL (opTm 0 (bvFrom m m)) ts) ≡ mapL (opTm 0 (bvFrom m m)) (S.mapT ts)
    opmap-[] m []       = refl
    opmap-[] m (t ∷ ts) =
      cong₂ _∷_ (trans (op-[]tm 0 (bvFrom m m) t σ l) (cong (λ M → opTm 0 M (t [ σ ]tm)) (BL.IL.bvFrom-∘ σ l m m)))
                (opmap-[] m ts)

    coneD-R : ∀ Θ Tel p → CL.Subst.RelS σ l (coneD Θ Tel p) (coneD Θ (Tel [ σ ]tel) (S.mapParts p))
    coneD-R Θ Tel p = record
      { mmR  = trans (S.⟪⟫-∘ (Parts.θs p ++ (allTm Θ (Parts.Tθ p) ∷ legs Θ (Parts.Tθ p) (bvPre (Parts.m p)))))
                 (cong ⟪_⟫ (trans (BL.map-++ (_[ σ ]tm) (Parts.θs p) _)
                   (cong (λ ls → S.mapT (Parts.θs p) ++ (allTm Θ (Parts.Tθ p [ σ ]tel) ∷ ls))
                     (sym (S.legsBelow-[] Θ (Parts.Tθ p) (N Θ) (bvPre (Parts.m p)) (BL.IL.bvPre-∘ σ l (Parts.m p)))))))
      ; mpR  = trans (S.⟪⟫-∘ (mapL (opTm 0 (bvFrom m m)) (Parts.θs p) ++ (allTm Θ (Parts.Tθ p) ∷ legs Θ (Parts.Tθ p) (bvFrom m m))))
                 (cong ⟪_⟫ (trans (BL.map-++ (_[ σ ]tm) (mapL (opTm 0 (bvFrom m m)) (Parts.θs p)) _)
                   (cong₂ _++_ (opmap-[] m (Parts.θs p))
                     (cong (allTm Θ (Parts.Tθ p [ σ ]tel) ∷_)
                       (sym (S.legsBelow-[] Θ (Parts.Tθ p) (N Θ) (bvFrom m m) (BL.IL.bvFrom-∘ σ l m m)))))))
      ; selR = λ i → sym (coneSel-eq Θ p i)
      ; thR  = th }
      where
      m = Parts.m p
      th : ∀ i → T (coneSel Θ p i) →
           (if i <ℕ P.len Θ then Cy.cyl (morD2′ m) (nthTm i (Parts.θs p))
            else bnd (cell pConeG fwd Θ) (i ∸ suc (P.len Θ)) Tel (bvPre (m + m + m))) [ σ ]tm
           ≡ (if i <ℕ P.len Θ then Cy.cyl (morD2′ m) (nthTm i (S.mapT (Parts.θs p)))
              else bnd (cell pConeG fwd Θ) (i ∸ suc (P.len Θ)) (Tel [ σ ]tel) (bvPre (m + m + m)))
      th i s with i <ℕ P.len Θ
      ... | true  = cylθ-[] m i (Parts.θs p) s
      ... | false = cong (bnd (cell pConeG fwd Θ) (i ∸ suc (P.len Θ)) (Tel [ σ ]tel)) (BL.IL.bvPre-∘ σ l (m + m + m))

    compTyS-[] : ∀ D D′ Θ g → CL.Subst.RelS σ l D D′ → T (shapeOK Θ) → compTy D′ Θ g ≡ compTy D Θ g [ σ ]ty
    compTyS-[] D D′ Θ g R ok =
      sym (trans (CL.Subst.CylS.cylTy-[] σ l K₁-scB R (bvar 0 (legPos Θ g)) (coneEntry Θ (legPos Θ g)))
                 (cong (Cy.cylTy D′ (bvar 0 (legPos Θ g))) (BG.coneEntry-[] Θ (legPos Θ g) ok)))

    coneGRes-st : ∀ d Θ y Tel → T (cellSide pConeG Θ y Tel) → cellRes pConeG d Θ y (Tel [ σ ]tel) ≡ cellRes pConeG d Θ y Tel [ σ ]ty
    coneGRes-st d Θ y Tel q with partsN (P.len Θ) (P.len Θ) Tel in e
    ... | nothing = ⊥-elim q
    ... | just p rewrite TR.partsN-[] (P.len Θ) (P.len Θ) Tel e with d
    ...   | fwd = compTyS-[] (coneD Θ Tel p) (coneD Θ (Tel [ σ ]tel) (S.mapParts p)) Θ y (coneD-R Θ Tel p)
                    (l∧ (shapeOK Θ) (l∧ (common Θ p) q))
    ...   | bwd = trans (cong revTy (compTyS-[] (coneD Θ Tel p) (coneD Θ (Tel [ σ ]tel) (S.mapParts p)) Θ y (coneD-R Θ Tel p)
                                        (l∧ (shapeOK Θ) (l∧ (common Θ p) q))))
                        (CY.revTy-[] (compTy (coneD Θ Tel p) Θ y))

  -- Stage 7: stage 6, coneG and its laws.
  stage7 : CF → Bool
  stage7 (cell pConeG _ _) = true
  stage7 (law _ pConeG _)  = true
  stage7 f                 = stage6 f

  stage7-former : ∀ f → T (stage7 f) → FormerLaws f
  stage7-former (cell pConeG d Θ) _ = record
    { side-st = λ y Δ σ l q → ConeG.coneGSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → ConeG.coneGArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → ConeG.coneGRes-st σ l d Θ y Δ q }
  stage7-former (law s pConeG Θ) _ = record
    { side-st = λ y Δ σ l q → ConeG.coneGSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → ConeG.coneGArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pConeG Θ y Δ (ConeG.coneGRes-st σ l fwd Θ y Δ q) (ConeG.coneGArgs-st σ l Θ y Δ q) }
  stage7-former (old b) p = stage6-former (old b) p
  stage7-former (dz b)  p = stage6-former (dz b) p
  stage7-former (law s pBeta Θ) p = stage6-former (law s pBeta Θ) p
  stage7-former (law s pEta Θ) p = stage6-former (law s pEta Θ) p
  stage7-former (law s pCone Θ) p = stage6-former (law s pCone Θ) p
  stage7-former (law s pTri Θ) p = stage6-former (law s pTri Θ) p
  stage7-former (law s pConeY Θ) p = stage6-former (law s pConeY Θ) p
  stage7-former (law s pConeC Θ) p = stage6-former (law s pConeC Θ) p
  stage7-former (law s pConeI Θ) p = stage6-former (law s pConeI Θ) p
  stage7-former (law s pNatW Θ) p = stage6-former (law s pNatW Θ) p
  stage7-former (law s pNatWB Θ) p = stage6-former (law s pNatWB Θ) p
  stage7-former (law s pNatWG Θ) p = stage6-former (law s pNatWG Θ) p
  stage7-former (law s pNatWI Θ) p = stage6-former (law s pNatWI Θ) p
  stage7-former (law s pNatWC Θ) p = stage6-former (law s pNatWC Θ) p
  stage7-former (law s pNatWE Θ) p = stage6-former (law s pNatWE Θ) p
  stage7-former (law s pBetaG Θ) p = stage6-former (law s pBetaG Θ) p
  stage7-former (cell pTri d Θ) p = stage6-former (cell pTri d Θ) p
  stage7-former (cell pConeY d Θ) p = stage6-former (cell pConeY d Θ) p
  stage7-former (cell pConeC d Θ) p = stage6-former (cell pConeC d Θ) p
  stage7-former (cell pConeI d Θ) p = stage6-former (cell pConeI d Θ) p
  stage7-former (cell pNatW d Θ) p = stage6-former (cell pNatW d Θ) p
  stage7-former (cell pNatWB d Θ) p = stage6-former (cell pNatWB d Θ) p
  stage7-former (cell pNatWG d Θ) p = stage6-former (cell pNatWG d Θ) p
  stage7-former (cell pNatWI d Θ) p = stage6-former (cell pNatWI d Θ) p
  stage7-former (cell pNatWC d Θ) p = stage6-former (cell pNatWC d Θ) p
  stage7-former (cell pNatWE d Θ) p = stage6-former (cell pNatWE d Θ) p
  stage7-former (cell pBetaG d Θ) p = stage6-former (cell pBetaG d Θ) p
  stage7-former (cell pBeta _ _) ()
  stage7-former (cell pEta _ _) ()
  stage7-former (cell pCone _ _) ()
  stage7-former (cell pUni _ _) ()
  stage7-former (law _ pUni _) ()

  stage7-laws : Laws.BinderLaws (cohSigOn base shape stage7)
  stage7-laws = lawsOn stage7 stage7-former

  ----------------------------------------------------------------------
  -- uni (cell pUni, both directions): uniqueness at general Θ.

  module Uni (σ : Sub) (l : LC σ) where
    private
      module S = BL.Stab σ l
      module TR = Tri σ l
      module CY = ConeY σ l
      module BG = BetaG σ l
      𝕊c′ = ConstructionT.𝕊c K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
      module CL = CLM 𝕊c′ K₁
      module Cy = CyM 𝕊c′ K₁
    open CC using (Parts; partsN; common; cellSide; cellArgs; cellRes; side; mapL; drop; dropR;
                   lengthL; allTm; revTy; compTy; legs; N; lamTags; lamTm; headW; uniD; uniγgo; uniFγOK;
                   nthOrJ; nth; shapeOK; coveredUpTo; is-fwd)
    open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false) using (bvPre; ⟪_⟫; mTm)
    open Equality _==K_ ==K-sound _==CF_ ==CF-sound using () renaming (_==Ty_ to _≈Ty_)

    lengthL-map : ∀ {A C : Set} (f : A → C) xs → lengthL (mapL f xs) ≡ lengthL xs
    lengthL-map f []       = refl
    lengthL-map f (x ∷ xs) = cong suc (lengthL-map f xs)

    nthOrJ-[] : ∀ j ts → nthOrJ j (S.mapT ts) ≡ nthOrJ j ts [ σ ]tm
    nthOrJ-[] j ts rewrite BL.nth-map (_[ σ ]tm) j ts with nth j ts
    ... | just t  = refl
    ... | nothing = refl

    uniD-R : ∀ Θ q W cs f γs →
             CL.Subst.Rel σ l (uniD Θ q W cs f γs) (uniD Θ (S.mapParts q) (W [ σ ]tm) (S.mapT cs) (f [ σ ]tm) (S.mapT γs))
    uniD-R Θ q W cs f γs = record
      { mmR  = trans (S.⟪⟫-∘ (Parts.θs q ++ (W ∷ cs))) (cong ⟪_⟫ (BL.map-++ (_[ σ ]tm) (Parts.θs q) (W ∷ cs)))
      ; mpR  = trans (S.⟪⟫-∘ (Parts.θs q ++ (allTm Θ (Parts.Tθ q) ∷ legs Θ (Parts.Tθ q) (bvPre (Parts.m q)))))
                 (cong ⟪_⟫ (trans (BL.map-++ (_[ σ ]tm) (Parts.θs q) _)
                   (cong (λ ls → S.mapT (Parts.θs q) ++ (allTm Θ (Parts.Tθ q [ σ ]tel) ∷ ls))
                     (sym (S.legsBelow-[] Θ (Parts.Tθ q) (N Θ) (bvPre (Parts.m q)) (BL.IL.bvPre-∘ σ l (Parts.m q)))))))
      ; selR = λ _ → refl
      ; thR  = th }
      where
      th : ∀ i → (if i ==ℕ P.len Θ then f else nthOrJ (i ∸ suc (P.len Θ)) γs) [ σ ]tm
                 ≡ (if i ==ℕ P.len Θ then f [ σ ]tm else nthOrJ (i ∸ suc (P.len Θ)) (S.mapT γs))
      th i with i ==ℕ P.len Θ
      ... | true  = refl
      ... | false = sym (nthOrJ-[] (i ∸ suc (P.len Θ)) γs)

    uniγgo-st : ∀ D D′ Θ g γ → CL.Subst.Rel σ l D D′ → T (shapeOK Θ) →
                T (uniγgo D Θ g γ) → T (uniγgo D′ Θ g (S.mapP γ))
    uniγgo-st D D′ Θ g []            R ok r = tt
    uniγgo-st D D′ Θ g ((A , a) ∷ γ) R ok r =
      S.∧-map (A ≈Ty compTy D Θ g) _
        (λ x → S.≈-[]′ {A} {compTy D Θ g} x (sym (BG.compTy-[] D D′ Θ g R ok)))
        (uniγgo-st D D′ Θ (suc g) γ R ok) r

    uniFγOK-st : ∀ Θ q rsq L → T (shapeOK Θ) → T (0 <ℕ lengthL rsq) →
                 T (uniFγOK Θ q (headW rsq) (mapL snd (drop 1 rsq)) L) →
                 T (uniFγOK Θ (S.mapParts q) (headW (S.mapP rsq)) (mapL snd (drop 1 (S.mapP rsq))) (S.mapP L))
    uniFγOK-st Θ q rsq ((Af , f) ∷ γ) ok ne r
      rewrite BG.headW-[] rsq ne
            | sym (BL.map-drop S.sP 1 rsq) | BG.snds-[] (drop 1 rsq) | BG.snds-[] γ
            | BL.IL.mTm-[] σ l 0 f | lengthL-map S.sP γ =
      S.∧-map (Af ≈Ty arr ⋆ (headW rsq) (allTm Θ (Parts.Tθ q))) _ (S.≈-[] {Af} {arr ⋆ (headW rsq) (allTm Θ (Parts.Tθ q))})
        (S.∧-map (not (mTm 0 f)) _ (λ x → x)
          (S.∧-map (lengthL γ ==ℕ N Θ) _ (λ x → x)
            (uniγgo-st (uniD Θ q (headW rsq) (mapL snd (drop 1 rsq)) f (mapL snd γ))
                       (uniD Θ (S.mapParts q) (headW rsq [ σ ]tm) (S.mapT (mapL snd (drop 1 rsq))) (f [ σ ]tm) (S.mapT (mapL snd γ)))
                       Θ 0 γ (uniD-R Θ q (headW rsq) (mapL snd (drop 1 rsq)) f (mapL snd γ)) ok))) r

    -- The outer telescope's remaining tags are not empty.
    uni-ne : ∀ Θ Tel {p} → partsN (P.len Θ) (lamTags Θ + suc (N Θ)) Tel ≡ just p → T (0 <ℕ lengthL (Parts.rest p))
    uni-ne Θ Tel e =
      subst (λ k → T (0 <ℕ k)) (sym (BG.partsN-restlen (P.len Θ) (lamTags Θ + suc (N Θ)) Tel e))
        (le (P.len Θ) (N Θ) (suc (N Θ)))
      where
      le : ∀ n k j → T (0 <ℕ (((n + suc k) + j) ∸ n))
      le zero    k j = tt
      le (suc n) k j = le n k j

    uniSide-st : ∀ Θ y Tel → T (cellSide pUni Θ y Tel) → T (cellSide pUni Θ y (Tel [ σ ]tel))
    uniSide-st Θ y Tel r with partsN (P.len Θ) (lamTags Θ + suc (N Θ)) Tel in e
    ... | nothing = ⊥-elim r
    ... | just p rewrite TR.partsN-[] (P.len Θ) (lamTags Θ + suc (N Θ)) Tel e
                       | S.dropR-[] (suc (N Θ)) Tel
      with partsN (P.len Θ) (lamTags Θ) (dropR (suc (N Θ)) Tel) in e2
    ...   | nothing = ⊥-elim (r∧ (common Θ p) r)
    ...   | just q rewrite TR.partsN-[] (P.len Θ) (lamTags Θ) (dropR (suc (N Θ)) Tel) e2
                         | sym (BL.map-drop S.sP (suc (N Θ)) (Parts.rest p))
                         | S.dropR-[] (suc (N Θ)) Tel =
      S.∧-map (common Θ p) _ (TR.common-st Θ p)
        (S.∧-map (y ==ℕ 0) _ (λ x → x)
          (S.∧-map (side (brep kLam Θ) 0 (dropR (suc (N Θ)) Tel)) _ (S.side-stable (brep kLam Θ) 0 (dropR (suc (N Θ)) Tel))
            (S.∧-map (coveredUpTo (λ i → P.len Θ <ℕ suc i) Θ (N Θ ∸ 1)) _ (λ x → x)
              (uniFγOK-st Θ q (Parts.rest q) (drop (suc (N Θ)) (Parts.rest p))
                 (l∧ (shapeOK Θ) (l∧ (common Θ p) r)) (BG.rest-ne Θ (dropR (suc (N Θ)) Tel) e2))))) r

    uniArgs-st : ∀ Θ y Tel → T (cellSide pUni Θ y Tel) → cellArgs pUni Θ y (Tel [ σ ]tel) ≡ cellArgs pUni Θ y Tel [ σ ]tel
    uniArgs-st Θ y Tel r with partsN (P.len Θ) (lamTags Θ + suc (N Θ)) Tel in e
    ... | nothing = ⊥-elim r
    ... | just p rewrite TR.partsN-[] (P.len Θ) (lamTags Θ + suc (N Θ)) Tel e = refl

    uniRes-st : ∀ d Θ y Tel → T (cellSide pUni Θ y Tel) → cellRes pUni d Θ y (Tel [ σ ]tel) ≡ cellRes pUni d Θ y Tel [ σ ]ty
    uniRes-st d Θ y Tel r with partsN (P.len Θ) (lamTags Θ + suc (N Θ)) Tel in e
    ... | nothing = ⊥-elim r
    ... | just p rewrite TR.partsN-[] (P.len Θ) (lamTags Θ + suc (N Θ)) Tel e
                       | sym (BL.map-drop S.sP (lamTags Θ ∸ P.len Θ) (Parts.rest p))
      with drop (lamTags Θ ∸ P.len Θ) (Parts.rest p)
    ...   | [] = refl
    ...   | (Af , f) ∷ _ rewrite BG.headW-[] (Parts.rest p) (uni-ne Θ Tel e) | S.dropR-[] (suc (N Θ)) Tel with d
    ...     | fwd = refl
    ...     | bwd = refl

  -- Stage 8: every former of BrepCoh's signature.
  stage8 : CF → Bool
  stage8 (cell pUni _ _) = true
  stage8 (law _ pUni _)  = true
  stage8 f               = stage7 f

  stage8-former : ∀ f → T (stage8 f) → FormerLaws f
  stage8-former (cell pUni d Θ) _ = record
    { side-st = λ y Δ σ l q → Uni.uniSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → Uni.uniArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → Uni.uniRes-st σ l d Θ y Δ q }
  stage8-former (law s pUni Θ) _ = record
    { side-st = λ y Δ σ l q → Uni.uniSide-st σ l Θ y Δ q
    ; args-st = λ y Δ σ l q → Uni.uniArgs-st σ l Θ y Δ q
    ; res-st  = λ y Δ σ l q → lawTy-[] σ l s pUni Θ y Δ (Uni.uniRes-st σ l fwd Θ y Δ q) (Uni.uniArgs-st σ l Θ y Δ q) }
  stage8-former (old b) p = stage7-former (old b) p
  stage8-former (dz b)  p = stage7-former (dz b) p
  stage8-former (law s pBeta Θ) p = stage7-former (law s pBeta Θ) p
  stage8-former (law s pEta Θ) p = stage7-former (law s pEta Θ) p
  stage8-former (law s pCone Θ) p = stage7-former (law s pCone Θ) p
  stage8-former (law s pTri Θ) p = stage7-former (law s pTri Θ) p
  stage8-former (law s pConeY Θ) p = stage7-former (law s pConeY Θ) p
  stage8-former (law s pConeC Θ) p = stage7-former (law s pConeC Θ) p
  stage8-former (law s pConeI Θ) p = stage7-former (law s pConeI Θ) p
  stage8-former (law s pNatW Θ) p = stage7-former (law s pNatW Θ) p
  stage8-former (law s pNatWB Θ) p = stage7-former (law s pNatWB Θ) p
  stage8-former (law s pNatWG Θ) p = stage7-former (law s pNatWG Θ) p
  stage8-former (law s pNatWI Θ) p = stage7-former (law s pNatWI Θ) p
  stage8-former (law s pNatWC Θ) p = stage7-former (law s pNatWC Θ) p
  stage8-former (law s pNatWE Θ) p = stage7-former (law s pNatWE Θ) p
  stage8-former (law s pBetaG Θ) p = stage7-former (law s pBetaG Θ) p
  stage8-former (law s pConeG Θ) p = stage7-former (law s pConeG Θ) p
  stage8-former (cell pTri d Θ) p = stage7-former (cell pTri d Θ) p
  stage8-former (cell pConeY d Θ) p = stage7-former (cell pConeY d Θ) p
  stage8-former (cell pConeC d Θ) p = stage7-former (cell pConeC d Θ) p
  stage8-former (cell pConeI d Θ) p = stage7-former (cell pConeI d Θ) p
  stage8-former (cell pNatW d Θ) p = stage7-former (cell pNatW d Θ) p
  stage8-former (cell pNatWB d Θ) p = stage7-former (cell pNatWB d Θ) p
  stage8-former (cell pNatWG d Θ) p = stage7-former (cell pNatWG d Θ) p
  stage8-former (cell pNatWI d Θ) p = stage7-former (cell pNatWI d Θ) p
  stage8-former (cell pNatWC d Θ) p = stage7-former (cell pNatWC d Θ) p
  stage8-former (cell pNatWE d Θ) p = stage7-former (cell pNatWE d Θ) p
  stage8-former (cell pBetaG d Θ) p = stage7-former (cell pBetaG d Θ) p
  stage8-former (cell pConeG d Θ) p = stage7-former (cell pConeG d Θ) p
  stage8-former (cell pBeta _ _) ()
  stage8-former (cell pEta _ _) ()
  stage8-former (cell pCone _ _) ()

  stage8-laws : Laws.BinderLaws (cohSigOn base shape stage8)
  stage8-laws = lawsOn stage8 stage8-former

  -- Every former: Brep's own pairs have no `cell` former (newPair is
  -- false, so its side condition never holds); every other former is in
  -- stage8. Hence BinderLaws for BrepCoh's signature itself.
  all-former : ∀ f → T true → FormerLaws f
  all-former (cell pBeta d Θ) _ = record
    { side-st = λ y Δ σ l q → ⊥-elim q ; args-st = λ y Δ σ l q → ⊥-elim q ; res-st = λ y Δ σ l q → ⊥-elim q }
  all-former (cell pEta d Θ) _ = record
    { side-st = λ y Δ σ l q → ⊥-elim q ; args-st = λ y Δ σ l q → ⊥-elim q ; res-st = λ y Δ σ l q → ⊥-elim q }
  all-former (cell pCone d Θ) _ = record
    { side-st = λ y Δ σ l q → ⊥-elim q ; args-st = λ y Δ σ l q → ⊥-elim q ; res-st = λ y Δ σ l q → ⊥-elim q }
  all-former (old b) _ = stage8-former (old b) tt
  all-former (dz b)  _ = stage8-former (dz b) tt
  all-former (cell pBetaG d Θ) _ = stage8-former (cell pBetaG d Θ) tt
  all-former (cell pConeG d Θ) _ = stage8-former (cell pConeG d Θ) tt
  all-former (cell pUni d Θ) _ = stage8-former (cell pUni d Θ) tt
  all-former (cell pNatW d Θ) _ = stage8-former (cell pNatW d Θ) tt
  all-former (cell pTri d Θ) _ = stage8-former (cell pTri d Θ) tt
  all-former (cell pConeY d Θ) _ = stage8-former (cell pConeY d Θ) tt
  all-former (cell pConeC d Θ) _ = stage8-former (cell pConeC d Θ) tt
  all-former (cell pConeI d Θ) _ = stage8-former (cell pConeI d Θ) tt
  all-former (cell pNatWC d Θ) _ = stage8-former (cell pNatWC d Θ) tt
  all-former (cell pNatWE d Θ) _ = stage8-former (cell pNatWE d Θ) tt
  all-former (cell pNatWB d Θ) _ = stage8-former (cell pNatWB d Θ) tt
  all-former (cell pNatWG d Θ) _ = stage8-former (cell pNatWG d Θ) tt
  all-former (cell pNatWI d Θ) _ = stage8-former (cell pNatWI d Θ) tt
  all-former (law s pBeta Θ) _ = stage8-former (law s pBeta Θ) tt
  all-former (law s pEta Θ) _ = stage8-former (law s pEta Θ) tt
  all-former (law s pCone Θ) _ = stage8-former (law s pCone Θ) tt
  all-former (law s pBetaG Θ) _ = stage8-former (law s pBetaG Θ) tt
  all-former (law s pConeG Θ) _ = stage8-former (law s pConeG Θ) tt
  all-former (law s pUni Θ) _ = stage8-former (law s pUni Θ) tt
  all-former (law s pNatW Θ) _ = stage8-former (law s pNatW Θ) tt
  all-former (law s pTri Θ) _ = stage8-former (law s pTri Θ) tt
  all-former (law s pConeY Θ) _ = stage8-former (law s pConeY Θ) tt
  all-former (law s pConeC Θ) _ = stage8-former (law s pConeC Θ) tt
  all-former (law s pConeI Θ) _ = stage8-former (law s pConeI Θ) tt
  all-former (law s pNatWC Θ) _ = stage8-former (law s pNatWC Θ) tt
  all-former (law s pNatWE Θ) _ = stage8-former (law s pNatWE Θ) tt
  all-former (law s pNatWB Θ) _ = stage8-former (law s pNatWB Θ) tt
  all-former (law s pNatWG Θ) _ = stage8-former (law s pNatWG Θ) tt
  all-former (law s pNatWI Θ) _ = stage8-former (law s pNatWI Θ) tt

  cohSig-laws : Laws.BinderLaws (cohSig base shape)
  cohSig-laws = lawsOn (λ _ → true) all-former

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

