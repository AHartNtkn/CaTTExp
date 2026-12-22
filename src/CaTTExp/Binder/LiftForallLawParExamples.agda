{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Checks for CaTTExp.Binder.LiftForallLawPar (ledger S79 (c″) step A).
--
--  * At ℕ over ε (`Iℕ`), the generic builders give exactly the merged
--    terms of LiftForallLawNat / LiftForallLawNatTop / LiftForallLawNatRev
--    (cmp, cmpI, the body laws, LAW, LAWI; syntactic equality).
--  * At U := ∀(Y, y : A → Y).Y over the parameter context (A : ⋆)
--    (`IU`): φ := Λ_U(π) : U → U, cmp : φ;φ ⇒ id_U and cmpI, the body
--    laws, LAW : cmp ∗ cmpI ⇛ id and LAWI : cmpI ∗ cmp ⇛ id have
--    exactly their types, every step of each chain checks, and two
--    negatives fail for each law (the swapped type; the chain with Λ on
--    the body law dropped, which the checker rejects).
--
-- Small checks are by refl; `checks` is evaluated by the compiled run
-- tools/agda-run/LiftForallLawParRun.agda (certified checker with
-- erased derivations, CaTTExp.Binder.CheckErased, head mark judgment).
-- Instances only: nothing is proved for every ∀.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; Γm; σm; Tθ; ℕ; X)
open import CaTTExp.Binder.BrepLamFun using (tyH; eqM; tg; cmp; okC3; comp3)
open import CaTTExp.Binder.BrepLamPar
import CaTTExp.Binder.LiftForallLawPar as LP
import CaTTExp.Binder.LiftForallLawNat as N
import CaTTExp.Binder.LiftForallLawNatTop as NT
import CaTTExp.Binder.LiftForallLawNatRev as NR

module CaTTExp.Binder.LiftForallLawParExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; ty3; trm; ev; vR)
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckErased 𝕊 cattSide headMark as CE

------------------------------------------------------------------------
-- The instances.

Iℕ : Inst
Iℕ = record { n0 = 0 ; Γ0 = ε ; Tθ = Tθ ; TA = ℕ ; Γm = Γm ; σm = σm
            ; σb = ⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2 ; Xb = X ; Xm = var 0 }

TθU : Ctx
TθU = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ tg ⋆ (bvar 0 0)

IU : Inst
IU = record { n0 = 1 ; Γ0 = ε ▸ ⋆ ; Tθ = TθU ; TA = bnd (old (brep kAll pt)) 0 TθU ⟨⟩
            ; Γm = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ; σm = ⟨⟩ ,ₛ var 1 ,ₛ var 2
            ; σb = ⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ; Xb = bvar 0 0 ; Xm = var 1 }

module Lℕ = LP.Law Iℕ
module LU = LP.Law IU

------------------------------------------------------------------------
-- Small checks by refl.

_ : (Lℕ.φ ==Tm N.φ) ∷ (Lℕ.cmpC ==Tm N.cmpC) ∷ (Lℕ.cmpIC ==Tm N.cmpIC) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

module U = Inst IU

_ : eqM (tyH U.Γ0 U.TA) ⋆ ∷ eqM (tyH U.Γ0 LU.φ) (arr ⋆ U.TA U.TA)
  ∷ eqM (tyH U.Γm LU.π) (arr ⋆ U.TA (var 1))
  ∷ eqM (tyH U.Γ0 LU.cmpC) (arr LU.NN LU.φφ LU.idN) ∷ eqM (tyH U.Γ0 LU.cmpIC) (arr LU.NN LU.idN LU.φφ) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- The compiled checks.

okE : Ctx → Tm → Tm → C3 → Bool
okE Γ x′ y′ c = eqM (CE.tyE Γ (ct c)) (ty3 x′ y′ c)

isJustB : {A : Set} → Maybe A → Bool
isJustB (just _) = true
isJustB nothing  = false

mapB : (C3 → Bool) → List C3 → List Bool
mapB f [] = []
mapB f (c ∷ cs′) = f c ∷ mapB f cs′

allB : List Bool → Bool
allB [] = true
allB (b ∷ bs) = b ∧ allB bs

-- At ℕ: the generic terms are exactly the merged ones (5 entries).
checksℕ : List Bool
checksℕ = (ct Lℕ.Lb ==Tm ct N.Lb) ∷ (ct Lℕ.LbI ==Tm ct NR.LbI)
  ∷ (ct Lℕ.LAW ==Tm ct NT.LAW) ∷ (ct Lℕ.LAWI ==Tm ct NR.LAWI)
  ∷ (cs Lℕ.LAW ==Tm cs NT.LAW) ∷ []

-- At U: each chain stepwise (4 entries), the body laws (2), LAW and LAWI
-- with their boundaries (2), then four negatives (expected false): each
-- law at the swapped type, and each chain with Λ on its body law
-- dropped, which the checker rejects.
checksU : List Bool
checksU =
    allB (mapB (okE U.Γm LU.x LU.y) LU.lawSteps)
  ∷ allB (mapB (okE U.Γm LU.x LU.y) LU.lawStepsI)
  ∷ allB (mapB (okE U.Γ0 U.TA U.TA) LU.topSteps)
  ∷ allB (mapB (okE U.Γ0 U.TA U.TA) LU.topStepsI)
  ∷ (okE U.Γm LU.x LU.y LU.Lb ∧ (cs LU.Lb ==Tm trm (ev LU.x LU.y LU.full (vR LU.sh6 (LU.shE 6 LU.sh6)))) ∧ (cu LU.Lb ==Tm P3.Leaf.lt (LU.idAt LU.m0)))
  ∷ (okE U.Γm LU.x LU.y LU.LbI ∧ (cs LU.LbI ==Tm trm (ev LU.x LU.y LU.fullI (vR LU.sh6 (LU.shE 6 LU.sh6)))) ∧ (cu LU.LbI ==Tm P3.Leaf.lt (LU.idAt LU.m6)))
  ∷ (okE U.Γ0 U.TA U.TA LU.LAW
       ∧ (cs LU.LAW ==Tm trm (ev U.TA U.TA (LU.cmpLeaves ++ LU.cmpILeaves) (vR LU.sh3 (LU.shE 3 LU.sh3))))
       ∧ (cu LU.LAW ==Tm P3.Leaf.lt (LU.idT′ LU.φφ)) ∧ (h0 LU.LAW ==Tm LU.φφ) ∧ (h1 LU.LAW ==Tm LU.φφ))
  ∷ (okE U.Γ0 U.TA U.TA LU.LAWI
       ∧ (cs LU.LAWI ==Tm trm (ev U.TA U.TA (LU.cmpILeaves ++ LU.cmpLeaves) (vR LU.sh3 (LU.shE 3 LU.sh3))))
       ∧ (cu LU.LAWI ==Tm P3.Leaf.lt (LU.idT′ LU.idN)) ∧ (h0 LU.LAWI ==Tm LU.idN) ∧ (h1 LU.LAWI ==Tm LU.idN))
  ∷ eqM (CE.tyE U.Γ0 (ct LU.LAW)) (ty3 U.TA U.TA (c3 (ct LU.LAW) (cu LU.LAW) (cs LU.LAW) (h0 LU.LAW) (h1 LU.LAW)))
  ∷ isJustB (CE.tyE U.Γ0 (ct (comp3 U.TA U.TA LU.dropped)))
  ∷ eqM (CE.tyE U.Γ0 (ct LU.LAWI)) (ty3 U.TA U.TA (c3 (ct LU.LAWI) (cu LU.LAWI) (cs LU.LAWI) (h0 LU.LAWI) (h1 LU.LAWI)))
  ∷ isJustB (CE.tyE U.Γ0 (ct (comp3 U.TA U.TA LU.droppedI)))
  ∷ []

checks : List Bool
checks = checksℕ ++ checksU
