{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Checks for CaTTExp.Binder.LiftLamLawPar (ledger S79 (c″)): θ and its
-- inverse laws on two instances,
--
--  * ℕ over ε, g := Λ_ℕ(z) : ⊤ → ℕ (z the model's point);
--  * U := ∀(Y, y : A → Y).Y over (A : ⋆), g := Λ_U(y) : A → U.
--
-- At each: g is Λ of the opened-and-closed body (so θ lands on g), θ :
-- g;φ ⇒ g and θI : g ⇒ g;φ have exactly these types (refl); in the
-- compiled run (tools/agda-run/LiftLamLawRun.agda, certified checker
-- with erased derivations under the head mark judgment) every step of
-- the four chains, both body laws, LAWθ : θ ∗ θI ⇛ id_{g;φ} and
-- LAWθI : θI ∗ θ ⇛ id_g with their boundaries check, and four
-- negatives fail (each law at the swapped type; each chain with Λ on
-- its body law dropped, which the checker rejects). Instances only.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; one)
open import CaTTExp.Binder.BrepLamFun using (tyH; eqM; tg; cmp; comp3)
open import CaTTExp.Binder.BrepLamPar
import CaTTExp.Binder.LiftLamLawPar as LL
import CaTTExp.Binder.LiftForallLawPar as LFP
open import CaTTExp.Binder.LiftForallLawParExamples using (Iℕ; IU)

module CaTTExp.Binder.LiftLamLawParExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (C3; c3; ct; cs; cu; h0; h1; ty3; trm; ev; vR)
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckErased 𝕊 cattSide headMark as CE

module Θℕ = LL.LawΘ Iℕ one (bvar 0 1)
module ΘU = LL.LawΘ IU (var 0) (bvar 0 1)

module Small (I : Inst) (W b : Tm) where
  open Inst I
  open LL.LawΘ I W b
  ok : List Bool
  ok = (Λb ==Tm g) ∷ eqM (tyH Γ0 g) (arr ⋆ W TA)
     ∷ eqM (tyH Γ0 θ) (arr WT hc g) ∷ eqM (tyH Γ0 θI) (arr WT g hc) ∷ []

_ : Small.ok Iℕ one (bvar 0 1) ++ Small.ok IU (var 0) (bvar 0 1)
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

okE : Ctx → Tm → Tm → C3 → Bool
okE Γ x′ y′ c = eqM (CE.tyE Γ (ct c)) (ty3 x′ y′ c)

isJustB : {A : Set} → Maybe A → Bool
isJustB (just _) = true
isJustB nothing  = false

allB : (C3 → Bool) → List C3 → Bool
allB f [] = true
allB f (c ∷ cs′) = f c ∧ allB f cs′

swapped : Ctx → Tm → Tm → C3 → Bool
swapped Γ x′ y′ c = eqM (CE.tyE Γ (ct c)) (ty3 x′ y′ (c3 (ct c) (cu c) (cs c) (h0 c) (h1 c)))

module Run (I : Inst) (W b : Tm) where
  open Inst I
  open LL.LawΘ I W b
  checks : List Bool
  checks =
      allB (okE Γm x y) lawSteps
    ∷ allB (okE Γm x y) lawStepsI
    ∷ allB (okE Γ0 W TA) topSteps
    ∷ allB (okE Γ0 W TA) topStepsI
    ∷ (okE Γm x y Lθ ∧ (cs Lθ ==Tm trm (ev x y full (vR sh5 (shE5 sh5)))) ∧ (cu Lθ ==Tm P3.Leaf.lt (idAt m0)))
    ∷ (okE Γm x y LθI ∧ (cs LθI ==Tm trm (ev x y fullI (vR sh5 (shE5 sh5)))) ∧ (cu LθI ==Tm P3.Leaf.lt (idAt m5)))
    ∷ (okE Γ0 W TA LAWθ ∧ (cs LAWθ ==Tm trm (ev W TA (θLeaves ++ θILeaves) (vR sh2 (shE2 sh2))))
         ∧ (cu LAWθ ==Tm P3.Leaf.lt (idT′ hc)) ∧ (h0 LAWθ ==Tm hc) ∧ (h1 LAWθ ==Tm hc))
    ∷ (okE Γ0 W TA LAWθI ∧ (cs LAWθI ==Tm trm (ev W TA (θILeaves ++ θLeaves) (vR sh2 (shE2 sh2))))
         ∧ (cu LAWθI ==Tm P3.Leaf.lt (idT′ g)) ∧ (h0 LAWθI ==Tm g) ∧ (h1 LAWθI ==Tm g))
    ∷ swapped Γ0 W TA LAWθ
    ∷ swapped Γ0 W TA LAWθI
    ∷ isJustB (CE.tyE Γ0 (ct (comp3 W TA (drop2 topSteps))))
    ∷ isJustB (CE.tyE Γ0 (ct (comp3 W TA (drop6 topStepsI))))
    ∷ []
    where
    shE5 shE2 : P3.E → P3.E
    shE5 = LFP.Law.shE I 5
    shE2 = LFP.Law.shE I 2

checks : List Bool
checks = Run.checks Iℕ one (bvar 0 1) ++ Run.checks IU (var 0) (bvar 0 1)
