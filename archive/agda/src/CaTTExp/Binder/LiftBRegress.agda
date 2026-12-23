{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Regression (ledger S79): closed BrepCoh with stored-subterm outputs
-- (`Binder/LiftB`, repair R-b) gives the same verdicts and the same
-- types as `Binder/Lift` on earlier closed examples, accepted and
-- rejected (LiftMixedLaw, LiftParallelJ, LiftParallelJAll,
-- LiftParallelJ2), including those with declared targets. By refl.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
import CaTTExp.Binder.Lift as Lift
import CaTTExp.Binder.LiftB as LiftB
open import CaTTExp.Binder.LiftClose 𝕊 using (markᶜ)
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
open import CaTTExp.Binder.LiftMixedLaw using (Γᶜ; chainᶜ; mixR; lawL₂)
import CaTTExp.Binder.LiftParallelJ as PJ
import CaTTExp.Binder.LiftParallelJAll as PJA
import CaTTExp.Binder.LiftParallelJ2 as PJ2
module CaTTExp.Binder.LiftBRegress where

module LC = Lift 𝕊
module LB = LiftB 𝕊
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.Typing LB.liftSigB as CTB
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
import CaTTExp.Binder.CheckErased LB.liftSigB CTB.cattSide (markᶜ headMark) as CEB
module CS = Signature LC.liftSig

same : CS.Ctx → CS.Tm → Bool
same Γ t = go (CE.tyE Γ t) (CEB.tyE Γ t)
  where
  go : Maybe CS.Ty → Maybe CS.Ty → Bool
  go (just A) (just B) = A CS.==Ty B
  go nothing nothing = true
  go _ _ = false

regress : List Bool
regress = same Γᶜ chainᶜ ∷ same Γᶜ mixR ∷ same Γᶜ lawL₂
  ∷ same Γᶜ PJ.Jc ∷ same Γᶜ PJ.JBad ∷ same Γᶜ PJ.JNN
  ∷ same Γᶜ PJA.Jc ∷ same Γᶜ PJA.JBad
  ∷ same Γᶜ PJ2.J2 ∷ same Γᶜ PJ2.J2Bad
  ∷ []

typedB : List Bool
typedB = is-just (CEB.tyE Γᶜ PJ.Jc) ∷ is-just (CEB.tyE Γᶜ PJ.βIc) ∷ is-just (CEB.tyE Γᶜ PJA.Jc) ∷ is-just (CEB.tyE Γᶜ PJ2.J2) ∷ is-just (CEB.tyE Γᶜ PJ2.ηγR) ∷ []

regress-ok : regress ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
regress-ok = refl

typedB-ok : typedB ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
typedB-ok = refl
