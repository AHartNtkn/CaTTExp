{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Presupposition (typed ⇒ well-formed type) on the closed BrepCoh
-- corpus, under Lift and LiftB (ledger S79; verification note §6).
-- By refl: all 15 terms accepted with well-formed types under both.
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
open import CaTTExp.Binder.LiftMixedLaw using (Γᶜ; chainᶜ; mixR; lawL₂; t₁; t₂)
import CaTTExp.Binder.LiftParallelJ as PJ
import CaTTExp.Binder.LiftParallelJAll as PJA
import CaTTExp.Binder.LiftParallelJ2 as PJ2
module CaTTExp.Binder.LiftBPresup where

module LC = Lift 𝕊
module LB = LiftB 𝕊
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.Typing LB.liftSigB as CTB
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
import CaTTExp.Binder.CheckErased LB.liftSigB CTB.cattSide (markᶜ headMark) as CEB
module CS = Signature LC.liftSig

-- A type is well-formed when its faces are typed at the type below,
-- recursively.
wf : (CS.Ctx → CS.Tm → Maybe CS.Ty) → CS.Ctx → CS.Ty → Bool
wf ty Γ CS.⋆ = true
wf ty Γ (CS.arr B s t) = at (ty Γ s) ∧ at (ty Γ t) ∧ wf ty Γ B
  where
  at : Maybe CS.Ty → Bool
  at (just B′) = B′ CS.==Ty B
  at nothing = false

-- accepted, and its type well-formed
pres : (CS.Ctx → CS.Tm → Maybe CS.Ty) → CS.Ctx → CS.Tm → List Bool
pres ty Γ t with ty Γ t
... | just A = true ∷ wf ty Γ A ∷ []
... | nothing = false ∷ []

corpus : List CS.Tm
corpus = t₁ ∷ t₂ ∷ chainᶜ ∷ mixR ∷ lawL₂ ∷ PJ.βc ∷ PJ.βIc ∷ PJ.Jc ∷ PJ.JNN ∷ PJA.Jc ∷ PJ2.γN ∷ PJ2.γR ∷ PJ2.ηγN ∷ PJ2.ηγR ∷ PJ2.J2 ∷ []

mapL : {A B : Set} → (A → B) → List A → List B
mapL f [] = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

oldP newP : List (List Bool)
oldP = mapL (pres CE.tyE Γᶜ) corpus
newP = mapL (pres CEB.tyE Γᶜ) corpus

all2 : List (List Bool)
all2 = tt2 15
  where
  tt2 : Nat → List (List Bool)
  tt2 zero = []
  tt2 (suc n) = (true ∷ true ∷ []) ∷ tt2 n

oldP-ok : oldP ≡ all2
oldP-ok = refl
newP-ok : newP ≡ all2
newP-ok = refl
