{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- (c″): the ∀-clause cells and both inverse laws at ℕ, closed
-- (ledger S79; notes/catt-aesthetic-audit.md §3.7).
--
-- `closeIn ε` (CaTTExp.Binder.LiftClose: every binder occurrence closed
-- over the shortest prefix it needs, here none) applied to the open
-- terms of LiftForallLawNat / LiftForallLawNatTop / LiftForallLawNatRev
-- gives closed BrepCoh terms (Lift.liftSig over BrepCoh). `checks`
-- tests, with the certified checker of closed BrepCoh with erased
-- derivations (CaTTExp.Binder.CheckErased; coherence side condition
-- cattSide of liftSig; marks read through unclose, `markᶜ headMark`,
-- as in LiftFullExamples), that each has exactly the closed type:
-- cmp, cmpI, LAW : cmp ∗ cmpI ⇛ id, LAWI : cmpI ∗ cmp ⇛ id, then
-- two negatives (expected false): LAW at the swapped type, and the
-- closed LAW chain with Λ on the body law dropped, which the checker
-- itself rejects. Evaluated by the compiled
-- run tools/agda-run/LiftForallLawClosedRun.agda.
--
-- Scope: over the empty context every binder occurrence closes with
-- p = m = 0, so `closeIn ε` is the plain relabelling b ↦ (b, 0, 0)
-- here (checked in a scratch run at review: syntactically equal, and
-- unclose gives back the open term). So this checks only that
-- liftSig's p = 0 interface types these terms as BrepCoh does; it says
-- nothing about closure with parameters or declared targets (§3.4.1).
-- The marks are the open head mark judgment read through unclose
-- (`markᶜ`; its substitution stability is not assembled, LiftClose).
-- LAW's and LAWI's boundaries (cmp ∗ cmpI, id) are pinned in the open
-- runs (LiftForallLawNatTop, LiftForallLawNatRev). The laws for two
-- different closures T₁ ≠ T₂ (CaTTExp.Binder.LiftForallCmp's φ, ψ) are
-- not built. Run time about 3 minutes.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊; ℕ)
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Lift as Lift
import CaTTExp.Binder.BrepLamFun as LF
open import CaTTExp.Binder.LiftForallLawNat using (cmpC; cmpIC; φφ; idN; NN; Λa; Λα)
open import CaTTExp.Binder.LiftForallLawNatTop using (LAW; dropped)
open import CaTTExp.Binder.BrepLamFun using (comp3)
open import CaTTExp.Binder.LiftForallLawNatRev using (LAWI)
import CaTTExp.Binder.Paste3 𝕊 as P3
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; closeTyIn; markᶜ)
module CaTTExp.Binder.LiftForallLawClosed where
open Signature 𝕊
module LC = Lift 𝕊
module CS = Signature LC.liftSig
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE

okCl : Tm → Ty → Bool
okCl t A with CE.tyE CS.ε (closeIn ε t)
... | just B = B CS.==Ty closeTyIn ε A
... | nothing = false

isJustC : {A : Set} → Maybe A → Bool
isJustC (just _) = true
isJustC nothing  = false

c3T : P3.C3 → Ty
c3T c = P3.ty3 ℕ ℕ c

checks : List Bool
checks = okCl cmpC (arr NN φφ idN) ∷ okCl cmpIC (arr NN idN φφ)
  ∷ okCl (P3.ct LAW) (c3T LAW) ∷ okCl (P3.ct LAWI) (c3T LAWI)
  ∷ okCl (P3.ct LAW) (P3.ty3 ℕ ℕ (P3.c3 (P3.ct LAW) (P3.cu LAW) (P3.cs LAW) (P3.h0 LAW) (P3.h1 LAW)))
  ∷ isJustC (CE.tyE CS.ε (closeIn ε (P3.ct (comp3 ℕ ℕ dropped))))
  ∷ []
