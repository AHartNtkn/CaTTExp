{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- The loop cancellation J(R, N) ∗ J′(N, R) ⇛ id_R in closed BrepCoh,
-- with shared declared heads (ledger S79 (b′);
-- notes/conjectures/closed-binder-comparison-verification.md §4 item 2).
--
-- J(R, N) = ρ⁻¹_R ∗ β⁻_R ∗ β_N ∗ ρ_N (Binder/LiftParallelJ's cells,
-- here composed right-nested with pure unitors, so not the same term
-- as LiftParallelJ.Jc; the two differ by a coherence) and its
-- literal reverse J′(N, R) = ρ⁻¹_N ∗ β⁻_N ∗ β_R ∗ ρ_R share the head
-- Λ_H(N ; y): β_R is β at the same body and model as β⁻_R, closed over
-- all of Γ with R's Λ head declared in its instantiated face. Then
-- J ∗ J′ ⇛ id_R by cancelling from the middle out:
--
--   ρ_N ∗ ρ⁻¹_N ⇛ id        (coherence)
--   β_N ∗ β⁻_N ⇛ id         (lawR, plain closure)
--   β⁻_R ∗ β_R ⇛ id         (lawL with 19 target entries, 7 of them
--                            declared: β⁻ as β⁻_R, β as β_R, and R's
--                            Λ head at its 5 face occurrences)
--   ρ⁻¹_R ∗ ρ_R ⇛ id        (coherence)
--
-- The 3-cell is built as a pure CaTT term over placeholders with
-- CaTTExp.Naturality.DimOneInv's list cancellation (lawOf), typed there
-- by the certified pure checker, then embedded, closed and substituted
-- by the closed cells; the certified checker of closed BrepCoh types
-- the result at exactly J ∗ J′ ⇛ id_R. Negative: the same 3-cell with
-- the undeclared lawL is rejected. In this instance the response's own
-- choice of J′ (sharing Λ_H(R ; y)) coincides with this one: `lift`
-- recloses a binder body inside an index minimally, so Λ_H(R ; y) and
-- Λ_H(N ; y) are the same closed term. The cancellation needs the
-- shared head only when the two Λ_H's closed indices differ. One
-- instance. `probeL` and `probeC` are evaluated by the compiled run
-- tools/agda-run/LiftLoopCancelRun.agda (refl exhausts memory).
------------------------------------------------------------------------
module CaTTExp.Binder.LiftLoopCancel where

open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Naturality.DimOneInv using (rnC)
import CaTTExp.Binder.LiftLoopCancelPure as Ph
open import CaTTExp.Binder.Brep using (brep; kLam; kBeta; kBetaI; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Lift as Lift
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; closeTyIn; closeCtx; vars; markᶜ)
open import CaTTExp.Binder.Pasting 𝕊 using (embTm; embTy; embCtx)
open import CaTTExp.Binder.LiftMixedLaw using (Γ; occTy; code; Γᶜ; Pᶜ; upTel; stars; entry; isJ; eqM)
open import CaTTExp.Binder.LiftParallelJ
  using (TelH; σH; βH; βIH; g₄; uN; uR; TelLH; argsH; βc; βIc; ρI; ρ; at₁; tgtT; srcT)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
module LC = Lift 𝕊
module CS = Signature LC.liftSig
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
open CS using () renaming (Tm to Tmᶜ; Ty to Tyᶜ; Ctx to Ctxᶜ; Sub to Subᶜ)

tyc : Tmᶜ → Maybe Tyᶜ
tyc = CE.tyE Γᶜ

------------------------------------------------------------------------
-- Closed cells.

βIN βR ρIN ρR lawRN : Tmᶜ
βIN = closeIn Γ βIH
βR  = CS.bnd (old (brep kBeta pt) , 4 , 5) 0 (Pᶜ CS.⧺ (stars 4 CS.ε CS.▸ entry g₄) CS.⧺ upTel 5 TelLH) argsH
ρIN = at₁ uN ρI   -- typed in probeL; not used in the loop
ρR  = at₁ uR ρ
lawRN = closeIn Γ (bnd (law lawR pBeta pt) 0 TelH σH)

-- lawL's output occurrences, in lift's order.
codesL : List Nat
codesL = mapL code (occTy (bres (law lawL pBeta pt) 0 TelH))
  where
  mapL : {A B : Set} → (A → B) → List A → List B
  mapL f [] = []
  mapL f (x ∷ xs) = f x ∷ mapL f xs

-- lawL with declared targets: the 20 occurrences are (∀, Λ, π) of the
-- face R ; 1 (twice), of R ; 1 and of Λ_H ; π inside the composite,
-- β⁻, (∀, Λ, π) of R ; 1, β, (∀, Λ, π) of R ; 1 in the identity. R's Λ
-- head (positions 1, 4, 7, 14, 18), β⁻ (12) and β (16) are declared.
tgtsOf : List (Maybe Tmᶜ) → Ctxᶜ
tgtsOf = go CS.ε
  where
  go : Ctxᶜ → List (Maybe Tmᶜ) → Ctxᶜ
  go Δ [] = Δ
  go Δ (nothing ∷ ts) = go (Δ CS.▸ CS.⋆) ts
  go Δ (just t ∷ ts) = go (Δ CS.▸ entry t) ts

declL : List (Maybe Tmᶜ)
declL = nothing ∷ just g₄ ∷ nothing ∷ nothing ∷ just g₄ ∷ nothing ∷ nothing ∷ just g₄ ∷ nothing
      ∷ nothing ∷ nothing ∷ nothing ∷ just βIc ∷ nothing ∷ just g₄ ∷ nothing ∷ just βR ∷ nothing ∷ just g₄ ∷ []

lawLR : Tmᶜ
lawLR = CS.bnd (law lawL pBeta pt , 4 , 19) 0 (Pᶜ CS.⧺ tgtsOf declL CS.⧺ upTel 19 TelLH) argsH

probeL : List Bool
probeL = isJ (tyc βIN) ∷ isJ (tyc βR) ∷ isJ (tyc ρIN) ∷ isJ (tyc ρR) ∷ isJ (tyc lawRN) ∷ isJ (tyc lawLR)
  ∷ (srcT (tyc βR) CS.==Tm tgtT (tyc βIc)) ∷ (tgtT (tyc βR) CS.==Tm srcT (tyc βIc))
  ∷ []

-- Embedded, closed and substituted.
hpᶜ : Tmᶜ
hpᶜ = tgtT (tyc βIc)

σL : Subᶜ
σL = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ CS.var 1 CS.,ₛ uR CS.,ₛ uN CS.,ₛ hpᶜ
       CS.,ₛ βIc CS.,ₛ βc CS.,ₛ βIN CS.,ₛ βR CS.,ₛ lawRN CS.,ₛ lawLR

clo : P.Tm → Tmᶜ
clo t = closeIn (embCtx Ph.Ξ) (embTm t) CS.[ σL ]tm

loopᶜ Jᶜ J′ᶜ : Tmᶜ
loopᶜ = clo Ph.loop
Jᶜ  = clo (rnC Ph.L₁)
J′ᶜ = clo (rnC Ph.L₂)

probeC : List Bool
probeC = Ph.okP
  ∷ eqM (tyc Jᶜ) (just (CS.arr (CS.arr CS.⋆ (CS.var 0) (CS.var 1)) uR uN))
  ∷ eqM (tyc J′ᶜ) (just (CS.arr (CS.arr CS.⋆ (CS.var 0) (CS.var 1)) uN uR))
  ∷ eqM (tyc loopᶜ) (just (closeTyIn (embCtx Ph.Ξ) (embTy Ph.loopTy) CS.[ σL ]ty))
  ∷ []

-- Negative: the loop with the undeclared lawL (occurrences closed
-- minimally, so its type is about other heads) in Mr's place.
loopBad : Tmᶜ
loopBad = closeIn (embCtx Ph.Ξ) (embTm Ph.loop) CS.[ σB ]tm
  where
  σB : Subᶜ
  σB = CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ CS.var 1 CS.,ₛ uR CS.,ₛ uN CS.,ₛ hpᶜ
         CS.,ₛ βIc CS.,ₛ βc CS.,ₛ βIN CS.,ₛ βR CS.,ₛ lawRN CS.,ₛ closeIn Γ (bnd (law lawL pBeta pt) 0 TelH σH)

checks : List Bool
checks = probeL ++ probeC ++ (isJ (tyc loopBad) ∷ [])
