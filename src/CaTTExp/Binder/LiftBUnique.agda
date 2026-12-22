{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- The stored-closure repair fails presupposition even when every
-- lookup is unique (ledger S79; the stored-outputs response, its §1).
-- Over Γ₅ = (A, X, x, Z, f : U₄ → A), with U = ∀(Y, y : A → Y).Y, U₀
-- its closure over A and U₄ its closure over (A, X, x, Z): map β on
-- the telescope (Y, y : A → Y), weight U₄, body f ; y : U₄ → Y, at the
-- model (A, 1_A). The index is well typed, U₄ occurs in it and U₀ does
-- not; its closures of U are all U₄, so the dictionary condition (U)
-- holds (by construction: the index is the minimal closure with U₀
-- replaced by U₄; the check below covers U₀ and U₄). LiftB accepts the β, but
-- its type is ill-formed: the generated projection's index needs A
-- alone, so the projection comes out of U₀, while the composite needs
-- one out of U₄. All by refl.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kLam; kBeta; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepLamFun using (tg; cmp)
open import CaTTExp.Binder.LiftClose 𝕊 using (vars; asIdx)
open import CaTTExp.Binder.LiftMixedLaw using (TθU; Γᶜ)
open import CaTTExp.Binder.LiftParallelJ using (U)
open import CaTTExp.Binder.LiftBArgs using (module LC; module LB; module CS; U₄; UN; vb; rpT; pres)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
open import CaTTExp.Binder.LiftClose 𝕊 using (markᶜ)
module CaTTExp.Binder.LiftBUnique where

import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.Typing LB.liftSigB as CTB
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
import CaTTExp.Binder.CheckErased LB.liftSigB CTB.cattSide (markᶜ headMark) as CEB

Γ₅ᶜ P₅ : CS.Ctx
Γ₅ᶜ = Γᶜ CS.▸ CS.arr CS.⋆ U₄ (CS.var 0)
P₅ = asIdx 5 Γ₅ᶜ

-- open telescope over Γ₅ (U written minimally; U₀ ↦ U₄ after closing)
Tel : Ctx
Tel = TθU ▸ tg ⋆ U ▸ tg (arr ⋆ U (bvar 0 0)) (cmp (var 4) (arr ⋆ U (var 0)) (bvar 0 0) (bvar 0 1))

TelC : CS.Ctx
TelC = rpT (vb UN) (vb U₄) (LC.fromMaybe CS.ε (LC.liftTel₀ 5 P₅ Tel))

idA : CS.Tm
idA = CS.coh (CS.ε CS.▸ CS.⋆) (CS.arr CS.⋆ (CS.var 0) (CS.var 0)) (CS.⟨⟩ CS.,ₛ CS.var 0)

lam β : CS.Tm
lam = CS.bnd (old (brep kLam pt) , 5 , 0) 0 (P₅ CS.⧺ TelC) (vars 5)
β = CS.bnd (old (brep kBeta pt) , 5 , 0) 0 (P₅ CS.⧺ TelC) (vars 5 CS.,ₛ CS.var 0 CS.,ₛ idA)

-- U₀ does not occur in the closed index; U₄ does.
mutual
  occT : CS.Tm → CS.Ctx → Bool
  occT a CS.ε = false
  occT a (Δ CS.▸[ _ ] B) = occT a Δ ∨ occY a B
  occY : CS.Tm → CS.Ty → Bool
  occY a CS.⋆ = false
  occY a (CS.arr B s t) = occY a B ∨ occM a s ∨ occM a t
  occM : CS.Tm → CS.Tm → Bool
  occM a t = (t CS.==Tm a) ∨ inn t
    where
    inn : CS.Tm → Bool
    inn (CS.coh _ _ σ) = occS a σ
    inn (CS.bnd _ _ _ σ) = occS a σ
    inn _ = false
  occS : CS.Tm → CS.Sub → Bool
  occS a CS.⟨⟩ = false
  occS a (σ CS.,ₛ t) = occS a σ ∨ occM a t

probe : List Bool
probe = is-just (CE.tyE Γ₅ᶜ U₄) ∷ is-just (CEB.tyE Γ₅ᶜ lam)
  ∷ occT (vb UN) TelC ∷ occT (vb U₄) TelC
  ∷ pres (CEB.tyE Γ₅ᶜ) β

checks-ok : probe ≡ true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ []
checks-ok = refl
