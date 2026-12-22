{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- LiftB fails presupposition when an index stores two closures of one
-- open term (ledger S79; notes/conjectures/closed-binder-translation-
-- verification.md §5 item 3, §6). Over Γ = (A, X, x, Z), with
-- U = ∀(Y, y : A → Y).Y and its closures U₀ (over A) and U₄ (over Γ):
-- the β on Δ = (V, v : U₄ → V, w : U₀ → V), weight U₀, body 1_{U₀} ; w,
-- at the model (U₄, 1_{U₄}, 1_{U₄}).
--
-- The index is well typed. The lookup takes the first stored closure of
-- U, which is U₄, so the argument telescope asks for w : U₄ → V, while
-- the body is reused whole and still pastes at U₀. The β is accepted at
-- an ill-formed type. Control: with v : U₀ → V the index is
-- unambiguous, the β at (U₀, 1, 1) has a well-formed type, and the
-- model (U₄, 1, 1) is rejected. All by refl.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kLam; kBeta; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepLamFun using (tg; cmp)
open import CaTTExp.Binder.LiftClose 𝕊 using (vars; markᶜ)
open import CaTTExp.Binder.LiftMixedLaw using (Γᶜ; Pᶜ)
open import CaTTExp.Binder.LiftParallelJ using (U)
open import CaTTExp.Binder.LiftBArgs using (module LC; module LB; module CS; idU; U₄; UN; vb; rpY; pres)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
module CaTTExp.Binder.LiftBAmbig where

import CaTTExp.Binder.Typing LB.liftSigB as CTB
import CaTTExp.Binder.CheckErased LB.liftSigB CTB.cattSide (markᶜ headMark) as CEB

Tel : Ctx
Tel = ε ▸ ⋆ ▸ arr ⋆ U (bvar 0 0) ▸ arr ⋆ U (bvar 0 0) ▸ tg ⋆ (bvar 0 0)
        ▸ tg ⋆ U ▸ tg (arr ⋆ U (bvar 0 0)) (cmp idU (arr ⋆ U U) (bvar 0 0) (bvar 0 2))

TelC : CS.Ctx
TelC = LC.fromMaybe CS.ε (LC.liftTel₀ 4 Pᶜ Tel)

-- U₀ ↦ U₄ in entry n only.
rpAt : Nat → CS.Ctx → CS.Ctx
rpAt n CS.ε = CS.ε
rpAt n (Δ CS.▸[ ms ] B) =
  rpAt n Δ CS.▸[ ms ] (if CS.len Δ ==ℕ n then rpY (vb UN) (vb U₄) B else B)

idAt : CS.Tm → CS.Tm
idAt t = CS.coh (CS.ε CS.▸ CS.⋆) (CS.arr CS.⋆ (CS.var 0) (CS.var 0)) (CS.⟨⟩ CS.,ₛ t)

model : CS.Tm → CS.Sub
model t = vars 4 CS.,ₛ t CS.,ₛ idAt t CS.,ₛ idAt t

β : CS.Ctx → CS.Sub → CS.Tm
β T σ = CS.bnd (old (brep kBeta pt) , 4 , 0) 0 (Pᶜ CS.⧺ T) σ

lam : CS.Ctx → CS.Tm
lam T = CS.bnd (old (brep kLam pt) , 4 , 0) 0 (Pᶜ CS.⧺ T) (vars 4)

tyB : CS.Tm → Maybe CS.Ty
tyB = CEB.tyE Γᶜ

probe : List Bool
probe = is-just (tyB (lam (rpAt 1 TelC)))
  ∷ (LC.uTm (β (rpAt 1 TelC) (model U₄)) ==Tm LC.uTm (β TelC (model UN)))
  ∷ pres tyB (β (rpAt 1 TelC) (model U₄))
  ++ pres tyB (β TelC (model UN)) ++ pres tyB (β TelC (model U₄))

checks-ok : probe ≡ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ false ∷ []
checks-ok = refl
