{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Presupposition counterexamples for LiftB, and the two fixes (ledger
-- S79; notes/conjectures/closed-binder-translation-verification.md §6).
-- Over Γ = (A, X, x, Z): β on T′ = ∀(V, v : U → V).V, body g ; v, with
-- the index stored plainly (βplain) or with U as U₄ (closed over Γ) and
-- g as the Λ with declared target U₄ (β4; same erasure). At the model
-- (U, 1_U), β4 is rejected by LiftB (before fix 1 it was accepted at an
-- ill-formed type); at (U₄, 1_{U₄}), β4′ is accepted by LiftB with a
-- well-formed type (before fix 2 its type was ill-formed) and rejected
-- by Lift. βplain is well-formed under both. All by refl.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kLeg; kBeta; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepLamFun using (tg; cmp)
import CaTTExp.Binder.Lift as Lift
import CaTTExp.Binder.LiftB as LiftB
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; vars; markᶜ)
open import CaTTExp.Binder.LiftMixedLaw using (Γ; TθU; Telg; Γᶜ; Pᶜ; upTel; stars; entry)
open import CaTTExp.Binder.LiftParallelJ using (U; g; gN; g₄; TelLg)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
module CaTTExp.Binder.LiftBArgs where

module LC = Lift 𝕊
module LB = LiftB 𝕊
module CS = Signature LC.liftSig
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.Typing LB.liftSigB as CTB
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
import CaTTExp.Binder.CheckErased LB.liftSigB CTB.cattSide (markᶜ headMark) as CEB

-- T′ = ∀(V, v : U → V).V, body c = g ; v : A → V, at σ = (U, 1_U).
TθV TelV : Ctx
TθV = ε ▸ ⋆ ▸ arr ⋆ U (bvar 0 0) ▸ tg ⋆ (bvar 0 0)
TelV = TθV ▸ tg ⋆ (var 0) ▸ tg (arr ⋆ (var 0) (bvar 0 0)) (cmp g (arr ⋆ (var 0) U) (bvar 0 0) (bvar 0 1))

idU : Tm
idU = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ U)

βO : Tm
βO = bnd (old (brep kBeta pt)) 0 TelV (⟨⟩ ,ₛ U ,ₛ idU)

-- Closed over all of Γ (p = 4), with the stored index written two
-- ways: plain (U and g closed minimally) and with U as U₄ (closed over
-- Γ) and g as the Λ_U with declared target U₄.
U₄ gD : CS.Tm
U₄ = CS.bnd (old (brep kAll pt) , 4 , 0) 0 (Pᶜ CS.⧺ LC.fromMaybe CS.ε (LC.liftTel₀ 4 Pᶜ TθU)) (vars 4)
gD = CS.bnd (old (brep kLam pt) , 4 , 1) 0 (Pᶜ CS.⧺ (CS.ε CS.▸ entry U₄) CS.⧺ upTel 1 TelLg) (vars 4)

UN : CS.Tm
UN = closeIn Γ U

mutual
  vb : CS.Tm → CS.Tm
  vb (CS.var i) = CS.bvar 0 i
  vb (CS.coh Q B σ) = CS.coh Q B (vbS σ)
  vb (CS.bnd f y Δ σ) = CS.bnd f y Δ (vbS σ)
  vb t = t
  vbS : CS.Sub → CS.Sub
  vbS CS.⟨⟩ = CS.⟨⟩
  vbS (σ CS.,ₛ t) = vbS σ CS.,ₛ vb t

-- replace closed subterms (at depth 0) a ↦ a′
mutual
  rp : CS.Tm → CS.Tm → CS.Tm → CS.Tm
  rp a a′ t = if t CS.==Tm a then a′ else rpIn a a′ t
  rpIn : CS.Tm → CS.Tm → CS.Tm → CS.Tm
  rpIn a a′ (CS.coh Q B σ) = CS.coh Q B (rpS a a′ σ)
  rpIn a a′ (CS.bnd f y Δ σ) = CS.bnd f y Δ (rpS a a′ σ)
  rpIn a a′ t = t
  rpS : CS.Tm → CS.Tm → CS.Sub → CS.Sub
  rpS a a′ CS.⟨⟩ = CS.⟨⟩
  rpS a a′ (σ CS.,ₛ t) = rpS a a′ σ CS.,ₛ rp a a′ t
rpY : CS.Tm → CS.Tm → CS.Ty → CS.Ty
rpY a a′ CS.⋆ = CS.⋆
rpY a a′ (CS.arr B s t) = CS.arr (rpY a a′ B) (rp a a′ s) (rp a a′ t)
rpT : CS.Tm → CS.Tm → CS.Ctx → CS.Ctx
rpT a a′ CS.ε = CS.ε
rpT a a′ (Δ CS.▸[ ms ] B) = rpT a a′ Δ CS.▸[ ms ] rpY a a′ B

TelLV : CS.Ctx
TelLV = LC.fromMaybe CS.ε (LC.liftTel₀ 4 Pᶜ TelV)

σᶜ : CS.Sub
σᶜ = vars 4 CS.,ₛ UN CS.,ₛ closeIn Γ idU

βplain β4 : CS.Tm
βplain = CS.bnd (old (brep kBeta pt) , 4 , 0) 0 (Pᶜ CS.⧺ TelLV) σᶜ
β4 = CS.bnd (old (brep kBeta pt) , 4 , 0) 0
       (Pᶜ CS.⧺ rpT (vb gN) (vb gD) (rpT (vb UN) (vb U₄) TelLV)) σᶜ

wf : (CS.Tm → Maybe CS.Ty) → CS.Ty → Bool
wf ty CS.⋆ = true
wf ty (CS.arr B s t) = at (ty s) ∧ at (ty t) ∧ wf ty B
  where
  at : Maybe CS.Ty → Bool
  at (just B′) = B′ CS.==Ty B
  at nothing = false

pres : (CS.Tm → Maybe CS.Ty) → CS.Tm → List Bool
pres ty t with ty t
... | just A = true ∷ wf ty A ∷ []
... | nothing = false ∷ []

probe : List Bool
probe = is-just (CE.tyE Γᶜ U₄) ∷ is-just (CE.tyE Γᶜ gD)
  ∷ (LC.uTm β4 ==Tm LC.uTm βplain)
  ∷ pres (CE.tyE Γᶜ) βplain ++ pres (CEB.tyE Γᶜ) βplain
  ++ pres (CE.tyE Γᶜ) β4 ++ pres (CEB.tyE Γᶜ) β4

-- β4 at the model (U₄, 1_{U₄}).
β4′ : CS.Tm
β4′ = CS.bnd (old (brep kBeta pt) , 4 , 0) 0
       (Pᶜ CS.⧺ rpT (vb gN) (vb gD) (rpT (vb UN) (vb U₄) TelLV))
       (vars 4 CS.,ₛ U₄ CS.,ₛ CS.coh (CS.ε CS.▸ CS.⋆) (CS.arr CS.⋆ (CS.var 0) (CS.var 0)) (CS.⟨⟩ CS.,ₛ U₄))

probe′ : List Bool
probe′ = pres (CE.tyE Γᶜ) β4′ ++ pres (CEB.tyE Γᶜ) β4′


checks-ok : probe ++ probe′ ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ []
checks-ok = refl
