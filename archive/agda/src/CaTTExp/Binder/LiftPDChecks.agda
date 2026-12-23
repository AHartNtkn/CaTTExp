{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Closed binders with positional outputs and checked declarations
-- (`Binder/LiftPD`; ledger S79,
-- notes/conjectures/closed-binder-translation-verification.md §9) on
-- every earlier closed example and counterexample. By refl.
--
--   * The response's §1 (`Binder/LiftBUnique`): `LiftB` accepts that
--     β at an ill-formed type; `LiftP` accepts it with a well-formed
--     type.
--   * K5 (`Binder/LiftBAmbig`): the β at (U₄, 1, 1) is rejected; the
--     control is typed with a well-formed type.
--   * `Binder/LiftBArgs`: the same verdicts as under `LiftB`. Padding
--     the index with placeholder targets does not change the verdicts
--     (placeholder-only indices keep the positional test).
--   * Regression: the ten terms of `Binder/LiftBRegress` get the same
--     verdicts and types as under `Lift`; its five typed terms are
--     typed.
--   * Presupposition: the 15-term corpus of `Binder/LiftBPresup` is
--     typed with well-formed types.
--   * §3 of the analysis: declaring only the middle object of map β's
--     composite to be U₄ (well typed, same erasure) is rejected; the
--     same index with the declaration on an unused later target is
--     accepted with a well-formed type. (`LiftP` accepts the first at
--     an ill-formed type.)
-- The 2-cell β/η example is `Binder/LiftPDExamples`.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
import CaTTExp.Binder.LiftPD as LiftPD
open import CaTTExp.Binder.LiftClose 𝕊 using (markᶜ)
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
open import CaTTExp.Binder.LiftMixedLaw using (Γᶜ; Pᶜ; TelL; argsx; entry; stars; upTel; chainᶜ; mixR; lawL₂; t₁; t₂)
open import CaTTExp.Binder.Brep using (brep; kBeta; pt)
import CaTTExp.Binder.LiftP as LiftP
import CaTTExp.Binder.LiftParallelJ as PJ
import CaTTExp.Binder.LiftParallelJAll as PJA
import CaTTExp.Binder.LiftParallelJ2 as PJ2
open import CaTTExp.Binder.LiftBArgs using (module LC; module CS; U₄; UN; vb; βplain; β4; β4′; rpT; TelLV; gD; σᶜ)
import CaTTExp.Binder.LiftBAmbig as Amb
import CaTTExp.Binder.LiftBUnique as Uni
module CaTTExp.Binder.LiftPDChecks where
open Signature 𝕊 using (_==Tm_)

module LP = LiftPD.Tower 𝕊 (markᶜ headMark)
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.Typing LP.liftSigD as CTP
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
import CaTTExp.Binder.CheckErased LP.liftSigD CTP.cattSide (markᶜ headMark) as CEP

wf : (CS.Tm → Maybe CS.Ty) → CS.Ty → Bool
wf ty CS.⋆ = true
wf ty (CS.arr B s t) = at (ty s) ∧ at (ty t) ∧ wf ty B
  where
  at : Maybe CS.Ty → Bool
  at (just B′) = B′ CS.==Ty B
  at nothing = false

-- accepted, and then whether its type is well-formed
pres : (CS.Tm → Maybe CS.Ty) → CS.Tm → List Bool
pres ty t with ty t
... | just A = true ∷ wf ty A ∷ []
... | nothing = false ∷ []

-- The response's §1: index typed, U₀ absent from it, U₄ present; the
-- β accepted with a well-formed type.
unique : List Bool
unique = is-just (CEP.tyE Uni.Γ₅ᶜ Uni.lam) ∷ Uni.occT (vb UN) Uni.TelC ∷ Uni.occT (vb U₄) Uni.TelC
  ∷ pres (CEP.tyE Uni.Γ₅ᶜ) Uni.β

unique-ok : unique ≡ true ∷ false ∷ true ∷ true ∷ true ∷ []
unique-ok = refl

-- K5: the index typed; the β at (U₄, 1, 1) rejected; the control typed
-- and well-formed; the control β at the model U₄ rejected.
k5 : List Bool
k5 = is-just (CEP.tyE Γᶜ (Amb.lam (Amb.rpAt 1 Amb.TelC)))
  ∷ pres (CEP.tyE Γᶜ) (Amb.β (Amb.rpAt 1 Amb.TelC) (Amb.model U₄))
  ++ pres (CEP.tyE Γᶜ) (Amb.β Amb.TelC (Amb.model UN)) ++ pres (CEP.tyE Γᶜ) (Amb.β Amb.TelC (Amb.model U₄))

k5-ok : k5 ≡ true ∷ false ∷ true ∷ true ∷ false ∷ []
k5-ok = refl

-- LiftBArgs: βplain well-formed; β4 rejected; β4′ well-formed.
args : List Bool
args = pres (CEP.tyE Γᶜ) βplain ++ pres (CEP.tyE Γᶜ) β4 ++ pres (CEP.tyE Γᶜ) β4′

args-ok : args ≡ true ∷ true ∷ false ∷ true ∷ true ∷ []
args-ok = refl

same : CS.Ctx → CS.Tm → Bool
same Γ t = go (CE.tyE Γ t) (CEP.tyE Γ t)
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
  ∷ is-just (CEP.tyE Γᶜ PJ.Jc) ∷ is-just (CEP.tyE Γᶜ PJ.βIc) ∷ is-just (CEP.tyE Γᶜ PJA.Jc)
  ∷ is-just (CEP.tyE Γᶜ PJ2.J2) ∷ is-just (CEP.tyE Γᶜ PJ2.ηγR) ∷ []

regress-ok : regress ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true
  ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
regress-ok = refl

corpus : List CS.Tm
corpus = t₁ ∷ t₂ ∷ chainᶜ ∷ mixR ∷ lawL₂ ∷ PJ.βc ∷ PJ.βIc ∷ PJ.Jc ∷ PJ.JNN ∷ PJA.Jc ∷ PJ2.γN ∷ PJ2.γR ∷ PJ2.ηγN ∷ PJ2.ηγR ∷ PJ2.J2 ∷ []

presAll : List CS.Tm → List Bool
presAll [] = []
presAll (t ∷ ts) = pres (CEP.tyE Γᶜ) t ++ presAll ts

trues : Nat → List Bool
trues zero = []
trues (suc n) = true ∷ trues n

presup-ok : presAll corpus ≡ trues 30
presup-ok = refl

-- §3: map β on (Y, y : A → Y), weight A, body y, at (X, x), with k
-- placeholder targets and then the declaration U₄. k = 0 declares the
-- middle object of the composite.
βD : Nat → CS.Tm
βD k = CS.bnd (old (brep kBeta pt) , 4 , suc k) 0 (Pᶜ CS.⧺ (stars k CS.ε CS.▸ entry U₄) CS.⧺ upTel (suc k) TelL) argsx

module LPo = LiftP 𝕊
import CaTTExp.Binder.Typing LPo.liftSigP as CTPo
import CaTTExp.Binder.CheckErased LPo.liftSigP CTPo.cattSide (markᶜ headMark) as CEPo

middle : List Bool
middle = pres (CEPo.tyE Γᶜ) (βD 0) ++ pres (CEP.tyE Γᶜ) (βD 0) ++ pres (CEP.tyE Γᶜ) (βD 2)

middle-ok : middle ≡ true ∷ false ∷ false ∷ true ∷ true ∷ []
middle-ok = refl

-- The rejection is not a cut-off: the middle-object index is rejected
-- at higher levels too, and its declaration is well typed with the
-- erasure of the default head.
βD0 : CS.Tm
βD0 = βD 0
idx0 : CS.Ctx
idx0 = Pᶜ CS.⧺ (CS.ε CS.▸ entry U₄) CS.⧺ upTel 1 TelL

higher : List Bool
higher = LP.sideAt 17 (old (brep kBeta pt) , 4 , 1) 0 idx0 ∷ LP.sideAt 24 (old (brep kBeta pt) , 4 , 1) 0 idx0
  ∷ is-just (CEP.tyE Γᶜ U₄) ∷ (LC.uTm U₄ ==Tm LC.uTm UN) ∷ []

higher-ok : higher ≡ false ∷ false ∷ true ∷ true ∷ []
higher-ok = refl


-- Placeholder padding: `LiftBArgs`'s βplain and β4 with k placeholder
-- targets (and no declaration) get the verdicts of the unpadded terms.
-- β4 is rejected by the positional test; padding must not move it to
-- the erasure-read test (review of PR 1689).
pad : Nat → CS.Ctx → CS.Tm
pad k T = CS.bnd (old (brep kBeta pt) , 4 , k) 0 (Pᶜ CS.⧺ stars k CS.ε CS.⧺ upTel k T) σᶜ

padded : List Bool
padded = pres (CEP.tyE Γᶜ) (pad 1 TelLV) ++ pres (CEP.tyE Γᶜ) (pad 2 TelLV)
  ++ pres (CEP.tyE Γᶜ) (pad 1 (rpT (vb PJ.gN) (vb gD) (rpT (vb UN) (vb U₄) TelLV)))
  ++ pres (CEP.tyE Γᶜ) (pad 2 (rpT (vb PJ.gN) (vb gD) (rpT (vb UN) (vb U₄) TelLV)))

padded-ok : padded ≡ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ []
padded-ok = refl
