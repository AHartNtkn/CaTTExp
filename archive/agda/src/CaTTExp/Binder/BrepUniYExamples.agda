------------------------------------------------------------------------
-- Checks of uni_y over BREP with BrepCoh (ledger S52 (b3), B.1 step 5):
-- CaTTExp.Binder.BrepUniYTr's translation at INIT's uni_y, at every
-- operation of ℕ and of the even/odd naturals (from a sort, and from
-- the X-free source ⊤).
--
-- `checks` is evaluated by the compiled runner
-- tools/agda-run/BrepUniYRun.agda (a `refl` proof cannot afford it).
-- Per case (Δ, y), with the certified checker CaTTExp.Binder.CheckWith
-- at the head mark judgment of BrepCoh's `cohInv?` (so (DES) applies to
-- the laws):
--
--   1. (up to entry marks, none in these telescopes) the BREP context of uni_y's arguments (BrepUniYTr.ΓB) is the
--      translation of INIT's (the opened `args uniY y Δ`);
--   2. the cell types at exactly its recorded type (every step of the
--      paste types: the vertical composite checks all of them);
--   3. the translation of INIT's uni_y term types at exactly the
--      translation of INIT's uni_y type;
--   4. the end conversion K_a ⇛ o_L ◃ u_i types;
--   5. every coherence in the cell has a head-free context and type
--      (heads only in substitutions, ledger S67), and no coherence in a
--      substitution or binder telescope is `junk` (checks 2–3 reject it
--      anywhere);
--   then parts (diagnostics; 2 covers them): from a sort, the end
--   conversion K_b ⇛ u_j ▹ y, E_o and E⁻_o (with their reverses), S2
--   and S5 (10 checks in all); from an X-free source, E_o and E⁻_o
--   (with reverses), S2 and S5 (9 checks).
--
-- `caseP` (below) does the same at telescopes with parameters, built by
-- `In Γp` over BrepUniYTr.ΓBp Γp Δ, with extra diagnostics.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Init using (Former; uni; uniY; module Construction)
import CaTTExp.Binder.InitExamples as IE
open IE using (NK; ⊤c; Δℕ; Δeo)
open import CaTTExp.Binder.BrepInitCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh using (cohInv?)

module CaTTExp.Binder.BrepUniYExamples where

import CaTTExp.Binder.Syntax NK Former as I
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
import CaTTExp.Binder.CheckWith 𝕊 cattSide headMark as H
open import CaTTExp.Binder.BrepUniYTr
import CaTTExp.Binder.BrepUniYGen as UG
import CaTTExp.Binder.Paste3 𝕊 as P3

tyH : Ctx → Tm → Maybe Ty
tyH Γ t = H.infer Γ t >>= λ r → just (fst r)

tyEq : Maybe Ty → Maybe Ty → Bool
tyEq (just A) (just B) = A ==Ty B
tyEq _ _ = false

ctxEq : Ctx → Ctx → Bool
ctxEq ε ε = true
ctxEq (Γ ▸[ _ ] A) (Δ ▸[ _ ] B) = ctxEq Γ Δ ∧ (A ==Ty B)
ctxEq _ _ = false

-- Every coherence in a term has a head-free context and type (heads
-- only in its substitution; ledger S67), and none is the empty-context
-- `junk` placeholder.
mutual
  hfTm : Tm → Bool
  hfTm (var _) = true
  hfTm (bvar _ _) = false
  hfTm (cst _) = false
  hfTm (bnd _ _ _ _) = false
  hfTm (coh Q A σ) = hfCtx Q ∧ hfTy A
  hfTy : Ty → Bool
  hfTy ⋆ = true
  hfTy (arr A a b) = hfTy A ∧ (hfTm a ∧ hfTm b)
  hfCtx : Ctx → Bool
  hfCtx ε = true
  hfCtx (Q ▸[ _ ] A) = hfCtx Q ∧ hfTy A
mutual
  cohOK : Tm → Bool
  cohOK (coh ε ⋆ ⟨⟩) = false
  cohOK (coh Q A σ) = (hfCtx Q ∧ hfTy A) ∧ cohOKs σ
  cohOK (bnd _ _ D σ) = cohOKT D ∧ cohOKs σ
  cohOK _ = true
  cohOKs : Sub → Bool
  cohOKs ⟨⟩ = true
  cohOKs (σ ,ₛ t) = cohOKs σ ∧ cohOK t
  cohOKT : Ctx → Bool
  cohOKT ε = true
  cohOKT (D ▸[ _ ] A) = cohOKT D ∧ cohOKTy A
  cohOKTy : Ty → Bool
  cohOKTy ⋆ = true
  cohOKTy (arr A a b) = cohOKTy A ∧ (cohOK a ∧ cohOK b)

-- INIT's uni_y at y over ΔI, in the opened argument telescope.
ΓuI : I.Ctx → I.Ctx
ΓuI ΔI = I.openTel 0 (Construction.args NK Former (λ b → b) (λ _ → true) uniY 0 ΔI)

open import CaTTExp.Binder.BrepUniYMemo using (Memo)

caseGo : I.Ctx → Nat → Ctx → Ctx → Memo → List Bool
caseGo ΔI y Δ Γ M =
  ctxEq Γ (trCtx (ΓuI ΔI))
  ∷ UG.ok3′ Δ y Γ M Γ (UG.xU Δ y Γ M) (UG.y0 Δ y Γ M) (UG.uniYCC Δ y Γ M)
  ∷ tyEq (tyH Γ (trTm uY)) (IE.tyOf (ΓuI ΔI) uY >>= λ A → just (trTy A))
  ∷ is-just (tyH Γ (UG.ca Δ y Γ M))
  ∷ cohOK (UG.uniYTm Δ y Γ M)
  ∷ parts (UG.sortSource Δ y Γ M)
  where
  m = I.len ΔI
  uY = I.bnd uniY y ΔI (I.fresh 0 (m + m + m))
  okW : UG.Bi Δ y Γ M → Bool
  okW b = UG.ok3′ Δ y Γ M Γ (UG.srcS Δ y Γ M) (UG.Li Δ y Γ M) (fst b) ∧ UG.ok3′ Δ y Γ M Γ (UG.srcS Δ y Γ M) (UG.Li Δ y Γ M) (snd b)
  okH : UG.Bi Δ y Γ M → Bool
  okH b = UG.ok3′ Δ y Γ M Γ (UG.srcS Δ y Γ M) (UG.y0 Δ y Γ M) (fst b) ∧ UG.ok3′ Δ y Γ M Γ (UG.srcS Δ y Γ M) (UG.y0 Δ y Γ M) (snd b)
  parts : Bool → List Bool
  parts true  = is-just (tyH Γ (UG.cb Δ y Γ M)) ∷ UG.okT Δ y Γ M (UG.EoB Δ y Γ M) ∷ UG.okT Δ y Γ M (UG.EIoB Δ y Γ M)
              ∷ UG.ok3′ Δ y Γ M Γ (UG.x0 Δ y Γ M) (UG.y0 Δ y Γ M) (fst (fst (UG.S2B Δ y Γ M)))
              ∷ UG.ok3′ Δ y Γ M Γ (UG.x0 Δ y Γ M) (UG.y0 Δ y Γ M) (fst (fst (UG.S5B Δ y Γ M))) ∷ []
  parts false = okW (UG.EoBB Δ y Γ M) ∷ okW (UG.EIoBB Δ y Γ M) ∷ okH (UG.S2BB Δ y Γ M) ∷ okH (UG.S5BB Δ y Γ M) ∷ []

caseΓ : I.Ctx → Nat → Ctx → Ctx → List Bool
caseΓ ΔI y Δ Γ = caseGo ΔI y Δ Γ (UG.memo Δ y Γ dummy)

case : I.Ctx → Nat → List Bool
case ΔI y = caseΓ ΔI y (trCtx ΔI) (ΓB (trCtx ΔI))

checksℕz checksℕs checksEOz checksEOs checksEOt : List Bool
checksℕz  = case Δℕ 1
checksℕs  = case Δℕ 2
checksEOz = case Δeo 2
checksEOs = case Δeo 3
checksEOt = case Δeo 4

------------------------------------------------------------------------
-- Telescopes with parameters (S52 (b4)(i)). uni_y's image is built
-- over ΓBp Γp Δ (Γp the ambient context, Δ's parameters) by `In Γp`.
-- Checks: 1. (up to entry marks, none here) the generic context is
-- INIT's (ambient context, then the opened arguments); 2. the
-- translation of INIT's uni_y term has exactly the translation of
-- INIT's type, under the head mark judgment; 3. every coherence in it
-- is head-free and not junk; then diagnostics (2 covers them): INIT
-- types the term, the image types, the cell types, the end conversion
-- K_a types, the cell's coherences, and the parts as in `caseGo`.
--
-- P1: Γp = (C : ⋆), Δ = (X : ⋆, a : C → X, s : X → X).
-- P2: Γp = (D : ⋆, C : ⋆), Δ = (X : ⋆, Y : ⋆, a : C → X, f : X → Y):
--     two parameters, the used one not var 0, an unused one, and an
--     operation between distinct sorts.

ΓIp ΓIq : I.Ctx
ΓIp = I.ε I.▸ I.⋆
ΓIq = I.ε I.▸ I.⋆ I.▸ I.⋆

ΔIp ΔIq : I.Ctx
ΔIp = I.ε I.▸ I.⋆ I.▸ I.arr I.⋆ (I.var 0) (I.bvar 0 0) I.▸ I.arr I.⋆ (I.bvar 0 0) (I.bvar 0 0)
ΔIq = I.ε I.▸ I.⋆ I.▸ I.⋆ I.▸ I.arr I.⋆ (I.var 1) (I.bvar 0 0) I.▸ I.arr I.⋆ (I.bvar 0 0) (I.bvar 0 1)

caseP : I.Ctx → I.Ctx → Nat → List Bool
caseP ΓI ΔI y =
  ctxEq Γ (trCtx ΓuIp)
  ∷ tyEq (tyH Γ (In.trTm Γp uY)) (IE.tyOf ΓuIp uY >>= λ A → just (trTy A))
  ∷ cohOK (In.trTm Γp uY)
  ∷ is-just (IE.tyOf ΓuIp uY)                    -- diagnostics: INIT types it
  ∷ is-just (tyH Γ (In.trTm Γp uY))              -- the image types
  ∷ UG.ok3′ Δp y Γ M Γ (UG.xU Δp y Γ M) (UG.y0 Δp y Γ M) (UG.uniYCC Δp y Γ M)
  ∷ is-just (tyH Γ (UG.ca Δp y Γ M))
  ∷ cohOK (UG.uniYTm Δp y Γ M)
  ∷ parts (UG.sortSource Δp y Γ M)
  where
  m = I.len ΔI
  p = I.len ΓI
  Γp = trCtx ΓI
  Δp = trCtx ΔI
  Γ = ΓBp Γp Δp
  ΓuIp = ΓI I.⧺ I.openTel p (Construction.args NK Former (λ b → b) (λ _ → true) uniY 0 ΔI)
  uY = I.bnd uniY y ΔI (I.fresh p (m + m + m))
  M = UG.memo Δp y Γ dummy
  okW : UG.Bi Δp y Γ M → Bool
  okW b = UG.ok3′ Δp y Γ M Γ (UG.srcS Δp y Γ M) (UG.Li Δp y Γ M) (fst b) ∧ UG.ok3′ Δp y Γ M Γ (UG.srcS Δp y Γ M) (UG.Li Δp y Γ M) (snd b)
  okH : UG.Bi Δp y Γ M → Bool
  okH b = UG.ok3′ Δp y Γ M Γ (UG.srcS Δp y Γ M) (UG.y0 Δp y Γ M) (fst b) ∧ UG.ok3′ Δp y Γ M Γ (UG.srcS Δp y Γ M) (UG.y0 Δp y Γ M) (snd b)
  parts : Bool → List Bool
  parts true  = is-just (tyH Γ (UG.cb Δp y Γ M)) ∷ UG.okT Δp y Γ M (UG.EoB Δp y Γ M) ∷ UG.okT Δp y Γ M (UG.EIoB Δp y Γ M)
              ∷ UG.ok3′ Δp y Γ M Γ (UG.x0 Δp y Γ M) (UG.y0 Δp y Γ M) (fst (fst (UG.S2B Δp y Γ M)))
              ∷ UG.ok3′ Δp y Γ M Γ (UG.x0 Δp y Γ M) (UG.y0 Δp y Γ M) (fst (fst (UG.S5B Δp y Γ M))) ∷ []
  parts false = okW (UG.EoBB Δp y Γ M) ∷ okW (UG.EIoBB Δp y Γ M) ∷ okH (UG.S2BB Δp y Γ M) ∷ okH (UG.S5BB Δp y Γ M) ∷ []

checksPa checksPs checksQa checksQf : List Bool
checksPa = caseP ΓIp ΔIp 1
checksPs = caseP ΓIp ΔIp 2
checksQa = caseP ΓIq ΔIq 2
checksQf = caseP ΓIq ΔIq 3
