{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- LiftPD: closed binders with positional outputs AND declarations
-- (ledger S79; the stored-outputs analysis,
-- notes/conjectures/answered/closed-binder-stored-outputs-analysis-
-- 2026-12-22.md §3, §4).
--
-- `Binder/LiftP` accepts a declared head when its erasure equals the
-- occurrence's. The analysis (§3) shows that this is unsound for
-- presupposition: a well-typed declaration of only the middle object of
-- map β's composite gives an ill-formed output
-- (`Binder/LiftPDChecks`). Its §4 gives the exact local condition:
-- equations between the boundary each selected head reads from its own
-- data and the slot it fills, at every argument incidence and every
-- arrow of the generic output and the generic argument telescope, plus
-- the local label conditions of every selected head. By §4's exactness
-- argument these equations hold iff the generic argument telescope is a
-- well-formed context and the generic output a well-formed type over
-- it, the heads in it typed by their own signature (boundaries read
-- from their own labels, never from an outer dictionary). This module
-- adds exactly that check to `LiftP`'s side condition:
--
--   bsideᴰ x y Δᶜ  =  LiftP.bsideᶜ x y Δᶜ  ∧  the closed argument
--     telescope, opened, is a well-formed context, and the closed
--     output, opened over it, is a well-formed type,
--
-- both decided by the kernel's own checker (`CheckErased`) for the
-- closed signature itself. The checker's recursion through the heads
-- of the output is made finite by fuel: the signature is the limit of
-- the tower sigAt n, in which level n + 1 checks outputs with level
-- n's checker, and level 0's guard rejects; a former occurrence uses
-- level `fuel Δᶜ` (fuel grows with the index). The analysis's rank
-- argument (§4, "Finiteness") says that the recursion through
-- generated heads terminates; the fuel bound is not proved to suffice,
-- so a too-small fuel could only reject, never accept wrongly: every
-- level's guard is a genuine check by the kernel's checker.
--
-- The mark function of the checker is a module parameter, as in
-- `CheckErased` (for closed BrepCoh: `markᶜ headMark`, as in the
-- checks). Formers are still heads: `liftSigD-laws` is `head-laws`.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.Typing
import CaTTExp.Binder.CheckErased

module CaTTExp.Binder.LiftPD (𝕊 : Signature) where

import CaTTExp.Binder.LiftP 𝕊 as LP
module S = Signature 𝕊
import CaTTExp.Binder.Syntax S.K LP.BL as L
open LP using (BL; fromMaybe; _≤ℕ_; refsOK; reopenP; argsM; resM; bargsᶜ; bresᶜ; _==BL_; ==BL-sound; embTy)

-- The closed signature with a given side condition (bargs, bres and
-- everything else are `LiftP`'s).
sigWith : (BL → Nat → L.Ctx → Bool) → Signature
sigWith side = record
  { K         = S.K
  ; _==K_     = S._==K_
  ; ==K-sound = S.==K-sound
  ; B         = BL
  ; _==B_     = _==BL_
  ; ==B-sound = ==BL-sound
  ; ty        = λ k → fromMaybe L.⋆ (embTy (S.ty k))
  ; Valid     = S.Valid
  ; valid?    = S.valid?
  ; bside     = side
  ; bargs     = bargsᶜ
  ; bres      = bresᶜ
  }

-- The size of an index (nodes), for the fuel.
mutual
  szTy : L.Ty → Nat
  szTy L.⋆           = 1
  szTy (L.arr A t u) = suc (szTy A + szTm t + szTm u)
  szTm : L.Tm → Nat
  szTm (L.coh Γ A σ)   = suc (szTel Γ + szTy A + szSub σ)
  szTm (L.bnd _ _ Δ σ) = suc (szTel Δ + szSub σ)
  szTm _               = 1
  szTel : L.Ctx → Nat
  szTel L.ε             = 1
  szTel (Δ L.▸[ _ ] A) = suc (szTel Δ + szTy A)
  szSub : L.Sub → Nat
  szSub L.⟨⟩       = 1
  szSub (σ L.,ₛ t) = suc (szSub σ + szTm t)

fuel : L.Ctx → Nat
fuel Δᶜ = szTel Δᶜ

module Tower (mark : L.Ctx → BM.Mark → L.Tm → Bool) where

  -- The generic argument telescope A (opened: its entry j becomes the
  -- variable j) is a well-formed context, and the generic output R
  -- opened over it is a well-formed type, for the kernel's checker of
  -- the closed signature with side condition `side`.
  okIface : (BL → Nat → L.Ctx → Bool) → L.Ctx → L.Ty → Bool
  okIface side A R =
    is-just (CE.checkCtx f Γ >>= λ { (CE.[_] w) → CE.checkTy f Γ w R′ >>= λ _ → just tt })
    where
    𝕋 = sigWith side
    module CT = CaTTExp.Binder.Typing 𝕋
    module CE = CaTTExp.Binder.CheckErased 𝕋 CT.cattSide mark
    Γ = L.openTel 0 A
    R′ = L.opTy 0 (L.fresh 0 (L.len A)) R
    f = suc (szTel A + szTy R)

  mutual
    -- level n's side condition
    sideAt : Nat → BL → Nat → L.Ctx → Bool
    sideAt n x y Δᶜ = LP.bsideᶜ x y Δᶜ ∧ guardAt n x y Δᶜ

    -- the generic interface type-checks with level n - 1's checker
    guardAt : Nat → BL → Nat → L.Ctx → Bool
    guardAt zero    x y Δᶜ = false
    guardAt (suc n) x y Δᶜ = okIface (sideAt n) (bargsᶜ x y Δᶜ) (bresᶜ x y Δᶜ)

    sigAt : Nat → Signature
    sigAt n = sigWith (sideAt n)

  -- Within the tower a level's heads are checked at that level.
  sideᴰ : BL → Nat → L.Ctx → Bool
  sideᴰ x y Δᶜ = sideAt (fuel Δᶜ) x y Δᶜ

  liftSigD : Signature
  liftSigD = sigWith sideᴰ

  open import CaTTExp.Binder.Heads liftSigD using (HeadAt; head-laws)
  open import CaTTExp.Binder.Laws liftSigD using (BinderLaws)

  closed-headD : ∀ x → HeadAt x
  closed-headD x y Δᶜ h = LP.closed-head x y Δᶜ (∧-fst h)

  liftSigD-laws : BinderLaws
  liftSigD-laws = head-laws closed-headD
