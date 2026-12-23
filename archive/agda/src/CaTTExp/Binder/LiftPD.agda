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
-- adds that check to `LiftP`'s side condition (the equivalence with
-- §4's equations is the analysis's exactness argument, on paper):
--
--   bsideᴰ x y Δᶜ  =  LiftP.bsideᴱ x y Δᶜ  ∧  the closed argument
--     telescope, opened, is a well-formed context, and the closed
--     output, opened over it, is a well-formed type,
--
-- decided by the kernel's checker (`CheckErased`), for formers whose
-- index declares a head (a target t →_A t). `bsideᴱ` reads 𝕊's test on
-- the erasure, since a declaration replaces the default heads the
-- positional endpoint tests compare against (verification note §10a).
-- Formers declaring no head (m = 0, or placeholders only) are `LiftP`'s:
-- for them the analysis (§2, "Default instances") proves presupposition
-- from the endpoint tests and index typing alone (paper). That needs
-- the tests to compare closed terms; `LiftP` codes own entries, and the
-- open side condition receives only the own telescope (P's entries are
-- variables, their types are not passed), so that suffices. The recursion
-- through the heads of the output is cut by a tower: sigAt n has side
-- condition sideAt n, whose guard checks with sigAt (n - 1)'s checker,
-- and sideAt 0's guard rejects. The kernel signature is sigAt N for
-- one fixed level N = `level` (every occurrence, so no head is checked
-- at a level other than its own). Soundness: the levels are monotone
-- (sideAt n implies sideAt (n + 1), by induction on n, since the
-- checker uses the side condition only as a Boolean premise of the
-- binder rule; argued, not proved here), so an interface that checks
-- with sigAt (N - 1) checks with the kernel's sigAt N, and an accepted
-- former's output is well-formed in the kernel's own signature. The
-- cost of the cut: a term whose heads must nest more than N levels
-- deep to check is rejected (never accepted wrongly).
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

-- The fixed level of the kernel signature.
level : Nat
level = 16

-- The checker's coherence side condition and mark function are
-- parameters, as in `CheckErased` (`Tower` below takes the default
-- coherence side condition, `cattSide`).
module TowerWith (cside : L.Ctx → L.Ty → L.Tm → L.Tm → Bool) (mark : L.Ctx → BM.Mark → L.Tm → Bool) where

  -- The generic argument telescope A (opened: its entry j becomes the
  -- variable j) is a well-formed context, and the generic output R
  -- opened over it is a well-formed type, for the kernel's checker of
  -- the closed signature with side condition `side`.
  okIface : (BL → Nat → L.Ctx → Bool) → L.Ctx → L.Ty → Bool
  okIface side A R =
    is-just (CE.checkCtx f Γ >>= λ { (CE.[_] w) → CE.checkTy f Γ w R′ >>= λ _ → just tt })
    where
    𝕋 = sigWith side
    module CE = CaTTExp.Binder.CheckErased 𝕋 cside mark
    Γ = L.openTel 0 A
    R′ = L.opTy 0 (L.fresh 0 (L.len A)) R
    f = suc (szTel A + szTy R)

  -- does the index declare a head (some target t →_A t, not only
  -- placeholders)? Placeholder-only indices keep `LiftP`'s positional
  -- test (review of PR 1689: otherwise padding a default index with a
  -- placeholder would move it to the erasure-read test).
  declares : Nat → Nat → L.Ctx → Bool
  declares p m Δᶜ = go (LP.tgtList p m Δᶜ)
    where
    go : List (Maybe L.Tm) → Bool
    go []             = false
    go (just _ ∷ _)   = true
    go (nothing ∷ ts) = go ts

  mutual
    -- level n's side condition
    -- Without declared heads (m = 0, or only placeholders) the analysis's §2 proves that
    -- `LiftP`'s endpoint tests and index typing suffice (paper), so the
    -- guard is run only on formers that declare a head. With declared heads
    -- the endpoint tests against the default heads do not apply; 𝕊's
    -- test is read on the erasure (`bsideᴱ`, "check erasure before
    -- instantiating", analysis §2 item 3) and the guard decides the rest.
    sideAt : Nat → BL → Nat → L.Ctx → Bool
    sideAt n x@(b , p , m) y Δᶜ = if declares p m Δᶜ then (LP.bsideᴱ x y Δᶜ ∧ guardAt n x y Δᶜ) else LP.bsideᶜ x y Δᶜ

    -- the generic interface type-checks with level n - 1's checker
    guardAt : Nat → BL → Nat → L.Ctx → Bool
    guardAt zero    x y Δᶜ = false
    guardAt (suc n) x y Δᶜ = okIface (sideAt n) (bargsᶜ x y Δᶜ) (bresᶜ x y Δᶜ)

    sigAt : Nat → Signature
    sigAt n = sigWith (sideAt n)

  sideᴰ : BL → Nat → L.Ctx → Bool
  sideᴰ x y Δᶜ = sideAt level x y Δᶜ

  liftSigD : Signature
  liftSigD = sigWith sideᴰ

  open import CaTTExp.Binder.Heads liftSigD using (HeadAt; head-laws)
  open import CaTTExp.Binder.Laws liftSigD using (BinderLaws)

  closed-headD : ∀ x → HeadAt x
  closed-headD (b , p , m) y Δᶜ h = pick (declares p m Δᶜ) h
    where
    pick : (d : Bool) →
      T (if d then (LP.bsideᴱ (b , p , m) y Δᶜ ∧ guardAt level (b , p , m) y Δᶜ) else LP.bsideᶜ (b , p , m) y Δᶜ) →
      T (L.scTel? 0 Δᶜ) × T (L.scTel? 0 (bargsᶜ (b , p , m) y Δᶜ)) × T (L.scTy? 0 (bresᶜ (b , p , m) y Δᶜ))
    pick true  h′ = LP.closed-headᴱ b p m y Δᶜ (∧-fst h′)
    pick false h′ = LP.closed-head (b , p , m) y Δᶜ h′

  liftSigD-laws : BinderLaws
  liftSigD-laws = head-laws closed-headD

module Tower (mark : L.Ctx → BM.Mark → L.Tm → Bool) =
  TowerWith (CaTTExp.Binder.Typing.cattSide LP.liftSigP) mark

