------------------------------------------------------------------------
-- Which gaps of the whisker filler rcS answers today (ledger C1d,
-- 2026-12-22).
--
-- The whisker c = α ∗₀ h over Q = BK 0 1 = (x, y, f, g, α, z, h), with
-- the layered filler of CaTTExp.Naturality.Whisker (Wh), its gaps
-- filled by Naturality.Solve.solve (the certified checker, then
-- RCProc.rcS). For four up-closed selections Y, `gaps Y` lists
--
--   as, hs                       (α, h touched)
--   g-12, g-34, g-14, g-56       (1-dimensional queries in x⁻ → z⁺)
--   g-a, g-b, g-ab               (2-dimensional queries: 3-cells)
--
-- with `true` for a gap that solve leaves as junk (rcS does not
-- answer). Only the gaps the filler uses for that Y matter (Wh.Conn):
-- g-12, g-34 when as ∧ hs; g-14 when as ∧ ¬hs; g-56, g-a, g-b when as;
-- g-ab when ¬as.
--
--   Y = {h}        uses g-ab: answered.
--   Y = {z, h}     uses g-ab: NOT answered.
--   Y = {f, g, α}  uses g-14, g-56, g-a, g-b: all answered.
--   Y = all        uses g-12, g-34, g-56, g-a, g-b: g-a, g-b NOT answered.
--
-- Every 1-dimensional gap is answered (rcS-1). The unanswered ones are
-- 2-dimensional queries whose support contains the cylinder h↑ of a
-- 1-cell with a selected endpoint (z), a 2-variable with composite
-- 1-boundaries: neither globular (rcS-globSupp) nor a graph
-- (rcS-graphSupp). That is the case Theorem A (rcS-thmA under
-- RCProc.TwoPathCtx.Key2Ctx) is for. Evaluation only; each `refl` takes
-- a few minutes.
------------------------------------------------------------------------
module CaTTExp.Naturality.GapProbe where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.General using (Kb; sizeTy)
open import CaTTExp.Naturality.Whisker using (WQ; Bw)
import CaTTExp.Naturality.Whisker as Wk
open import CaTTExp.Naturality.Solve using (solve)

isJunk : Tm → Bool
isJunk (coh ε ⋆ ⟨⟩) = true
isJunk _            = false

module G (Y : Sel) where
  Kq = Kb (sizeTy Bw)
  Δ  = Cyl.cylCtx Kq WQ Y
  D  = Cyl.gen Kq Y
  c  = Cyl.cohId Kq WQ Bw
  open Wk.Wh Kq Δ D

  gaps : List Bool
  gaps = as ∷ hs
       ∷ isJunk (solve Δ Base O1 O2) ∷ isJunk (solve Δ Base O3 O4)
       ∷ isJunk (solve Δ Base O1 O4) ∷ isJunk (solve Δ Base O5 O6)
       ∷ isJunk (solve Δ B3 (ac c) Λ⁻) ∷ isJunk (solve Δ B3 Λ⁺ (bc c))
       ∷ isJunk (solve Δ B3 (ac c) (bc c)) ∷ []

-- Q = (x, y, f, g, α, z, h), in context order.
Yh Yzh Yfga Yall : Sel
Yh   = ◇ ◂ false ◂ false ◂ false ◂ false ◂ false ◂ false ◂ true
Yzh  = ◇ ◂ false ◂ false ◂ false ◂ false ◂ false ◂ true ◂ true
Yfga = ◇ ◂ false ◂ false ◂ true ◂ true ◂ true ◂ false ◂ false
Yall = ◇ ◂ true ◂ true ◂ true ◂ true ◂ true ◂ true ◂ true

probe-h : G.gaps Yh ≡ false ∷ true ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []
probe-h = refl

probe-zh : G.gaps Yzh ≡ false ∷ true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []
probe-zh = refl

probe-fga : G.gaps Yfga ≡ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []
probe-fga = refl

probe-all : G.gaps Yall ≡ true ∷ true ∷ false ∷ false ∷ true ∷ false ∷ true ∷ true ∷ true ∷ []
probe-all = refl
