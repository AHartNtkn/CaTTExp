------------------------------------------------------------------------
-- The whisker filler's 2-dimensional gaps under rcS extended by
-- Theorem A (ledger C1d, piece A3).
--
-- Naturality.GapProbe found that rcS declines g-ab for Y = {z, h} and
-- g-a, g-b for Y = everything. Here the same queries go to
-- RCProc.RcThmA.rcST (rcS, then the Theorem A branch on the support).
-- Evaluation only.
------------------------------------------------------------------------
module CaTTExp.Naturality.GapProbeA where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.General using (Kb; sizeTy)
open import CaTTExp.Naturality.Whisker using (WQ; Bw)
import CaTTExp.Naturality.Whisker as Wk
open import CaTTExp.RCProc.RcThmA using (rcST; noDim3?; perm?)
open import CaTTExp.RCProc.Key2Dec using (key2?; keyOf)
open import CaTTExp.RCProc using (module Sup)
open import CaTTExp.Strict.Cell using (top)
open import CaTTExp.Strict.Interp ∅ (λ ()) using (⟦_⟧; η)
import CaTTExp.Completeness ∅ cattSide (λ ()) (λ ()) as Ch

-- Does rcST answer the query (a, b) of type X in Γ? (false if the
-- context or an endpoint fails the certified checker.)
answers : (Γ : Ctx) → Ty → Tm → Tm → Bool
answers Γ X a b = goW (Ch.dec-ctx Γ)
  where
  goW : Ch.Dec (Γ ⊢ctx) → Bool
  goW (Ch.no _)  = false
  goW (Ch.yes w) with Ch.dec-tm Γ w a X | Ch.dec-tm Γ w b X
  ... | Ch.yes da | Ch.yes db = is-just (rcST da db)
  ... | _         | _         = false

-- Which of Theorem A's checks pass on the support of the query.
diag : (Γ : Ctx) → Ty → Tm → Tm → List Bool
diag Γ X a b = goW (Ch.dec-ctx Γ)
  where
  goW : Ch.Dec (Γ ⊢ctx) → List Bool
  goW (Ch.no _)  = []
  goW (Ch.yes w) with Ch.dec-tm Γ w a X | Ch.dec-tm Γ w b X
  ... | Ch.yes da | Ch.yes db =
    let G′ = Sup.Γ′ da db ; a′ = a [ Sup.ρ da db ]tm ; b′ = b [ Sup.ρ da db ]tm in
    noDim3? G′ ∷ key2? G′ (keyOf G′) ∷ perm? (top (⟦ a′ ⟧ (η G′))) (top (⟦ b′ ⟧ (η G′))) ∷ []
  ... | _         | _         = []

module G (Y : Sel) where
  Kq = Kb (sizeTy Bw)
  Δ  = Cyl.cylCtx Kq WQ Y
  D  = Cyl.gen Kq Y
  c  = Cyl.cohId Kq WQ Bw
  open Wk.Wh Kq Δ D

  -- g-a, g-b, g-ab.
  ans2 : List Bool
  ans2 = answers Δ B3 (ac c) Λ⁻ ∷ answers Δ B3 Λ⁺ (bc c) ∷ answers Δ B3 (ac c) (bc c) ∷ []

Yzh Yall : Sel
Yzh  = ◇ ◂ false ◂ false ◂ false ◂ false ◂ false ◂ true ◂ true
Yall = ◇ ◂ true ◂ true ◂ true ◂ true ◂ true ◂ true ◂ true

probe-zh : G.ans2 Yzh ≡ true ∷ true ∷ true ∷ []
probe-zh = refl

-- Y = everything.
module _ where
  open G Yall
  open Wk.Wh Kq Δ D
  ga : answers Δ B3 (ac c) Λ⁻ ≡ true
  ga = refl
  gb : answers Δ B3 Λ⁺ (bc c) ≡ true
  gb = refl
  -- g-ab is not among the gaps the filler uses for Y = everything. On
  -- its support (which has no 3-variables) its ends have different
  -- strict top chains, so by StrictFree.Cx.top3 no 3-cell joins them in
  -- the support context; Δ itself has the 3-variable α↑, so nothing is
  -- claimed about Δ. Theorem A's first two checks pass, the third
  -- fails, as for the control Λ⁻ against Λ⁺.
  gab : diag Δ B3 (ac c) (bc c) ≡ true ∷ true ∷ false ∷ []
  gab = refl
  ctl : diag Δ B3 Λ⁻ Λ⁺ ≡ true ∷ true ∷ false ∷ []
  ctl = refl
