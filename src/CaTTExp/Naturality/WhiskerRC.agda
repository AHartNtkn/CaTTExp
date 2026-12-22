------------------------------------------------------------------------
-- The whisker α ∗₀ h: RCq discharged by evaluation (ledger C1d).
--
-- `rcq-whisk : RCq WQ Bw`: for every admissible selection Y of
-- WQ = (x, y, f, g, α, z, h), rcST (rcS, then Theorem A, the solver of
-- Naturality.Solve) answers every gap of the layered filler of the
-- whisker on Q↑Y, for every pair of derivations of the gap's sides.
-- So `General.okAll`'s hypothesis Gd holds for this coherence with no
-- assumption.
--
-- Method: each gap's answer is reduced to a Boolean test on the query
-- alone (`RcThmA.rcST-1`: equal paths for the 1-dimensional gaps;
-- `RcThmA.rcST-2`: Theorem A's checks on the support for the
-- 2-dimensional ones), and `allF` evaluates the tests for all 2⁷
-- selections (those that are not up-closed or empty pass trivially).
------------------------------------------------------------------------
module CaTTExp.Naturality.WhiskerRC where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.Typing using (UpSel)
open import CaTTExp.Naturality.General using (Kb; sizeTy; Kω; RCq; Gd)
open import CaTTExp.Naturality.Whisker using (WQ; Bw)
import CaTTExp.Naturality.Whisker as Wk
open import CaTTExp.RCProc.RcThmA using (rcST; chkA; rcST-1; rcST-2)
import CaTTExp.GraphFillerTotal as GT
open import CaTTExp.GlobularFiller using (module Lists)
open Lists using (listEq)
open import CaTTExp.RCProc using (listEq-sound)

------------------------------------------------------------------------
-- 1-dimensional queries over a base X → Z of variables.

isVar : Tm → Bool
isVar (var _)     = true
isVar (coh _ _ _) = false

rcST-1v : ∀ {Γ X Z t u} → T (isVar X ∧ isVar Z) → T (listEq (GT.path t) (GT.path u)) →
          (dt : Γ ⊢tm t ∶ arr ⋆ X Z) (du : Γ ⊢tm u ∶ arr ⋆ X Z) → T (is-just (rcST dt du))
rcST-1v {X = var a}     {Z = var b}     _ pe dt du = rcST-1 dt du (listEq-sound _ _ pe)
rcST-1v {X = var a}     {Z = coh _ _ _} () pe dt du
rcST-1v {X = coh _ _ _}                 () pe dt du

------------------------------------------------------------------------
-- Up-closed selections pass upB.

upGo : Ctx → Sel → Nat → Bool
upGo Q Y zero = true
upGo Q Y (suc q) with lookup Q q
... | just A  = (selAt Y q ∨ not (anyL (selAt Y) (fvTy A))) ∧ upGo Q Y q
... | nothing = upGo Q Y q

upB : Ctx → Sel → Bool
upB Q Y = upGo Q Y (len Q)

upB-c : ∀ Q Y → UpSel Q Y → T (upB Q Y)
upB-c Q Y up = go (len Q)
  where
  go : ∀ n → T (upGo Q Y n)
  go zero = tt
  go (suc q) with lookup Q q in e
  ... | nothing = go q
  ... | just A with selAt Y q in s
  ...   | true  = go q
  ...   | false rewrite up q A e s = go q

------------------------------------------------------------------------
-- The tests, for one selection.

-- The gaps used, by `as` (α selected) and `hs` (h selected):
-- Wh.Conn's constructors.
okB : (as hs p12 p34 p14 p56 ga gb gab : Bool) → Bool
okB true  true  p12 p34 p14 p56 ga gb gab = p12 ∧ (p34 ∧ (p56 ∧ (ga ∧ gb)))
okB true  false p12 p34 p14 p56 ga gb gab = p14 ∧ (p56 ∧ (ga ∧ gb))
okB false hs    p12 p34 p14 p56 ga gb gab = gab

module G (Y : Sel) where
  Kq = Kb (sizeTy Bw)
  Δ  = Cyl.cylCtx Kq WQ Y
  D  = Cyl.gen Kq Y
  c  = Cyl.cohId Kω WQ Bw
  open Wk.Wh Kq Δ D

  pth : Tm → Tm → Bool
  pth u v = listEq (GT.path u) (GT.path v)

  ok : Bool
  ok = (isVar X ∧ isVar Z) ∧ okB as hs (pth O1 O2) (pth O3 O4) (pth O1 O4) (pth O5 O6)
                                     (chkA Δ B3 (ac c) Λ⁻) (chkA Δ B3 Λ⁺ (bc c)) (chkA Δ B3 (ac c) (bc c))

  private
    -- Projections of okB, given the flags of the constructor.
    pr12 : ∀ {as hs a b c d e f g} → as ≡ true → hs ≡ true → T (okB as hs a b c d e f g) → T a
    pr12 {a = a} refl refl h = ∧-fst {a} h
    pr34 : ∀ {as hs a b c d e f g} → as ≡ true → hs ≡ true → T (okB as hs a b c d e f g) → T b
    pr34 {a = a} {b} refl refl h = ∧-fst {b} (∧-snd {a} h)
    pr14 : ∀ {as hs a b c d e f g} → as ≡ true → hs ≡ false → T (okB as hs a b c d e f g) → T c
    pr14 {c = c} refl refl h = ∧-fst {c} h
    pr56 : ∀ {as hs a b c d e f g} → as ≡ true → T (okB as hs a b c d e f g) → T d
    pr56 {hs = true}  {a} {b} {c} {d} refl h = ∧-fst {d} (∧-snd {b} (∧-snd {a} h))
    pr56 {hs = false} {a} {b} {c} {d} refl h = ∧-fst {d} (∧-snd {c} h)
    pra : ∀ {as hs a b c d e f g} → as ≡ true → T (okB as hs a b c d e f g) → T e
    pra {hs = true}  {a} {b} {c} {d} {e} refl h = ∧-fst {e} (∧-snd {d} (∧-snd {b} (∧-snd {a} h)))
    pra {hs = false} {a} {b} {c} {d} {e} refl h = ∧-fst {e} (∧-snd {d} (∧-snd {c} h))
    prb : ∀ {as hs a b c d e f g} → as ≡ true → T (okB as hs a b c d e f g) → T f
    prb {hs = true}  {a} {b} {c} {d} {e} refl h = ∧-snd {e} (∧-snd {d} (∧-snd {b} (∧-snd {a} h)))
    prb {hs = false} {a} {b} {c} {d} {e} refl h = ∧-snd {e} (∧-snd {d} (∧-snd {c} h))
    prab : ∀ {as hs a b c d e f g} → as ≡ false → T (okB as hs a b c d e f g) → T g
    prab refl h = h

  wrc : T ok → WRC c
  wrc h (g-12 e₁ e₂) da db = rcST-1v (∧-fst {isVar X ∧ isVar Z} h) (pr12 e₁ e₂ (∧-snd {isVar X ∧ isVar Z} h)) da db
  wrc h (g-34 e₁ e₂) da db = rcST-1v (∧-fst {isVar X ∧ isVar Z} h) (pr34 e₁ e₂ (∧-snd {isVar X ∧ isVar Z} h)) da db
  wrc h (g-14 e₁ e₂) da db = rcST-1v (∧-fst {isVar X ∧ isVar Z} h) (pr14 e₁ e₂ (∧-snd {isVar X ∧ isVar Z} h)) da db
  wrc h (g-56 e₁)    da db = rcST-1v (∧-fst {isVar X ∧ isVar Z} h) (pr56 e₁ (∧-snd {isVar X ∧ isVar Z} h)) da db
  wrc h (g-a e₁)     da db = rcST-2 da db (pra e₁ (∧-snd {isVar X ∧ isVar Z} h))
  wrc h (g-b e₁)     da db = rcST-2 da db (prb e₁ (∧-snd {isVar X ∧ isVar Z} h))
  wrc h (g-ab e₁)    da db = rcST-2 da db (prab e₁ (∧-snd {isVar X ∧ isVar Z} h))

------------------------------------------------------------------------
-- All selections, by evaluation.

S7 : (b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) → Sel
S7 b₁ b₂ b₃ b₄ b₅ b₆ b₇ = ◇ ◂ b₁ ◂ b₂ ◂ b₃ ◂ b₄ ◂ b₅ ◂ b₆ ◂ b₇

F : Sel → Bool
F Y = not (upB WQ Y ∧ anySel Y) ∨ G.ok Y

allF : ∀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ → T (F (S7 b₁ b₂ b₃ b₄ b₅ b₆ b₇))
allF false false false false false false false = tt
allF false false false false false false true = tt
allF false false false false false true false = tt
allF false false false false false true true = tt
allF false false false false true false false = tt
allF false false false false true false true = tt
allF false false false false true true false = tt
allF false false false false true true true = tt
allF false false false true false false false = tt
allF false false false true false false true = tt
allF false false false true false true false = tt
allF false false false true false true true = tt
allF false false false true true false false = tt
allF false false false true true false true = tt
allF false false false true true true false = tt
allF false false false true true true true = tt
allF false false true false false false false = tt
allF false false true false false false true = tt
allF false false true false false true false = tt
allF false false true false false true true = tt
allF false false true false true false false = tt
allF false false true false true false true = tt
allF false false true false true true false = tt
allF false false true false true true true = tt
allF false false true true false false false = tt
allF false false true true false false true = tt
allF false false true true false true false = tt
allF false false true true false true true = tt
allF false false true true true false false = tt
allF false false true true true false true = tt
allF false false true true true true false = tt
allF false false true true true true true = tt
allF false true false false false false false = tt
allF false true false false false false true = tt
allF false true false false false true false = tt
allF false true false false false true true = tt
allF false true false false true false false = tt
allF false true false false true false true = tt
allF false true false false true true false = tt
allF false true false false true true true = tt
allF false true false true false false false = tt
allF false true false true false false true = tt
allF false true false true false true false = tt
allF false true false true false true true = tt
allF false true false true true false false = tt
allF false true false true true false true = tt
allF false true false true true true false = tt
allF false true false true true true true = tt
allF false true true false false false false = tt
allF false true true false false false true = tt
allF false true true false false true false = tt
allF false true true false false true true = tt
allF false true true false true false false = tt
allF false true true false true false true = tt
allF false true true false true true false = tt
allF false true true false true true true = tt
allF false true true true false false false = tt
allF false true true true false false true = tt
allF false true true true false true false = tt
allF false true true true false true true = tt
allF false true true true true false false = tt
allF false true true true true false true = tt
allF false true true true true true false = tt
allF false true true true true true true = tt
allF true false false false false false false = tt
allF true false false false false false true = tt
allF true false false false false true false = tt
allF true false false false false true true = tt
allF true false false false true false false = tt
allF true false false false true false true = tt
allF true false false false true true false = tt
allF true false false false true true true = tt
allF true false false true false false false = tt
allF true false false true false false true = tt
allF true false false true false true false = tt
allF true false false true false true true = tt
allF true false false true true false false = tt
allF true false false true true false true = tt
allF true false false true true true false = tt
allF true false false true true true true = tt
allF true false true false false false false = tt
allF true false true false false false true = tt
allF true false true false false true false = tt
allF true false true false false true true = tt
allF true false true false true false false = tt
allF true false true false true false true = tt
allF true false true false true true false = tt
allF true false true false true true true = tt
allF true false true true false false false = tt
allF true false true true false false true = tt
allF true false true true false true false = tt
allF true false true true false true true = tt
allF true false true true true false false = tt
allF true false true true true false true = tt
allF true false true true true true false = tt
allF true false true true true true true = tt
allF true true false false false false false = tt
allF true true false false false false true = tt
allF true true false false false true false = tt
allF true true false false false true true = tt
allF true true false false true false false = tt
allF true true false false true false true = tt
allF true true false false true true false = tt
allF true true false false true true true = tt
allF true true false true false false false = tt
allF true true false true false false true = tt
allF true true false true false true false = tt
allF true true false true false true true = tt
allF true true false true true false false = tt
allF true true false true true false true = tt
allF true true false true true true false = tt
allF true true false true true true true = tt
allF true true true false false false false = tt
allF true true true false false false true = tt
allF true true true false false true false = tt
allF true true true false false true true = tt
allF true true true false true false false = tt
allF true true true false true false true = tt
allF true true true false true true false = tt
allF true true true false true true true = tt
allF true true true true false false false = tt
allF true true true true false false true = tt
allF true true true true false true false = tt
allF true true true true false true true = tt
allF true true true true true false false = tt
allF true true true true true false true = tt
allF true true true true true true false = tt
allF true true true true true true true = tt

private
  use : ∀ a b → T (not a ∨ b) → T a → T b
  use true b h _ = h

  ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-in {true} _ p = p

rcq-whisk : RCq WQ Bw
rcq-whisk (◇ ◂ b₁ ◂ b₂ ◂ b₃ ◂ b₄ ◂ b₅ ◂ b₆ ◂ b₇) refl up an =
  G.wrc Y (use (upB WQ Y ∧ anySel Y) (G.ok Y) (allF b₁ b₂ b₃ b₄ b₅ b₆ b₇) (∧-in (upB-c WQ Y up) an))
  where Y = S7 b₁ b₂ b₃ b₄ b₅ b₆ b₇
rcq-whisk (◇) () _ _
rcq-whisk (◇ ◂ _) () _ _
rcq-whisk (◇ ◂ _ ◂ _) () _ _
rcq-whisk (◇ ◂ _ ◂ _ ◂ _) () _ _
rcq-whisk (◇ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-whisk (◇ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-whisk (◇ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-whisk (_ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _

-- The hypothesis of General.okAll for this coherence.
gd-whisk : Gd WQ Bw
gd-whisk = rcq-whisk
